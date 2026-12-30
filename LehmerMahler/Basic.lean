/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LehmerMahler.Defs

import Mathlib.Tactic

/-!
# LehmerMahler.Basic

Foundational pure-kernel infrastructure for Mahler-measure and Salem polynomial theory:
- Reciprocal polynomial `recipPoly`, self-reciprocal (`IsSelfRecip`), antireciprocal
  (`IsAntiRecip`), and signed-self-reciprocal (`IsSignedSelfRecip`, the disjunction
  `recipPoly P = P ∨ recipPoly P = -P`) predicates, plus cyclotomic self-inversiveness.
- Bidirectional trace polynomial transform `recipFromTrace` / `tracePoly` with exact
  specification `tracePoly_spec`: `P(x) = x ^ m * Q_P(x + x⁻¹)` for degree-`2m`
  self-reciprocal `P` and `x ≠ 0` (polynomial identity without `x ≠ 0` via `recipFromTrace_tracePoly`).
- Exact complex-root Mahler measure `mahlerMeasure`, multiplicativity, reciprocal
  invariance, Jensen's formula `log M(P) = circleAverage (log ‖P ·‖) 0 1`, and
  Lemma 1.1 deflation invariance `M(P(x^g)) = M(P(x))` for nonzero `P` and `g ≥ 1`.
- Unconditional unit-circle complex-conjugation self-inversiveness
  `recipPoly_eq_constCoeff_mul_of_mahler_eq_one` (no Kronecker hypothesis needed).
- Explicit plastic polynomial `X^3 - X - 1` (`theta0`), Lehmer's polynomial `L_10`
  (`omega0`), its trace polynomial `Q_{L_10}`, unconditional exact root-structure and
  rational brackets `2026417/1000000 < omega0 + omega0⁻¹ < 2026418/1000000` and
  `1176280/1000000 < omega0 < 1176281/1000000 < 6/5 < 1324717/1000000 < theta0 < 1324718/1000000`.
- Re-exports `SmythHypothesis` (Smyth 1971) from `LehmerMahler.Defs`; `LehmerMahler.Smyth`
  proves it as `smyth_theorem` with zero custom axioms.

Generated and checked by AI systems.
-/

@[expose] public section

open scoped Polynomial BigOperators ComplexConjugate Real
open Polynomial Complex MeasureTheory Real

namespace LehmerMahler

/-! ## Reciprocal Polynomials -/

/-- The reciprocal polynomial over `ℚ`. -/
noncomputable def recipPolyQ (P : Polynomial ℚ) : Polynomial ℚ :=
  P.reverse

/-- The reciprocal polynomial over `ℂ`. -/
noncomputable def recipPolyC (P : Polynomial ℂ) : Polynomial ℂ :=
  P.reverse

/-- `P` is antireciprocal (`P* = -P`). -/
def IsAntiRecip (P : Polynomial ℤ) : Prop :=
  recipPoly P = -P

@[simp] theorem recipPoly_zero : recipPoly 0 = 0 :=
  Polynomial.reverse_zero

@[simp] theorem recipPoly_one : recipPoly 1 = 1 := by
  simpa [recipPoly] using Polynomial.reverse_C (1 : ℤ)

@[simp] theorem recipPoly_C (a : ℤ) : recipPoly (C a) = C a :=
  Polynomial.reverse_C a

theorem recipPoly_mul (P Q : Polynomial ℤ) :
    recipPoly (P * Q) = recipPoly P * recipPoly Q :=
  Polynomial.reverse_mul_of_domain P Q

theorem recipPoly_neg (P : Polynomial ℤ) :
    recipPoly (-P) = -recipPoly P := by
  have h : -P = C (-1 : ℤ) * P := by simp
  rw [h, recipPoly_mul, recipPoly_C]
  simp

theorem recipPoly_C_mul (c : ℤ) (P : Polynomial ℤ) :
    recipPoly (C c * P) = C c * recipPoly P := by
  rw [recipPoly_mul, recipPoly_C]

theorem recipPoly_coeff_zero (P : Polynomial ℤ) :
    (recipPoly P).coeff 0 = P.leadingCoeff :=
  Polynomial.coeff_zero_reverse P

theorem recipPoly_natDegree {P : Polynomial ℤ} (h0 : P.coeff 0 ≠ 0) :
    (recipPoly P).natDegree = P.natDegree := by
  have htr : P.natTrailingDegree = 0 := by
    rw [Polynomial.natTrailingDegree_eq_zero]
    exact Or.inr h0
  simp [recipPoly, Polynomial.reverse_natDegree, htr]

theorem recipPoly_leadingCoeff {P : Polynomial ℤ} (h0 : P.coeff 0 ≠ 0) :
    (recipPoly P).leadingCoeff = P.coeff 0 := by
  have htr : P.natTrailingDegree = 0 := by
    rw [Polynomial.natTrailingDegree_eq_zero]
    exact Or.inr h0
  rw [recipPoly, Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, htr]

theorem recipPoly_recipPoly {P : Polynomial ℤ} (h0 : P.coeff 0 ≠ 0) :
    recipPoly (recipPoly P) = P := by
  have hdeg : (recipPoly P).natDegree = P.natDegree := recipPoly_natDegree h0
  change (recipPoly P).reflect (recipPoly P).natDegree = P
  rw [hdeg, recipPoly, Polynomial.reverse, Polynomial.reflect_reflect]

theorem recipPoly_map_eq {K : Type*} [Semiring K] (f : ℤ →+* K)
    (hf : Function.Injective f) (P : Polynomial ℤ) :
    (P.map f).reverse = (recipPoly P).map f := by
  have hdeg : (P.map f).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective hf P
  simp only [recipPoly, Polynomial.reverse, hdeg, Polynomial.reflect_map]

theorem recipPoly_aeval_inv {K : Type*} [Field K] [CharZero K] (P : Polynomial ℤ)
    {x : K} (hx : x ≠ 0) :
    aeval x (recipPoly P) = x ^ P.natDegree * aeval x⁻¹ P := by
  let _ : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
  have h1 := Polynomial.eval₂_reflect_mul_pow (Int.castRingHom K) x⁻¹ P.natDegree P le_rfl
  have hinv : ⅟(x⁻¹) = x := by
    apply invOf_eq_right_inv
    exact inv_mul_cancel₀ hx
  rw [hinv] at h1
  have h2 : aeval x (recipPoly P) * (x⁻¹) ^ P.natDegree = aeval x⁻¹ P := by
    simpa [recipPoly, Polynomial.reverse, Polynomial.aeval_def] using h1
  calc aeval x (recipPoly P)
      = aeval x (recipPoly P) * ((x⁻¹) ^ P.natDegree * x ^ P.natDegree) := by
          rw [← mul_pow, inv_mul_cancel₀ hx, one_pow, mul_one]
    _ = (aeval x (recipPoly P) * (x⁻¹) ^ P.natDegree) * x ^ P.natDegree := by ring
    _ = aeval x⁻¹ P * x ^ P.natDegree := by rw [h2]
    _ = x ^ P.natDegree * aeval x⁻¹ P := by ring

theorem recipPoly_eval_one (P : Polynomial ℤ) :
    (recipPoly P).eval 1 = P.eval 1 := by
  let _ : Invertible (1 : ℤ) := ⟨1, one_mul 1, one_mul 1⟩
  have h1 := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℤ) (1 : ℤ) P.natDegree P le_rfl
  change (recipPoly P).eval 1 * (1 : ℤ) ^ P.natDegree = P.eval 1 at h1
  simpa using h1

theorem recipPoly_eval_neg_one (P : Polynomial ℤ) :
    (recipPoly P).eval (-1) = (-1) ^ P.natDegree * P.eval (-1) := by
  let _ : Invertible (-1 : ℤ) := ⟨-1, by norm_num, by norm_num⟩
  have h1 := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℤ) (-1 : ℤ) P.natDegree P le_rfl
  have h2 : (recipPoly P).eval (-1) * (-1 : ℤ) ^ P.natDegree = P.eval (-1) := h1
  have hsq : ((-1 : ℤ) ^ P.natDegree) * ((-1 : ℤ) ^ P.natDegree) = 1 := by
    rw [← mul_pow]; norm_num
  calc (recipPoly P).eval (-1)
      = ((recipPoly P).eval (-1) * (-1) ^ P.natDegree) * (-1) ^ P.natDegree := by
          rw [mul_assoc, hsq, mul_one]
    _ = P.eval (-1) * (-1) ^ P.natDegree := by rw [h2]
    _ = (-1) ^ P.natDegree * P.eval (-1) := by ring

theorem recipPoly_cyclotomic_one :
    recipPoly (cyclotomic 1 ℤ) = -cyclotomic 1 ℤ := by
  rw [Polynomial.cyclotomic_one]
  have hd : (X - (1 : Polynomial ℤ)).natDegree = 1 := by compute_degree!
  ext i
  rcases i with _ | _ | i
  · simp [recipPoly, Polynomial.coeff_reverse, hd, Polynomial.coeff_one]
  · simp [recipPoly, Polynomial.coeff_reverse, hd, Polynomial.coeff_one]
  · have hlt : 1 < i + 2 := by omega
    rw [recipPoly, Polynomial.coeff_reverse, hd, Polynomial.revAt_eq_self_of_lt hlt]
    simp [Polynomial.coeff_X, Polynomial.coeff_one]

theorem recipPoly_cyclotomic_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    recipPoly (cyclotomic n ℤ) = cyclotomic n ℤ := by
  have hne : NeZero n := ⟨by omega⟩
  have h0 : (cyclotomic n ℤ).coeff 0 = 1 := Polynomial.cyclotomic_coeff_zero ℤ (by omega)
  have hmon : (cyclotomic n ℤ).Monic := Polynomial.cyclotomic.monic n ℤ
  have hrmon : (recipPoly (cyclotomic n ℤ)).Monic := by
    rw [Polynomial.Monic, recipPoly_leadingCoeff (by rw [h0]; exact one_ne_zero), h0]
  have hrdeg : (recipPoly (cyclotomic n ℤ)).natDegree = (cyclotomic n ℤ).natDegree :=
    recipPoly_natDegree (by rw [h0]; exact one_ne_zero)
  have hmap : ((recipPoly (cyclotomic n ℤ)).map (Int.castRingHom ℂ)) =
      (cyclotomic n ℤ).map (Int.castRingHom ℂ) := by
    set F : Polynomial ℂ := (cyclotomic n ℤ).map (Int.castRingHom ℂ)
    set G : Polynomial ℂ := (recipPoly (cyclotomic n ℤ)).map (Int.castRingHom ℂ)
    have hF : F = cyclotomic n ℂ := Polynomial.map_cyclotomic n (Int.castRingHom ℂ)
    have hFmon : F.Monic := hmon.map (Int.castRingHom ℂ)
    have hGmon : G.Monic := hrmon.map (Int.castRingHom ℂ)
    have hFsep : F.Separable := by
      rw [hF]
      exact Polynomial.separable_cyclotomic n ℂ
    have hdvd : F ∣ G := by
      have hroots : ∀ z : ℂ, F.IsRoot z → G.IsRoot z := by
        intro z hz
        rw [Polynomial.IsRoot.def, hF] at hz
        have hprim : IsPrimitiveRoot z n := (Polynomial.isRoot_cyclotomic_iff (n := n)).mp hz
        have hz0 : z ≠ 0 := hprim.ne_zero (by omega)
        have hprim_inv : IsPrimitiveRoot z⁻¹ n := hprim.inv
        have hzinv : (cyclotomic n ℂ).IsRoot z⁻¹ :=
          (Polynomial.isRoot_cyclotomic_iff (n := n)).mpr hprim_inv
        rw [Polynomial.IsRoot.def]
        have heval : G.eval z = aeval z (recipPoly (cyclotomic n ℤ)) := by
          simp [G, Polynomial.aeval_def, Polynomial.eval_map]
        rw [heval, recipPoly_aeval_inv _ hz0]
        have heval2 : aeval z⁻¹ (cyclotomic n ℤ) = (cyclotomic n ℂ).eval z⁻¹ := by
          rw [← hF, Polynomial.aeval_def]
          exact (Polynomial.eval_map (Int.castRingHom ℂ) z⁻¹).symm
        rw [heval2, hzinv, mul_zero]
      have hprodF : (F.roots.map fun z => X - C z).prod = F :=
        Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hFmon
          ((IsAlgClosed.splits F).natDegree_eq_card_roots.symm)
      have hnodup : F.roots.Nodup := Polynomial.nodup_roots hFsep
      have hfin_prod : (∏ z ∈ F.roots.toFinset, (X - C z)) = F := by
        calc (∏ z ∈ F.roots.toFinset, (X - C z))
            = (F.roots.toFinset.val.map fun z => X - C z).prod := rfl
          _ = (F.roots.map fun z => X - C z).prod := by
              rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
          _ = F := hprodF
      rw [← hfin_prod]
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro a _ b _ hab
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
      · intro z hz
        rw [Polynomial.dvd_iff_isRoot]
        exact hroots z (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz))
    obtain ⟨Q, hQ⟩ := hdvd
    have hQne : Q ≠ 0 := by
      intro h0Q
      rw [h0Q, mul_zero] at hQ
      exact hGmon.ne_zero hQ
    have hdegF : F.natDegree = (cyclotomic n ℤ).natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
    have hdegG : G.natDegree = (cyclotomic n ℤ).natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective _, hrdeg]
    have hdegQ : Q.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hQ
      rw [Polynomial.natDegree_mul hFmon.ne_zero hQne, hdegF, hdegG] at this
      omega
    have hQmon : Q.Monic := by
      have := congrArg Polynomial.leadingCoeff hQ
      rw [Polynomial.leadingCoeff_mul, hFmon.leadingCoeff, hGmon.leadingCoeff, one_mul] at this
      exact this.symm
    have hQone : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQmon hdegQ
    rw [hQ, hQone, mul_one]
  exact Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective hmap

theorem recipPoly_cyclotomic {n : ℕ} (hn : 1 ≤ n) :
    recipPoly (cyclotomic n ℤ) = C ((cyclotomic n ℤ).coeff 0) * cyclotomic n ℤ := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [recipPoly_cyclotomic_one, Polynomial.cyclotomic_one]
    simp
  · have h2 : 2 ≤ n := hgt
    rw [recipPoly_cyclotomic_of_two_le h2, Polynomial.cyclotomic_coeff_zero ℤ (by omega)]
    simp

/-! ## Trace Polynomial Transform (`recipFromTrace` / `tracePoly`) -/

theorem recipFromTrace_zero (Q : Polynomial ℤ) :
    recipFromTrace 0 Q = C (Q.coeff 0) := by
  simp [recipFromTrace]

theorem recipFromTrace_succ (m : ℕ) (Q : Polynomial ℤ) :
    recipFromTrace (m + 1) Q =
      X * recipFromTrace m Q + C (Q.coeff (m + 1)) * (X ^ 2 + 1) ^ (m + 1) := by
  rw [recipFromTrace, Finset.sum_range_succ, recipFromTrace, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : m + 1 - j = (m - j) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  · simp

theorem recipFromTrace_aeval {K : Type*} [Field K] (m : ℕ) (Q : Polynomial ℤ)
    (hQ : Q.natDegree ≤ m) {x : K} (hx : x ≠ 0) :
    aeval x (recipFromTrace m Q) = x ^ m * aeval (x + x⁻¹) Q := by
  rw [recipFromTrace, map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hQ),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [map_mul, map_pow, map_add, map_one, aeval_X, eq_intCast, map_intCast,
    zsmul_eq_mul]
  have hx2 : x ^ 2 + 1 = x * (x + x⁻¹) := by
    field_simp [hx]
  rw [hx2, mul_pow]
  have hexp : x ^ (m - j) * x ^ j = x ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hjm]
  calc ((Q.coeff j : K) * x ^ (m - j)) * (x ^ j * (x + x⁻¹) ^ j)
      = (Q.coeff j : K) * (x ^ (m - j) * x ^ j) * (x + x⁻¹) ^ j := by ring
    _ = (Q.coeff j : K) * x ^ m * (x + x⁻¹) ^ j := by rw [hexp]
    _ = x ^ m * ((Q.coeff j : K) * (x + x⁻¹) ^ j) := by ring

theorem recipFromTrace_natDegree_le (m : ℕ) (Q : Polynomial ℤ) :
    (recipFromTrace m Q).natDegree ≤ 2 * m := by
  induction m with
  | zero =>
    rw [recipFromTrace_zero]
    simp
  | succ m ih =>
    rw [recipFromTrace_succ]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans Polynomial.natDegree_mul_le ?_
      simp only [Polynomial.natDegree_X]
      omega
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      have hdeg2 : (X ^ 2 + (1 : Polynomial ℤ)).natDegree = 2 := by compute_degree!
      rw [Polynomial.natDegree_pow, hdeg2]
      omega

private lemma reflect_X_sq_add_one_pow (j : ℕ) :
    ((X ^ 2 + (1 : Polynomial ℤ)) ^ j).reflect (2 * j) = (X ^ 2 + 1) ^ j := by
  induction j with
  | zero => simp
  | succ k ihk =>
    have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
    have hdeg1 : ((X ^ 2 + (1 : Polynomial ℤ)) ^ k).natDegree ≤ 2 * k := by
      have hdeg2 : (X ^ 2 + (1 : Polynomial ℤ)).natDegree = 2 := by compute_degree!
      rw [Polynomial.natDegree_pow, hdeg2]; omega
    have hdeg2 : (X ^ 2 + (1 : Polynomial ℤ)).natDegree ≤ 2 := by compute_degree!
    rw [pow_succ, h2k, Polynomial.reflect_mul _ _ hdeg1 hdeg2, ihk]
    congr 1
    ext i
    rcases i with _ | _ | _ | i
    · simp
    · simp
    · simp [Polynomial.coeff_one]
    · have hgt : 2 < i + 3 := by omega
      rw [Polynomial.coeff_reflect, Polynomial.revAt_eq_self_of_lt hgt]

theorem recipFromTrace_reflect (m : ℕ) (Q : Polynomial ℤ) :
    (recipFromTrace m Q).reflect (2 * m) = recipFromTrace m Q := by
  rw [recipFromTrace]
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℤ),
      (∑ j ∈ s, f j).reflect (2 * m) = ∑ j ∈ s, (f j).reflect (2 * m) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.reflect_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hdegX : (C (Q.coeff j) * X ^ (m - j)).natDegree ≤ m - j := by
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    simp
  have hdegY : ((X ^ 2 + (1 : Polynomial ℤ)) ^ j).natDegree ≤ 2 * j := by
    have hdeg2 : (X ^ 2 + (1 : Polynomial ℤ)).natDegree = 2 := by compute_degree!
    rw [Polynomial.natDegree_pow, hdeg2]; omega
  have hsplit : 2 * m = (2 * m - 2 * j) + 2 * j := by omega
  have hdegX' : (C (Q.coeff j) * X ^ (m - j)).natDegree ≤ 2 * m - 2 * j := by omega
  rw [hsplit, Polynomial.reflect_mul _ _ hdegX' hdegY, reflect_X_sq_add_one_pow j,
    Polynomial.reflect_C_mul_X_pow]
  have hrev : Polynomial.revAt (2 * m - 2 * j) (m - j) = m - j := by
    rw [Polynomial.revAt_le (by omega)]
    omega
  rw [hrev]

theorem recipFromTrace_coeff_top (m : ℕ) (Q : Polynomial ℤ) :
    (recipFromTrace m Q).coeff (2 * m) = Q.coeff m := by
  induction m with
  | zero =>
    rw [recipFromTrace_zero]
    simp
  | succ m _ =>
    rw [recipFromTrace_succ, Polynomial.coeff_add]
    have h1 : (X * recipFromTrace m Q).coeff (2 * (m + 1)) = 0 := by
      have hdeg : (X * recipFromTrace m Q).natDegree < 2 * (m + 1) := by
        refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
        have := recipFromTrace_natDegree_le m Q
        simp only [Polynomial.natDegree_X]
        omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg
    have h2 : (C (Q.coeff (m + 1)) * (X ^ 2 + 1) ^ (m + 1)).coeff (2 * (m + 1)) =
        Q.coeff (m + 1) := by
      have hmon : ((X ^ 2 + (1 : Polynomial ℤ)) ^ (m + 1)).Monic := by
        refine Polynomial.Monic.pow ?_ _
        exact Polynomial.monic_X_pow_add_C 1 (by norm_num)
      have hdeg : ((X ^ 2 + (1 : Polynomial ℤ)) ^ (m + 1)).natDegree = 2 * (m + 1) := by
        have hdeg2 : (X ^ 2 + (1 : Polynomial ℤ)).natDegree = 2 := by compute_degree!
        rw [Polynomial.natDegree_pow, hdeg2]; omega
      rw [Polynomial.coeff_C_mul, ← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff, mul_one]
    rw [h1, h2, zero_add]

theorem recipFromTrace_natDegree {m : ℕ} {Q : Polynomial ℤ} (hdeg : Q.natDegree = m)
    (hQ : Q ≠ 0) :
    (recipFromTrace m Q).natDegree = 2 * m := by
  apply le_antisymm (recipFromTrace_natDegree_le m Q)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [recipFromTrace_coeff_top, ← hdeg]
  exact Polynomial.leadingCoeff_ne_zero.mpr hQ

theorem recipFromTrace_leadingCoeff {m : ℕ} {Q : Polynomial ℤ} (hdeg : Q.natDegree = m)
    (hQ : Q ≠ 0) :
    (recipFromTrace m Q).leadingCoeff = Q.leadingCoeff := by
  rw [Polynomial.leadingCoeff, recipFromTrace_natDegree hdeg hQ, recipFromTrace_coeff_top,
    ← hdeg, Polynomial.leadingCoeff]

theorem recipFromTrace_isSelfRecip {m : ℕ} {Q : Polynomial ℤ} (hdeg : Q.natDegree = m)
    (hQ : Q ≠ 0) :
    IsSelfRecip (recipFromTrace m Q) := by
  rw [IsSelfRecip, recipPoly, Polynomial.reverse, recipFromTrace_natDegree hdeg hQ]
  exact recipFromTrace_reflect m Q

theorem recipFromTrace_eval_one (m : ℕ) (Q : Polynomial ℤ) (hQ : Q.natDegree ≤ m) :
    (recipFromTrace m Q).eval 1 = Q.eval 2 := by
  rw [recipFromTrace, Polynomial.eval_finsetSum,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, one_pow, mul_one]
  norm_num

theorem recipFromTrace_eval_neg_one (m : ℕ) (Q : Polynomial ℤ) (hQ : Q.natDegree ≤ m) :
    (recipFromTrace m Q).eval (-1) = (-1) ^ m * Q.eval (-2) := by
  rw [recipFromTrace, Polynomial.eval_finsetSum,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  have hneg2 : (-2 : ℤ) ^ j = (-1 : ℤ) ^ j * (2 : ℤ) ^ j := by rw [← mul_pow]; norm_num
  have h2 : ((-1 : ℤ) ^ 2 + 1) ^ j = (2 : ℤ) ^ j := by norm_num
  have hpow : (-1 : ℤ) ^ m * (-1 : ℤ) ^ j = (-1 : ℤ) ^ (m - j) := by
    have hsq : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by rw [← mul_pow]; norm_num
    calc (-1 : ℤ) ^ m * (-1 : ℤ) ^ j
        = (-1 : ℤ) ^ (m - j + j) * (-1 : ℤ) ^ j := by rw [Nat.sub_add_cancel hjm]
      _ = (-1 : ℤ) ^ (m - j) * ((-1 : ℤ) ^ j * (-1 : ℤ) ^ j) := by rw [pow_add, mul_assoc]
      _ = (-1 : ℤ) ^ (m - j) := by rw [hsq, mul_one]
  rw [h2, hneg2]
  calc Q.coeff j * (-1) ^ (m - j) * 2 ^ j
      = Q.coeff j * ((-1) ^ m * (-1) ^ j) * 2 ^ j := by rw [hpow]
    _ = (-1) ^ m * (Q.coeff j * ((-1) ^ j * 2 ^ j)) := by ring

theorem recipFromTrace_eval_I (m : ℕ) (Q : Polynomial ℤ) (hQ : Q.natDegree ≤ m) :
    aeval Complex.I (recipFromTrace m Q) = Complex.I ^ m * ((Polynomial.eval 0 Q : ℤ) : ℂ) := by
  have h := recipFromTrace_aeval (K := ℂ) m Q hQ Complex.I_ne_zero
  have hI : Complex.I + Complex.I⁻¹ = 0 := by simp
  rw [hI] at h
  have h0 : aeval (0 : ℂ) Q = ((Polynomial.eval 0 Q : ℤ) : ℂ) := by
    simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
  rwa [h0] at h

theorem tracePolyAux_natDegree_le (m : ℕ) (P : Polynomial ℤ) :
    (tracePolyAux m P).natDegree ≤ m := by
  induction m generalizing P with
  | zero => simp [tracePolyAux]
  | succ m ih =>
    simp only [tracePolyAux]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      simp
    · exact le_trans (ih _) (Nat.le_succ m)

private lemma divX_reflect_of_coeff_zero_top {m : ℕ} {R : Polynomial ℤ}
    (hdeg : R.natDegree ≤ 2 * (m + 1)) (href : R.reflect (2 * (m + 1)) = R)
    (h0 : R.coeff 0 = 0) :
    X * R.divX = R ∧ R.divX.natDegree ≤ 2 * m ∧ R.divX.reflect (2 * m) = R.divX := by
  have hX : X * R.divX = R := by
    have := Polynomial.X_mul_divX_add R
    rw [h0, map_zero, add_zero] at this
    exact this
  have htop : R.coeff (2 * (m + 1)) = 0 := by
    have := congrArg (fun p : Polynomial ℤ => p.coeff 0) href
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero, h0] at this
    exact this
  have hdivdeg : R.divX.natDegree ≤ 2 * m := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [Polynomial.coeff_divX]
    by_cases hkeq : k = 2 * m + 1
    · rw [hkeq]
      exact htop
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      omega
  have hdivref : R.divX.reflect (2 * m) = R.divX := by
    ext i
    rw [Polynomial.coeff_reflect]
    by_cases hi : i ≤ 2 * m
    · rw [Polynomial.revAt_le hi, Polynomial.coeff_divX, Polynomial.coeff_divX]
      have := congrArg (fun p : Polynomial ℤ => p.coeff (i + 1)) href
      rw [Polynomial.coeff_reflect, Polynomial.revAt_le (by omega)] at this
      have hidx : 2 * (m + 1) - (i + 1) = 2 * m - i + 1 := by omega
      rw [hidx] at this
      exact this
    · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
  exact ⟨hX, hdivdeg, hdivref⟩

theorem recipFromTrace_tracePolyAux (m : ℕ) :
    ∀ P : Polynomial ℤ, P.natDegree ≤ 2 * m → P.reflect (2 * m) = P →
      recipFromTrace m (tracePolyAux m P) = P := by
  induction m with
  | zero =>
    intro P hdeg _
    rw [recipFromTrace_zero]
    simp only [tracePolyAux, Polynomial.coeff_C_zero]
    exact (Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)).symm
  | succ m ih =>
    intro P hdeg href
    set c := P.coeff (2 * (m + 1))
    set R := P - C c * (X ^ 2 + 1) ^ (m + 1)
    have hX2_deg : (C c * (X ^ 2 + (1 : Polynomial ℤ)) ^ (m + 1)).natDegree ≤ 2 * (m + 1) := by
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      have h2 : (X ^ 2 + (1 : Polynomial ℤ)).natDegree = 2 := by compute_degree!
      rw [Polynomial.natDegree_pow, h2]; omega
    have hRdeg : R.natDegree ≤ 2 * (m + 1) :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg hX2_deg)
    have hX2_ref : (C c * (X ^ 2 + (1 : Polynomial ℤ)) ^ (m + 1)).reflect (2 * (m + 1)) =
        C c * (X ^ 2 + 1) ^ (m + 1) := by
      rw [Polynomial.reflect_C_mul, reflect_X_sq_add_one_pow (m + 1)]
    have hRref : R.reflect (2 * (m + 1)) = R := by
      have hsub : ∀ A B : Polynomial ℤ, (A - B).reflect (2 * (m + 1)) =
          A.reflect (2 * (m + 1)) - B.reflect (2 * (m + 1)) := by
        intro A B
        have hneg : (-B).reflect (2 * (m + 1)) = -(B.reflect (2 * (m + 1))) := by
          have : -B = C (-1 : ℤ) * B := by simp
          rw [this, Polynomial.reflect_C_mul]
          simp
        rw [sub_eq_add_neg, Polynomial.reflect_add, hneg, ← sub_eq_add_neg]
      rw [hsub, href, hX2_ref]
    have hR0 : R.coeff 0 = 0 := by
      have hP0 : P.coeff 0 = c := by
        have := congrArg (fun p : Polynomial ℤ => p.coeff 0) href
        rw [Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero] at this
        exact this.symm
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      rw [← Polynomial.coeff_zero_eq_eval_zero, hP0]
      ring
    obtain ⟨hXR, hdivdeg, hdivref⟩ := divX_reflect_of_coeff_zero_top hRdeg hRref hR0
    have hQsub_deg : (tracePolyAux m R.divX).natDegree ≤ m := tracePolyAux_natDegree_le m R.divX
    rw [recipFromTrace_succ]
    have hcoeff_top : (tracePolyAux (m + 1) P).coeff (m + 1) = c := by
      simp only [tracePolyAux, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, ite_true, mul_one]
      have h0' : (tracePolyAux m R.divX).coeff (m + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hQsub_deg)
      change c + (tracePolyAux m R.divX).coeff (m + 1) = c
      rw [h0', add_zero]
    have hrec_eq : recipFromTrace m (tracePolyAux (m + 1) P) =
        recipFromTrace m (tracePolyAux m R.divX) := by
      rw [recipFromTrace, recipFromTrace]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j < m + 1 := Finset.mem_range.mp hj
      have hc : (tracePolyAux (m + 1) P).coeff j = (tracePolyAux m R.divX).coeff j := by
        simp only [tracePolyAux, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, ite_eq_right (Nat.ne_of_lt hjm), mul_zero, zero_add]
        rfl
      rw [hc]
    rw [hcoeff_top, hrec_eq, ih R.divX hdivdeg hdivref, hXR]
    simp [R]

theorem tracePolyAux_recipFromTrace (m : ℕ) :
    ∀ Q : Polynomial ℤ, Q.natDegree ≤ m → tracePolyAux m (recipFromTrace m Q) = Q := by
  induction m with
  | zero =>
    intro Q hQ
    rw [recipFromTrace_zero]
    simp only [tracePolyAux, Polynomial.coeff_C_zero]
    exact (Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hQ)).symm
  | succ m ih =>
    intro Q hQ
    simp only [tracePolyAux]
    rw [recipFromTrace_coeff_top (m + 1) Q, recipFromTrace_succ]
    have hsub : X * recipFromTrace m Q + C (Q.coeff (m + 1)) * (X ^ 2 + 1) ^ (m + 1) -
        C (Q.coeff (m + 1)) * (X ^ 2 + 1) ^ (m + 1) = X * recipFromTrace m Q := by ring
    rw [hsub]
    have hdivX : (X * recipFromTrace m Q).divX = recipFromTrace m Q := by
      ext k
      rw [Polynomial.coeff_divX, Polynomial.coeff_X_mul]
    rw [hdivX]
    set Q' : Polynomial ℤ := Q - C (Q.coeff (m + 1)) * X ^ (m + 1)
    have hQ'deg : Q'.natDegree ≤ m := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp only [Q', Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hkeq : k = m + 1
      · simp [hkeq]
      · rw [ite_eq_right hkeq, mul_zero, sub_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hrec_eq : recipFromTrace m Q = recipFromTrace m Q' := by
      rw [recipFromTrace, recipFromTrace]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j < m + 1 := Finset.mem_range.mp hj
      have hc : Q'.coeff j = Q.coeff j := by
        simp [Q', Polynomial.coeff_X_pow, Nat.ne_of_lt hjm]
      rw [hc]
    rw [hrec_eq, ih Q' hQ'deg]
    simp [Q']

theorem recipFromTrace_tracePoly {P : Polynomial ℤ} {m : ℕ}
    (hrec : IsSelfRecip P) (hdeg : P.natDegree = 2 * m) :
    recipFromTrace m (tracePoly P) = P := by
  have hdiv : P.natDegree / 2 = m := by omega
  rw [tracePoly, hdiv]
  apply recipFromTrace_tracePolyAux m P (by omega)
  rw [← hdeg]
  exact hrec

theorem tracePoly_eq_of_recipFromTrace {P Q : Polynomial ℤ} {m : ℕ}
    (hdeg : Q.natDegree = m) (hQ : Q ≠ 0) (heq : recipFromTrace m Q = P) :
    tracePoly P = Q := by
  have hPdeg : P.natDegree = 2 * m := by
    rw [← heq]
    exact recipFromTrace_natDegree hdeg hQ
  have hdiv : P.natDegree / 2 = m := by omega
  rw [tracePoly, hdiv, ← heq]
  exact tracePolyAux_recipFromTrace m Q (le_of_eq hdeg)

theorem tracePoly_natDegree {P : Polynomial ℤ} {m : ℕ}
    (hrec : IsSelfRecip P) (hP : P ≠ 0) (hdeg : P.natDegree = 2 * m) :
    (tracePoly P).natDegree = m := by
  have hdiv : P.natDegree / 2 = m := by omega
  have hle : (tracePoly P).natDegree ≤ m := by
    rw [tracePoly, hdiv]
    exact tracePolyAux_natDegree_le m P
  apply le_antisymm hle
  apply Polynomial.le_natDegree_of_ne_zero
  have htop := recipFromTrace_coeff_top m (tracePoly P)
  rw [recipFromTrace_tracePoly hrec hdeg, ← hdeg] at htop
  rw [← htop]
  exact Polynomial.leadingCoeff_ne_zero.mpr hP

theorem tracePoly_leadingCoeff {P : Polynomial ℤ} {m : ℕ}
    (hrec : IsSelfRecip P) (hP : P ≠ 0) (hdeg : P.natDegree = 2 * m) :
    (tracePoly P).leadingCoeff = P.leadingCoeff := by
  have htd := tracePoly_natDegree hrec hP hdeg
  have htop := recipFromTrace_coeff_top m (tracePoly P)
  rw [recipFromTrace_tracePoly hrec hdeg, ← hdeg] at htop
  rw [Polynomial.leadingCoeff, htd, ← htop, Polynomial.leadingCoeff]

theorem tracePoly_monic {P : Polynomial ℤ} {m : ℕ}
    (hrec : IsSelfRecip P) (hmon : P.Monic) (hdeg : P.natDegree = 2 * m) :
    (tracePoly P).Monic := by
  rw [Polynomial.Monic, tracePoly_leadingCoeff hrec hmon.ne_zero hdeg, hmon.leadingCoeff]

theorem tracePoly_spec {K : Type*} [Field K] {P : Polynomial ℤ} {m : ℕ}
    (hrec : IsSelfRecip P) (hdeg : P.natDegree = 2 * m) {x : K} (hx : x ≠ 0) :
    aeval x P = x ^ m * aeval (x + x⁻¹) (tracePoly P) := by
  have hdiv : P.natDegree / 2 = m := by omega
  have hle : (tracePoly P).natDegree ≤ m := by
    rw [tracePoly, hdiv]
    exact tracePolyAux_natDegree_le m P
  conv_lhs => rw [← recipFromTrace_tracePoly hrec hdeg]
  exact recipFromTrace_aeval m (tracePoly P) hle hx

theorem tracePoly_eval_two {P : Polynomial ℤ} {m : ℕ}
    (hrec : IsSelfRecip P) (hdeg : P.natDegree = 2 * m) :
    (tracePoly P).eval 2 = P.eval 1 := by
  have hdiv : P.natDegree / 2 = m := by omega
  have hle : (tracePoly P).natDegree ≤ m := by
    rw [tracePoly, hdiv]; exact tracePolyAux_natDegree_le m P
  rw [← recipFromTrace_eval_one m (tracePoly P) hle, recipFromTrace_tracePoly hrec hdeg]

theorem tracePoly_eval_neg_two {P : Polynomial ℤ} {m : ℕ}
    (hrec : IsSelfRecip P) (hdeg : P.natDegree = 2 * m) :
    (-1 : ℤ) ^ m * (tracePoly P).eval (-2) = P.eval (-1) := by
  have hdiv : P.natDegree / 2 = m := by omega
  have hle : (tracePoly P).natDegree ≤ m := by
    rw [tracePoly, hdiv]; exact tracePolyAux_natDegree_le m P
  rw [← recipFromTrace_eval_neg_one m (tracePoly P) hle, recipFromTrace_tracePoly hrec hdeg]

/-! ## Exact Complex-Root Mahler Measure & Jensen's Formula -/

theorem mahlerMeasure_eq_mahlerMeasureC (P : Polynomial ℤ) :
    mahlerMeasure P = mahlerMeasureC (P.map (Int.castRingHom ℂ)) := by
  have hlc : (P.map (Int.castRingHom ℂ)).leadingCoeff = (P.leadingCoeff : ℂ) :=
    Polynomial.leadingCoeff_map_of_injective Int.cast_injective P
  rw [mahlerMeasure, mahlerMeasureC, hlc, Complex.norm_intCast]
  rfl

@[simp] theorem mahlerMeasureC_zero : mahlerMeasureC 0 = 0 := by
  simp [mahlerMeasureC]

@[simp] theorem mahlerMeasure_zero : mahlerMeasure 0 = 0 := by
  simp [mahlerMeasure]

@[simp] theorem mahlerMeasureC_C (c : ℂ) : mahlerMeasureC (C c) = ‖c‖ := by
  simp [mahlerMeasureC]

@[simp] theorem mahlerMeasureC_one : mahlerMeasureC 1 = 1 := by
  simpa using mahlerMeasureC_C 1

@[simp] theorem mahlerMeasure_C (c : ℤ) : mahlerMeasure (C c) = |(c : ℝ)| := by
  rw [mahlerMeasure_eq_mahlerMeasureC, Polynomial.map_C, mahlerMeasureC_C]
  simp

@[simp] theorem mahlerMeasure_one : mahlerMeasure 1 = 1 := by
  simpa using mahlerMeasure_C 1

@[simp] theorem mahlerMeasureC_X_sub_C (r : ℂ) :
    mahlerMeasureC (X - C r) = max (1 : ℝ) ‖r‖ := by
  simp [mahlerMeasureC, Polynomial.roots_X_sub_C]

@[simp] theorem mahlerMeasure_X : mahlerMeasure X = 1 := by
  rw [mahlerMeasure_eq_mahlerMeasureC, Polynomial.map_X]
  simpa using mahlerMeasureC_X_sub_C 0

theorem mahlerMeasureC_mul (P Q : Polynomial ℂ) :
    mahlerMeasureC (P * Q) = mahlerMeasureC P * mahlerMeasureC Q := by
  by_cases hP : P = 0
  · simp [hP]
  by_cases hQ : Q = 0
  · simp [hQ]
  have hPQ : P * Q ≠ 0 := mul_ne_zero hP hQ
  simp only [mahlerMeasureC, Polynomial.leadingCoeff_mul, norm_mul, Polynomial.roots_mul hPQ,
    Multiset.map_add, Multiset.prod_add]
  ring

theorem mahlerMeasure_mul (P Q : Polynomial ℤ) :
    mahlerMeasure (P * Q) = mahlerMeasure P * mahlerMeasure Q := by
  simp only [mahlerMeasure_eq_mahlerMeasureC, Polynomial.map_mul, mahlerMeasureC_mul]

theorem mahlerMeasure_neg (P : Polynomial ℤ) :
    mahlerMeasure (-P) = mahlerMeasure P := by
  have h : -P = C (-1 : ℤ) * P := by simp
  rw [h, mahlerMeasure_mul, mahlerMeasure_C]
  norm_num

private lemma multiset_prod_max_one_ge_one (s : Multiset ℂ) :
    (1 : ℝ) ≤ (s.map fun r : ℂ => max (1 : ℝ) ‖r‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have ha : (1 : ℝ) ≤ max (1 : ℝ) ‖a‖ := le_max_left 1 ‖a‖
    nlinarith

theorem mahlerMeasureC_ge_leadingCoeff (P : Polynomial ℂ) :
    ‖P.leadingCoeff‖ ≤ mahlerMeasureC P := by
  rw [mahlerMeasureC]
  exact le_mul_of_one_le_right (norm_nonneg _) (multiset_prod_max_one_ge_one P.roots)

theorem mahlerMeasureC_pos {P : Polynomial ℂ} (hP : P ≠ 0) :
    0 < mahlerMeasureC P := by
  have hlc : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  exact lt_of_lt_of_le hlc (mahlerMeasureC_ge_leadingCoeff P)

theorem mahlerMeasure_ge_leadingCoeff (P : Polynomial ℤ) :
    |(P.leadingCoeff : ℝ)| ≤ mahlerMeasure P := by
  rw [mahlerMeasure]
  exact le_mul_of_one_le_right (abs_nonneg _) (multiset_prod_max_one_ge_one (P.aroots ℂ))

theorem mahlerMeasure_ge_one {P : Polynomial ℤ} (hP : P ≠ 0) :
    (1 : ℝ) ≤ mahlerMeasure P := by
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have h1 : (1 : ℝ) ≤ |(P.leadingCoeff : ℝ)| := by
    exact_mod_cast Int.one_le_abs hlc
  exact le_trans h1 (mahlerMeasure_ge_leadingCoeff P)

theorem mahlerMeasure_pos {P : Polynomial ℤ} (hP : P ≠ 0) :
    0 < mahlerMeasure P :=
  lt_of_lt_of_le zero_lt_one (mahlerMeasure_ge_one hP)

theorem mahlerMeasure_dvd_le {P Q : Polynomial ℤ} (hQ : Q ≠ 0) (hdvd : P ∣ Q) :
    mahlerMeasure P ≤ mahlerMeasure Q := by
  obtain ⟨R, rfl⟩ := hdvd
  have hP : P ≠ 0 := left_ne_zero_of_mul hQ
  have hR : R ≠ 0 := right_ne_zero_of_mul hQ
  rw [mahlerMeasure_mul]
  exact le_mul_of_one_le_right (le_of_lt (mahlerMeasure_pos hP)) (mahlerMeasure_ge_one hR)

theorem mahlerMeasureC_root_le {P : Polynomial ℂ} (hP : P ≠ 0) {r : ℂ} (hr : P.IsRoot r) :
    ‖P.leadingCoeff‖ * max (1 : ℝ) ‖r‖ ≤ mahlerMeasureC P := by
  have hmem : r ∈ P.roots := (Polynomial.mem_roots hP).mpr hr
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hmem
  rw [mahlerMeasureC, hs, Multiset.map_cons, Multiset.prod_cons, ← mul_assoc]
  exact le_mul_of_one_le_right
    (mul_nonneg (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _)))
    (multiset_prod_max_one_ge_one s)

private lemma map_intCast_ne_zero {P : Polynomial ℤ} (hP : P ≠ 0) :
    P.map (Int.castRingHom ℂ) ≠ 0 :=
  fun h => hP (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using h))

theorem mahlerMeasure_root_le {P : Polynomial ℤ} (hP : P ≠ 0) {r : ℂ} (hr : aeval r P = 0) :
    max (1 : ℝ) ‖r‖ ≤ mahlerMeasure P := by
  have hP' : P.map (Int.castRingHom ℂ) ≠ 0 := map_intCast_ne_zero hP
  have hroot : (P.map (Int.castRingHom ℂ)).IsRoot r := by
    simpa [Polynomial.IsRoot.def, Polynomial.aeval_def, Polynomial.eval_map] using hr
  have h1 := mahlerMeasureC_root_le hP' hroot
  rw [← mahlerMeasure_eq_mahlerMeasureC] at h1
  have hlc : ‖(P.map (Int.castRingHom ℂ)).leadingCoeff‖ = |(P.leadingCoeff : ℝ)| := by
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective P]
    exact Complex.norm_intCast P.leadingCoeff
  rw [hlc] at h1
  have hlc1 : (1 : ℝ) ≤ |(P.leadingCoeff : ℝ)| := by
    exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hP)
  have hm : (0 : ℝ) ≤ max (1 : ℝ) ‖r‖ := le_trans zero_le_one (le_max_left _ _)
  calc max (1 : ℝ) ‖r‖ = 1 * max (1 : ℝ) ‖r‖ := (one_mul _).symm
    _ ≤ |(P.leadingCoeff : ℝ)| * max (1 : ℝ) ‖r‖ := mul_le_mul_of_nonneg_right hlc1 hm
    _ ≤ mahlerMeasure P := h1

theorem mahlerMeasureC_prod_linear (P : Polynomial ℂ) :
    P = C P.leadingCoeff * (P.roots.map fun r : ℂ => X - C r).prod := by
  exact (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    ((IsAlgClosed.splits P).natDegree_eq_card_roots.symm)).symm

theorem mahlerMeasureC_reverse {P : Polynomial ℂ} (h0 : P.coeff 0 ≠ 0) :
    mahlerMeasureC P.reverse = mahlerMeasureC P := by
  have hP : P ≠ 0 := fun h => h0 (by simp [h])
  have hfac := mahlerMeasureC_prod_linear P
  have hrev_lin : ∀ r : ℂ, r ≠ 0 →
      (X - C r).reverse = C (-r) * (X - C r⁻¹) := by
    intro r hr
    have hd : (X - C r).natDegree = 1 := Polynomial.natDegree_X_sub_C r
    ext i
    rcases i with _ | _ | i
    · simp [Polynomial.coeff_reverse, hd, hr]
    · simp [Polynomial.coeff_reverse, hd]
    · have hgt : 1 < i + 2 := by omega
      rw [Polynomial.coeff_reverse, hd, Polynomial.revAt_eq_self_of_lt hgt]
      simp [Polynomial.coeff_X]
  have hroots_ne : ∀ r ∈ P.roots, r ≠ 0 := by
    intro r hr hzero
    rw [Polynomial.mem_roots hP, Polynomial.IsRoot.def, hzero,
      ← Polynomial.coeff_zero_eq_eval_zero] at hr
    exact h0 hr
  have hrev_prod : ∀ s : Multiset ℂ, (∀ r ∈ s, r ≠ 0) →
      mahlerMeasureC ((s.map fun r : ℂ => X - C r).prod.reverse) =
      (s.map fun r : ℂ => max (1 : ℝ) ‖r‖).prod := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty =>
      have h1 : (1 : Polynomial ℂ).reverse = 1 := by simpa using Polynomial.reverse_C (1 : ℂ)
      simp [h1]
    | cons a s ih =>
      have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
      have hs' : ∀ r ∈ s, r ≠ 0 := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.reverse_mul_of_domain,
        mahlerMeasureC_mul, ih hs', hrev_lin a ha, mahlerMeasureC_C, mahlerMeasureC_X_sub_C]
      congr 1
      rw [norm_neg, norm_inv]
      by_cases h1 : (1 : ℝ) ≤ ‖a‖
      · rw [max_eq_right h1, max_eq_left (inv_le_one_of_one_le₀ h1), mul_one]
      · push Not at h1
        have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
        have hinv : 1 ≤ ‖a‖⁻¹ := (one_le_inv₀ ha_pos).mpr (le_of_lt h1)
        rw [max_eq_left (le_of_lt h1), max_eq_right hinv, mul_inv_cancel₀ (ne_of_gt ha_pos)]
  conv_lhs => rw [hfac]
  rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_C, mahlerMeasureC_mul,
    mahlerMeasureC_C, hrev_prod P.roots hroots_ne, mahlerMeasureC]

theorem mahlerMeasure_recip {P : Polynomial ℤ} (h0 : P.coeff 0 ≠ 0) :
    mahlerMeasure (recipPoly P) = mahlerMeasure P := by
  rw [mahlerMeasure_eq_mahlerMeasureC, mahlerMeasure_eq_mahlerMeasureC,
    ← recipPoly_map_eq (Int.castRingHom ℂ) Int.cast_injective P]
  apply mahlerMeasureC_reverse
  simpa using h0

theorem mahlerMeasure_ge_constCoeff {P : Polynomial ℤ} (h0 : P.coeff 0 ≠ 0) :
    |(P.coeff 0 : ℝ)| ≤ mahlerMeasure P := by
  rw [← mahlerMeasure_recip h0]
  have := mahlerMeasure_ge_leadingCoeff (recipPoly P)
  rwa [recipPoly_leadingCoeff h0] at this

theorem mahlerMeasure_comp_neg_X (P : Polynomial ℤ) :
    mahlerMeasure (P.comp (-X)) = mahlerMeasure P := by
  by_cases hP : P = 0
  · simp [hP]
  have hmap : (P.comp (-X)).map (Int.castRingHom ℂ) =
      (P.map (Int.castRingHom ℂ)).comp (-X) := by
    simp [Polynomial.map_comp]
  rw [mahlerMeasure_eq_mahlerMeasureC, mahlerMeasure_eq_mahlerMeasureC, hmap]
  set F : Polynomial ℂ := P.map (Int.castRingHom ℂ)
  have hfac := mahlerMeasureC_prod_linear F
  have hcomp_prod : ∀ s : Multiset ℂ,
      ((s.map fun r : ℂ => X - C r).prod).comp (-X) =
      (s.map fun r : ℂ => -(X - C (-r))).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp, ih]
      congr 1
      simp [Polynomial.C_comp, sub_eq_add_neg]
      ring
  have hm_prod : ∀ s : Multiset ℂ,
      mahlerMeasureC ((s.map fun r : ℂ => -(X - C (-r))).prod) =
      (s.map fun r : ℂ => max (1 : ℝ) ‖r‖).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, mahlerMeasureC_mul, ih]
      congr 1
      have hneg : -(X - C (-a)) = C (-1 : ℂ) * (X - C (-a)) := by simp
      rw [hneg, mahlerMeasureC_mul, mahlerMeasureC_C, mahlerMeasureC_X_sub_C]
      simp
  conv_lhs => rw [hfac]
  rw [Polynomial.mul_comp, Polynomial.C_comp, hcomp_prod, mahlerMeasureC_mul,
    mahlerMeasureC_C, hm_prod, mahlerMeasureC]

theorem mahlerMeasure_cyclotomic {n : ℕ} (hn : 1 ≤ n) :
    mahlerMeasure (cyclotomic n ℤ) = 1 := by
  have hmon : (cyclotomic n ℤ).Monic := Polynomial.cyclotomic.monic n ℤ
  have hne : NeZero n := ⟨by omega⟩
  rw [mahlerMeasure, hmon.leadingCoeff]
  simp only [Int.cast_one, abs_one, one_mul]
  have h1 : ∀ r ∈ (cyclotomic n ℤ).aroots ℂ, max (1 : ℝ) ‖r‖ = 1 := by
    intro r hr
    have hmap : (cyclotomic n ℤ).map (Int.castRingHom ℂ) = cyclotomic n ℂ :=
      Polynomial.map_cyclotomic n (Int.castRingHom ℂ)
    have hroot : (cyclotomic n ℂ).IsRoot r := by
      have hr' : r ∈ (cyclotomic n ℂ).roots := by
        simpa [Polynomial.aroots_def, hmap] using hr
      exact Polynomial.isRoot_of_mem_roots hr'
    have hprim : IsPrimitiveRoot r n := (Polynomial.isRoot_cyclotomic_iff (n := n)).mp hroot
    have hnorm : ‖r‖ = 1 := hprim.norm'_eq_one (by omega)
    simp [hnorm]
  have hprod1 : ∀ s : Multiset ℂ, (∀ r ∈ s, max (1 : ℝ) ‖r‖ = 1) →
      (s.map fun r : ℂ => max (1 : ℝ) ‖r‖).prod = 1 := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons,
        hs a (Multiset.mem_cons_self a s), one_mul]
      exact ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
  exact hprod1 _ h1

/-- **Jensen's Formula** for nonzero complex polynomials:
`log M(P) = circleAverage (log ‖P ·‖) 0 1`. -/
theorem log_mahlerMeasureC_eq_circleAverage {P : Polynomial ℂ} (hP : P ≠ 0) :
    Real.log (mahlerMeasureC P) = circleAverage (fun z : ℂ => Real.log ‖P.eval z‖) 0 1 := by
  have hfac := mahlerMeasureC_prod_linear P
  have hlog_prod : ∀ s : Multiset ℂ,
      circleAverage (fun z : ℂ => Real.log ‖((s.map fun r : ℂ => X - C r).prod).eval z‖) 0 1 =
      (s.map fun r : ℂ => Real.log (max (1 : ℝ) ‖r‖)).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      simp [circleAverage_const]
    | cons a s ih =>
      set Q : Polynomial ℂ := (s.map fun r : ℂ => X - C r).prod
      have hQne : Q ≠ 0 := by
        intro h0
        have := Multiset.prod_eq_zero_iff.mp h0
        rcases Multiset.mem_map.mp this with ⟨r, _, hr⟩
        exact Polynomial.X_sub_C_ne_zero r hr
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      have hcod : (fun z : ℂ => Real.log ‖((X - C a) * Q).eval z‖) =ᶠ[Filter.codiscreteWithin (Metric.sphere (0 : ℂ) |(1 : ℝ)|)]
          ((fun z : ℂ => Real.log ‖z - a‖) + (fun z : ℂ => Real.log ‖Q.eval z‖)) := by
        have hfin : ({z : ℂ | z = a} ∪ {z : ℂ | Q.IsRoot z}).Finite :=
          (Set.finite_singleton a).union (Polynomial.finite_setOfPred_isRoot hQne)
        have hmem : ({z : ℂ | z = a} ∪ {z : ℂ | Q.IsRoot z})ᶜ ∈
            Filter.codiscreteWithin (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
          rw [codiscreteWithin_iff_locallyFiniteComplementWithin]
          intro z _
          refine ⟨Set.univ, Filter.univ_mem, ?_⟩
          refine hfin.subset ?_
          intro w hw
          exact not_not.mp hw.2.2
        filter_upwards [hmem] with z hz
        simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Polynomial.IsRoot.def,
          not_or] at hz
        simp only [Pi.add_apply]
        rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.1))
            (norm_ne_zero_iff.mpr hz.2)]
      rw [circleAverage_congr_codiscreteWithin hcod one_ne_zero]
      have hint1 : CircleIntegrable (fun z : ℂ => Real.log ‖z - a‖) 0 1 :=
        (analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm
      have hint2 : CircleIntegrable (fun z : ℂ => Real.log ‖Q.eval z‖) 0 1 :=
        ((AnalyticOnNhd.eval_polynomial Q).mono (Set.subset_univ _)).meromorphicOn.circleIntegrable_log_norm
      rw [circleAverage_add hint1 hint2, ih, circleAverage_log_norm_sub_const_eq_posLog]
      congr 1
      by_cases h1 : (1 : ℝ) ≤ ‖a‖
      · rw [max_eq_right h1, Real.posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg a)]; exact h1)]
      · push Not at h1
        rw [max_eq_left (le_of_lt h1), Real.log_one]
        rw [Real.posLog_eq_zero_iff, abs_of_nonneg (norm_nonneg a)]
        exact le_of_lt h1
  have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  set Q : Polynomial ℂ := (P.roots.map fun r : ℂ => X - C r).prod
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfac
    exact hP hfac
  have hcod : (fun z : ℂ => Real.log ‖P.eval z‖) =ᶠ[Filter.codiscreteWithin (Metric.sphere (0 : ℂ) |(1 : ℝ)|)]
      ((fun _ : ℂ => Real.log ‖P.leadingCoeff‖) + (fun z : ℂ => Real.log ‖Q.eval z‖)) := by
    have hfin : {z : ℂ | Q.IsRoot z}.Finite := Polynomial.finite_setOfPred_isRoot hQne
    have hmem : {z : ℂ | Q.IsRoot z}ᶜ ∈
        Filter.codiscreteWithin (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
      rw [codiscreteWithin_iff_locallyFiniteComplementWithin]
      intro z _
      refine ⟨Set.univ, Filter.univ_mem, hfin.subset fun w hw => by simpa using hw.2.2⟩
    filter_upwards [hmem] with z hz
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Polynomial.IsRoot.def] at hz
    simp only [Pi.add_apply]
    conv_lhs => rw [hfac]
    rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr hlc_ne) (norm_ne_zero_iff.mpr hz)]
  rw [circleAverage_congr_codiscreteWithin hcod one_ne_zero]
  have hint1 : CircleIntegrable (fun _ : ℂ => Real.log ‖P.leadingCoeff‖) 0 1 :=
    circleIntegrable_const _ 0 1
  have hint2 : CircleIntegrable (fun z : ℂ => Real.log ‖Q.eval z‖) 0 1 :=
    ((AnalyticOnNhd.eval_polynomial Q).mono (Set.subset_univ _)).meromorphicOn.circleIntegrable_log_norm
  rw [circleAverage_add hint1 hint2, circleAverage_const, hlog_prod]
  have hprod_pos : (0 : ℝ) < (P.roots.map fun r : ℂ => max (1 : ℝ) ‖r‖).prod :=
    lt_of_lt_of_le zero_lt_one (multiset_prod_max_one_ge_one P.roots)
  rw [mahlerMeasureC, Real.log_mul (norm_ne_zero_iff.mpr hlc_ne) (ne_of_gt hprod_pos)]
  congr 1
  have hlog_mprod : ∀ s : Multiset ℂ,
      Real.log ((s.map fun r : ℂ => max (1 : ℝ) ‖r‖).prod) =
      (s.map fun r : ℂ => Real.log (max (1 : ℝ) ‖r‖)).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      have ha : (0 : ℝ) < max (1 : ℝ) ‖a‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hs : (0 : ℝ) < (s.map fun r : ℂ => max (1 : ℝ) ‖r‖).prod :=
        lt_of_lt_of_le zero_lt_one (multiset_prod_max_one_ge_one s)
      rw [Real.log_mul (ne_of_gt ha) (ne_of_gt hs), ih]
  exact hlog_mprod P.roots

/-- **Jensen's Formula** for nonzero integer polynomials. -/
theorem log_mahlerMeasure_eq_circleAverage {P : Polynomial ℤ} (hP : P ≠ 0) :
    Real.log (mahlerMeasure P) = circleAverage (fun z : ℂ => Real.log ‖aeval z P‖) 0 1 := by
  have hP' : P.map (Int.castRingHom ℂ) ≠ 0 := map_intCast_ne_zero hP
  rw [mahlerMeasure_eq_mahlerMeasureC, log_mahlerMeasureC_eq_circleAverage hP']
  congr 1
  ext z
  simp [Polynomial.aeval_def, Polynomial.eval_map]

/-- **Lemma 1.1 (Deflation Invariance, Complex):** `M(P(x^g)) = M(P(x))` for nonzero `P` and `g ≥ 1`. -/
theorem mahlerMeasureC_expand {P : Polynomial ℂ} (hP : P ≠ 0) {g : ℕ} (hg : 1 ≤ g) :
    mahlerMeasureC (Polynomial.expand ℂ g P) = mahlerMeasureC P := by
  have hgpos : 0 < g := by omega
  have hExpNe : Polynomial.expand ℂ g P ≠ 0 := by
    intro h0
    have hlc : (Polynomial.expand ℂ g P).coeff (g * P.natDegree) = P.leadingCoeff := by
      rw [Polynomial.coeff_expand_mul' hgpos, Polynomial.leadingCoeff]
    rw [h0, Polynomial.coeff_zero] at hlc
    exact Polynomial.leadingCoeff_ne_zero.mpr hP hlc.symm
  have hlog : Real.log (mahlerMeasureC (Polynomial.expand ℂ g P)) = Real.log (mahlerMeasureC P) := by
    rw [log_mahlerMeasureC_eq_circleAverage hExpNe, log_mahlerMeasureC_eq_circleAverage hP]
    simp only [Real.circleAverage_def, smul_eq_mul]
    congr 1
    have hfun : (fun θ : ℝ => Real.log ‖(Polynomial.expand ℂ g P).eval (circleMap 0 1 θ)‖) =
        (fun θ : ℝ => Real.log ‖P.eval (circleMap 0 1 ((g : ℝ) * θ))‖) := by
      ext θ
      rw [Polynomial.expand_eval]
      congr 2
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
      congr 1
      simp only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
    rw [hfun]
    set f : ℝ → ℝ := fun u => Real.log ‖P.eval (circleMap 0 1 u)‖
    have hper : Function.Periodic f (2 * π) := by
      intro u
      simp only [f, circleMap, zero_add, Complex.ofReal_one, one_mul]
      congr 3
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      have h2pi : Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) = 1 := by
        simp [Complex.ofReal_mul]
      rw [h2pi, mul_one]
    have hint : IntervalIntegrable f volume 0 (2 * π) :=
      ((AnalyticOnNhd.eval_polynomial P).mono (Set.subset_univ _)).meromorphicOn.circleIntegrable_log_norm
    have hsum : ∀ n : ℕ, ∫ u in (0 : ℝ)..((n : ℝ) * (2 * π)), f u =
        (n : ℝ) * ∫ u in (0 : ℝ)..(2 * π), f u := by
      have hint_nat : ∀ k : ℕ, IntervalIntegrable f volume ((k : ℝ) * (2 * π)) ((k : ℝ) * (2 * π) + 2 * π) := by
        intro k
        have hcomp : IntervalIntegrable (fun x => f (x - (k : ℝ) * (2 * π))) volume
            ((k : ℝ) * (2 * π)) ((k : ℝ) * (2 * π) + 2 * π) := by
          simpa [zero_add, add_comm] using hint.comp_sub_right ((k : ℝ) * (2 * π))
        have heq : (fun x => f (x - (k : ℝ) * (2 * π))) = f := by
          ext x
          have := hper.nat_mul k (x - (k : ℝ) * (2 * π))
          simpa [sub_add_cancel] using this.symm
        rwa [heq] at hcomp
      have hint_prefix : ∀ k : ℕ, IntervalIntegrable f volume 0 ((k : ℝ) * (2 * π)) := by
        intro k
        induction k with
        | zero => simp
        | succ j ihj =>
          have hst : ((j + 1 : ℕ) : ℝ) * (2 * π) = (j : ℝ) * (2 * π) + 2 * π := by
            push_cast; ring
          rw [hst]
          exact ihj.trans (hint_nat j)
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have hstep : ((k + 1 : ℕ) : ℝ) * (2 * π) = (k : ℝ) * (2 * π) + 2 * π := by
          push_cast; ring
        rw [hstep, ← intervalIntegral.integral_add_adjacent_intervals (hint_prefix k) (hint_nat k),
          ih, hper.intervalIntegral_add_eq ((k : ℝ) * (2 * π)) 0]
        simp only [zero_add]
        push_cast
        ring
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcomp := intervalIntegral.integral_comp_mul_left f hgR (a := (0 : ℝ)) (b := 2 * π)
    rw [mul_zero] at hcomp
    rw [hcomp, hsum g, smul_eq_mul]
    field_simp [hgR]
  exact Real.log_injOn_pos (mahlerMeasureC_pos hExpNe) (mahlerMeasureC_pos hP) hlog

/-- **Lemma 1.1 (Deflation Invariance, Integer):** `M(P(x^g)) = M(P(x))` for nonzero `P` and `g ≥ 1`. -/
theorem mahlerMeasure_expand {P : Polynomial ℤ} (hP : P ≠ 0) {g : ℕ} (hg : 1 ≤ g) :
    mahlerMeasure (Polynomial.expand ℤ g P) = mahlerMeasure P := by
  have hP' : P.map (Int.castRingHom ℂ) ≠ 0 := map_intCast_ne_zero hP
  rw [mahlerMeasure_eq_mahlerMeasureC, mahlerMeasure_eq_mahlerMeasureC, Polynomial.map_expand]
  exact mahlerMeasureC_expand hP' hg

/-! ## Plastic Constant `θ₀` and Lehmer's Polynomial `L₁₀` (`Ω₀`) -/

/-- Exact root characterization and rational bracket `1324717/10^6 < θ₀ < 1324718/10^6`. -/
theorem plasticPoly_mahlerMeasure_bracket :
    ∃ r : ℝ,
      (1324717 : ℝ) / 1000000 < r ∧
      r < (1324718 : ℝ) / 1000000 ∧
      r ^ 3 - r - 1 = 0 ∧
      theta0 = r := by
  set a : ℝ := (1324717 : ℝ) / 1000000
  set b : ℝ := (1324718 : ℝ) / 1000000
  set f : ℝ → ℝ := fun x => x ^ 3 - x - 1
  have hab : a ≤ b := by norm_num [a, b]
  have hcont : ContinuousOn f (Set.Icc a b) := by fun_prop
  have hfa : f a < 0 := by norm_num [f, a]
  have hfb : 0 < f b := by norm_num [f, b]
  have h0mem : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨le_of_lt hfa, le_of_lt hfb⟩
  obtain ⟨r, hrIcc, hfr⟩ := intermediate_value_Icc hab hcont h0mem
  have hne_a : r ≠ a := fun h => by rw [h] at hfr; linarith
  have hne_b : r ≠ b := fun h => by rw [h] at hfr; linarith
  have har : (1324717 : ℝ) / 1000000 < r := lt_of_le_of_ne hrIcc.1 hne_a.symm
  have hrb : r < (1324718 : ℝ) / 1000000 := lt_of_le_of_ne hrIcc.2 hne_b
  have hr_eq : r ^ 3 - r - 1 = 0 := hfr
  refine ⟨r, har, hrb, hr_eq, ?_⟩
  have hfac : plasticPoly.map (Int.castRingHom ℂ) =
      (X - C (r : ℂ)) * (X ^ 2 + C (r : ℂ) * X + C ((r ^ 2 - 1 : ℝ) : ℂ)) := by
    have hrC : (r : ℂ) ^ 3 - (r : ℂ) - 1 = 0 := by exact_mod_cast hr_eq
    have hpoly : plasticPoly.map (Int.castRingHom ℂ) = X ^ 3 - X - 1 := by
      simp [plasticPoly]
    rw [hpoly]
    calc X ^ 3 - X - 1
        = (X - C (r : ℂ)) * (X ^ 2 + C (r : ℂ) * X + C ((r ^ 2 - 1 : ℝ) : ℂ)) +
            C ((r : ℂ) ^ 3 - (r : ℂ) - 1) := by
          push_cast
          simp only [map_sub, map_pow, map_one]
          ring
      _ = (X - C (r : ℂ)) * (X ^ 2 + C (r : ℂ) * X + C ((r ^ 2 - 1 : ℝ) : ℂ)) := by
          rw [hrC, map_zero, add_zero]
  set Q : Polynomial ℂ := X ^ 2 + C (r : ℂ) * X + C ((r ^ 2 - 1 : ℝ) : ℂ)
  have hdisc : 0 < 3 * r ^ 2 - 4 := by nlinarith
  set y : ℝ := Real.sqrt (3 * r ^ 2 - 4) / 2
  set z₁ : ℂ := ⟨-r / 2, y⟩
  set z₂ : ℂ := ⟨-r / 2, -y⟩
  have hy2 : y ^ 2 = (3 * r ^ 2 - 4) / 4 := by
    simp only [y, div_pow, Real.sq_sqrt (le_of_lt hdisc)]
    ring
  have hQfac : Q = (X - C z₁) * (X - C z₂) := by
    have hzadd : z₁ + z₂ = -(r : ℂ) := by
      apply Complex.ext
      · simp [z₁, z₂]
      · simp [z₁, z₂]
    have hzmul : z₁ * z₂ = ((r ^ 2 - 1 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [z₁, z₂, Complex.mul_re, Complex.ofReal_re]
        nlinarith
      · simp only [z₁, z₂, Complex.mul_im, Complex.ofReal_im]
        ring
    calc Q = X ^ 2 - C (z₁ + z₂) * X + C (z₁ * z₂) := by
          simp [Q, hzadd, hzmul]
      _ = (X - C z₁) * (X - C z₂) := by
          simp only [map_add, map_mul]
          ring
  have hnorm_sq : ‖z₁‖ ^ 2 = r ^ 2 - 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [z₁, Complex.normSq_apply]
    nlinarith
  have hr_pos : 0 < r := by linarith
  have hr_gt1 : 1 < r := by linarith
  have hr_inv : r ^ 2 - 1 = 1 / r := by
    have hr0 : r ≠ 0 := ne_of_gt hr_pos
    field_simp [hr0]
    linarith
  have hz1_lt : ‖z₁‖ < 1 := by
    have hlt : ‖z₁‖ ^ 2 < 1 ^ 2 := by
      rw [hnorm_sq, hr_inv, one_pow, div_lt_one hr_pos]
      exact hr_gt1
    nlinarith [norm_nonneg z₁]
  have hz2_lt : ‖z₂‖ < 1 := by
    have hnorm2 : ‖z₂‖ = ‖z₁‖ := by
      have : z₂ = conj z₁ := by apply Complex.ext <;> simp [z₁, z₂]
      rw [this, Complex.norm_conj]
    rwa [hnorm2]
  rw [theta0, mahlerMeasure_eq_mahlerMeasureC, hfac, hQfac,
    mahlerMeasureC_mul, mahlerMeasureC_mul,
    mahlerMeasureC_X_sub_C, mahlerMeasureC_X_sub_C, mahlerMeasureC_X_sub_C]
  have hnr : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
  rw [hnr, max_eq_right (le_of_lt hr_gt1),
    max_eq_left (le_of_lt hz1_lt), max_eq_left (le_of_lt hz2_lt)]
  ring

theorem theta0_gt_lo : (1324717 : ℝ) / 1000000 < theta0 := by
  obtain ⟨r, hlo, _, _, hEq⟩ := plasticPoly_mahlerMeasure_bracket
  rwa [hEq]

theorem theta0_lt_hi : theta0 < (1324718 : ℝ) / 1000000 := by
  obtain ⟨r, _, hhi, _, hEq⟩ := plasticPoly_mahlerMeasure_bracket
  rwa [hEq]

theorem lehmerTracePoly_natDegree : lehmerTracePoly.natDegree = 5 := by
  unfold lehmerTracePoly
  compute_degree!

theorem lehmerTracePoly_ne_zero : lehmerTracePoly ≠ 0 := by
  intro h
  have := lehmerTracePoly_natDegree
  simp [h] at this

theorem lehmerPoly_eq_recipFromTrace :
    recipFromTrace 5 lehmerTracePoly = lehmerPoly := by
  have h5 : recipFromTrace 5 lehmerTracePoly =
      C (lehmerTracePoly.coeff 0) * X ^ 5 * (X ^ 2 + 1) ^ 0 +
      C (lehmerTracePoly.coeff 1) * X ^ 4 * (X ^ 2 + 1) ^ 1 +
      C (lehmerTracePoly.coeff 2) * X ^ 3 * (X ^ 2 + 1) ^ 2 +
      C (lehmerTracePoly.coeff 3) * X ^ 2 * (X ^ 2 + 1) ^ 3 +
      C (lehmerTracePoly.coeff 4) * X ^ 1 * (X ^ 2 + 1) ^ 4 +
      C (lehmerTracePoly.coeff 5) * X ^ 0 * (X ^ 2 + 1) ^ 5 := by
    simp [recipFromTrace, Finset.sum_range_succ]
  have hc0 : lehmerTracePoly.coeff 0 = 3 := by simp [lehmerTracePoly]
  have hc1 : lehmerTracePoly.coeff 1 = 4 := by simp [lehmerTracePoly]
  have hc2 : lehmerTracePoly.coeff 2 = -5 := by simp [lehmerTracePoly, Polynomial.coeff_X]
  have hc3 : lehmerTracePoly.coeff 3 = -5 := by simp [lehmerTracePoly, Polynomial.coeff_X]
  have hc4 : lehmerTracePoly.coeff 4 = 1 := by simp [lehmerTracePoly, Polynomial.coeff_X]
  have hc5 : lehmerTracePoly.coeff 5 = 1 := by simp [lehmerTracePoly, Polynomial.coeff_X]
  rw [h5, hc0, hc1, hc2, hc3, hc4, hc5]
  unfold lehmerPoly
  simp only [pow_zero, pow_one, map_one, map_neg, map_ofNat]
  ring

theorem lehmerPoly_isSelfRecip : IsSelfRecip lehmerPoly := by
  rw [← lehmerPoly_eq_recipFromTrace]
  exact recipFromTrace_isSelfRecip lehmerTracePoly_natDegree lehmerTracePoly_ne_zero

theorem lehmerPoly_natDegree : lehmerPoly.natDegree = 10 := by
  rw [← lehmerPoly_eq_recipFromTrace]
  exact recipFromTrace_natDegree lehmerTracePoly_natDegree lehmerTracePoly_ne_zero

theorem lehmerPoly_tracePoly : tracePoly lehmerPoly = lehmerTracePoly :=
  tracePoly_eq_of_recipFromTrace lehmerTracePoly_natDegree lehmerTracePoly_ne_zero
    lehmerPoly_eq_recipFromTrace

theorem lehmerTracePoly_eval_gammaSub :
    aeval gammaSub lehmerTracePoly = -(37717322096892811638008143 : ℚ) / 10 ^ 30 := by
  unfold lehmerTracePoly gammaSub
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X]
  norm_num

theorem lehmerTracePoly_eval_gammaSub_neg :
    aeval gammaSub lehmerTracePoly < 0 := by
  rw [lehmerTracePoly_eval_gammaSub]
  norm_num

theorem lehmerTracePoly_eval_gammaSup_pos :
    0 < aeval gammaSup lehmerTracePoly := by
  unfold lehmerTracePoly gammaSup
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X]
  norm_num

/-- Helper: given `γ ∈ (-2, 2)`, the quadratic `X^2 - γ X + 1` over `ℂ` has Mahler measure `1`. -/
theorem mahlerMeasureC_quad_of_abs_lt_two {γ : ℝ} (hlo : -2 < γ) (hhi : γ < 2) :
    mahlerMeasureC (X ^ 2 - C (γ : ℂ) * X + 1) = 1 := by
  have hdisc : 0 < 4 - γ ^ 2 := by nlinarith
  set y : ℝ := Real.sqrt (4 - γ ^ 2) / 2
  set z₁ : ℂ := ⟨γ / 2, y⟩
  set z₂ : ℂ := ⟨γ / 2, -y⟩
  have hy2 : y ^ 2 = (4 - γ ^ 2) / 4 := by
    simp only [y, div_pow, Real.sq_sqrt (le_of_lt hdisc)]
    ring
  have hfac : X ^ 2 - C (γ : ℂ) * X + 1 = (X - C z₁) * (X - C z₂) := by
    have hzadd : z₁ + z₂ = (γ : ℂ) := by
      apply Complex.ext
      · simp [z₁, z₂]
      · simp [z₁, z₂]
    have hzmul : z₁ * z₂ = 1 := by
      apply Complex.ext
      · simp [z₁, z₂, Complex.mul_re]; linarith
      · simp [z₁, z₂, Complex.mul_im]; ring
    calc X ^ 2 - C (γ : ℂ) * X + 1
        = X ^ 2 - C (z₁ + z₂) * X + C (z₁ * z₂) := by simp [hzadd, hzmul]
      _ = (X - C z₁) * (X - C z₂) := by simp only [map_add, map_mul]; ring
  have hnorm1 : ‖z₁‖ = 1 := by
    have hsq : ‖z₁‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [z₁, Complex.normSq_apply]
      nlinarith
    nlinarith [norm_nonneg z₁]
  have hnorm2 : ‖z₂‖ = 1 := by
    have : z₂ = conj z₁ := by apply Complex.ext <;> simp [z₁, z₂]
    rw [this, Complex.norm_conj, hnorm1]
  rw [hfac, mahlerMeasureC_mul, mahlerMeasureC_X_sub_C, mahlerMeasureC_X_sub_C,
    hnorm1, hnorm2]
  simp

/-- Helper: given `γ > 2`, there is a unique `τ > 1` with `τ + τ⁻¹ = γ`, and
`mahlerMeasureC (X^2 - γ X + 1) = τ`. -/
theorem mahlerMeasureC_quad_of_two_lt {γ : ℝ} (hγ : 2 < γ) :
    ∃ τ : ℝ, 1 < τ ∧ τ + τ⁻¹ = γ ∧
      mahlerMeasureC (X ^ 2 - C (γ : ℂ) * X + 1) = τ := by
  have hdisc : 0 < γ ^ 2 - 4 := by nlinarith
  set τ : ℝ := (γ + Real.sqrt (γ ^ 2 - 4)) / 2
  set τ' : ℝ := (γ - Real.sqrt (γ ^ 2 - 4)) / 2
  have hsq : Real.sqrt (γ ^ 2 - 4) ^ 2 = γ ^ 2 - 4 := Real.sq_sqrt (le_of_lt hdisc)
  have hsqrt_pos : 0 < Real.sqrt (γ ^ 2 - 4) := Real.sqrt_pos.mpr hdisc
  have hτ_gt : 1 < τ := by
    simp only [τ]
    linarith
  have hprod : τ * τ' = 1 := by
    simp only [τ, τ']
    nlinarith
  have hτ'_eq : τ' = τ⁻¹ := eq_inv_of_mul_eq_one_right hprod
  have hsum : τ + τ⁻¹ = γ := by
    rw [← hτ'_eq]
    simp only [τ, τ']
    ring
  have hτ'_pos : 0 < τ' := by
    rw [hτ'_eq]
    exact inv_pos.mpr (by linarith)
  have hτ'_lt : τ' < 1 := by
    rw [hτ'_eq]
    exact inv_lt_one_of_one_lt₀ hτ_gt
  have hfac : X ^ 2 - C (γ : ℂ) * X + 1 = (X - C (τ : ℂ)) * (X - C (τ' : ℂ)) := by
    have hsumC : (τ : ℂ) + (τ' : ℂ) = (γ : ℂ) := by
      have : τ + τ' = γ := by rw [hτ'_eq]; exact hsum
      exact_mod_cast this
    have hprodC : (τ : ℂ) * (τ' : ℂ) = 1 := by exact_mod_cast hprod
    calc X ^ 2 - C (γ : ℂ) * X + 1
        = X ^ 2 - C ((τ : ℂ) + (τ' : ℂ)) * X + C ((τ : ℂ) * (τ' : ℂ)) := by
          simp [hsumC, hprodC]
      _ = (X - C (τ : ℂ)) * (X - C (τ' : ℂ)) := by
          simp only [map_add, map_mul]; ring
  refine ⟨τ, hτ_gt, hsum, ?_⟩
  rw [hfac, mahlerMeasureC_mul, mahlerMeasureC_X_sub_C, mahlerMeasureC_X_sub_C]
  have hn1 : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hn2 : ‖(τ' : ℂ)‖ = τ' := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ'_pos]
  rw [hn1, hn2, max_eq_right (le_of_lt hτ_gt), max_eq_left (le_of_lt hτ'_lt), mul_one]

/-- Helper: given a monic degree-`m` polynomial `Q ∈ ℤ[X]` factoring over `ℝ` into `∏ (X - γ_i)`,
`recipFromTrace m Q` factors over `ℂ` into `∏ (X^2 - γ_i X + 1)`. -/
theorem recipFromTrace_eq_prod_quad {m : ℕ} {Q : Polynomial ℤ} {γs : Fin m → ℝ}
    (hQdeg : Q.natDegree ≤ m)
    (hQfac : Q.map (Int.castRingHom ℝ) = ∏ i : Fin m, (X - C (γs i))) :
    (recipFromTrace m Q).map (Int.castRingHom ℂ) =
      ∏ i : Fin m, (X ^ 2 - C ((γs i : ℂ)) * X + 1) := by
  have hQfacC : Q.map (Int.castRingHom ℂ) = ∏ i : Fin m, (X - C (γs i : ℂ)) := by
    have hcomp : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    have h1 := congrArg (Polynomial.map Complex.ofRealHom) hQfac
    rw [Polynomial.map_map, hcomp] at h1
    simpa [Polynomial.map_prod] using h1
  set LHS : Polynomial ℂ := (recipFromTrace m Q).map (Int.castRingHom ℂ)
  set RHS : Polynomial ℂ := ∏ i : Fin m, (X ^ 2 - C (γs i : ℂ) * X + 1)
  have heval : ∀ z : ℂ, z ≠ 0 → LHS.eval z = RHS.eval z := by
    intro z hz
    have hL : LHS.eval z = aeval z (recipFromTrace m Q) := by
      simp [LHS, Polynomial.aeval_def, Polynomial.eval_map]
    rw [hL, recipFromTrace_aeval m Q hQdeg hz]
    have hQev : aeval (z + z⁻¹) Q = (Q.map (Int.castRingHom ℂ)).eval (z + z⁻¹) := by
      simp [Polynomial.aeval_def, Polynomial.eval_map]
    rw [hQev, hQfacC, Polynomial.eval_prod]
    simp only [RHS, Polynomial.eval_prod]
    have hpow : z ^ m = ∏ _i : Fin m, z := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
    field_simp [hz]
    ring
  have hdiff : LHS - RHS = 0 := by
    by_contra hne
    have hfin := Polynomial.finite_setOfPred_isRoot hne
    have hinf : (Set.univ \ {(0 : ℂ)}).Infinite :=
      Set.infinite_univ.sdiff (Set.finite_singleton 0)
    have hsub : (Set.univ \ {(0 : ℂ)}) ⊆ {z : ℂ | (LHS - RHS).IsRoot z} := by
      intro z hz
      have hz0 : z ≠ 0 := by simpa using hz.2
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
      exact heval z hz0
    exact hinf (hfin.subset hsub)
  exact sub_eq_zero.mp hdiff

/-- Complete pure-kernel root factorization of Lehmer's trace polynomial `Q_{L₁₀}` and
unconditional rational brackets for `Ω₀` and `Ω₀ + Ω₀⁻¹`. -/
theorem lehmerTracePoly_roots_structure :
    ∃ (γ₁ : ℝ) (γs : Fin 4 → ℝ),
      (gammaSub : ℝ) < γ₁ ∧
      γ₁ < (gammaSup : ℝ) ∧
      (∀ i : Fin 4, -2 < γs i ∧ γs i < 2) ∧
      lehmerTracePoly.map (Int.castRingHom ℝ) =
        (X - C γ₁) * ∏ i : Fin 4, (X - C (γs i)) ∧
      1 < omega0 ∧
      omega0 + omega0⁻¹ = γ₁ := by
  set f : ℝ → ℝ := fun t => (lehmerTracePoly.map (Int.castRingHom ℝ)).eval t
  have hf_eq : ∀ t : ℝ, f t = t ^ 5 + t ^ 4 - 5 * t ^ 3 - 5 * t ^ 2 + 4 * t + 3 := by
    intro t
    simp [f, lehmerTracePoly]
  have hcont : Continuous f := by
    have : f = fun t : ℝ => t ^ 5 + t ^ 4 - 5 * t ^ 3 - 5 * t ^ 2 + 4 * t + 3 := funext hf_eq
    rw [this]
    fun_prop
  have find_root : ∀ a b : ℝ, a < b → (f a < 0 ∧ 0 < f b ∨ 0 < f a ∧ f b < 0) →
      ∃ r : ℝ, a < r ∧ r < b ∧ f r = 0 := by
    intro a b hab hsign
    rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc (le_of_lt hab) hcont.continuousOn
        ⟨le_of_lt ha, le_of_lt hb⟩
      exact ⟨r, lt_of_le_of_ne hr.1 (fun h => by rw [← h] at hfr; linarith),
        lt_of_le_of_ne hr.2 (fun h => by rw [h] at hfr; linarith), hfr⟩
    · obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc' (le_of_lt hab) hcont.continuousOn
        ⟨le_of_lt hb, le_of_lt ha⟩
      exact ⟨r, lt_of_le_of_ne hr.1 (fun h => by rw [← h] at hfr; linarith),
        lt_of_le_of_ne hr.2 (fun h => by rw [h] at hfr; linarith), hfr⟩
  obtain ⟨r₂, hr₂_lo, hr₂_hi, hr₂⟩ := find_root (-2) (-17 / 10) (by norm_num)
    (Or.inl ⟨by rw [hf_eq]; norm_num, by rw [hf_eq]; norm_num⟩)
  obtain ⟨r₃, hr₃_lo, hr₃_hi, hr₃⟩ := find_root (-17 / 10) (-1) (by norm_num)
    (Or.inr ⟨by rw [hf_eq]; norm_num, by rw [hf_eq]; norm_num⟩)
  obtain ⟨r₄, hr₄_lo, hr₄_hi, hr₄⟩ := find_root (-1) 0 (by norm_num)
    (Or.inl ⟨by rw [hf_eq]; norm_num, by rw [hf_eq]; norm_num⟩)
  obtain ⟨r₅, hr₅_lo, hr₅_hi, hr₅⟩ := find_root 0 2 (by norm_num)
    (Or.inr ⟨by rw [hf_eq]; norm_num, by rw [hf_eq]; norm_num⟩)
  obtain ⟨r₁, hr₁_lo, hr₁_hi, hr₁⟩ := find_root (gammaSub : ℝ) (gammaSup : ℝ)
    (by norm_num [gammaSub, gammaSup])
    (Or.inl ⟨by rw [hf_eq]; norm_num [gammaSub], by rw [hf_eq]; norm_num [gammaSup]⟩)
  let γs : Fin 4 → ℝ := ![r₂, r₃, r₄, r₅]
  have hγs_bd : ∀ i : Fin 4, -2 < γs i ∧ γs i < 2 := by
    intro i
    fin_cases i <;> dsimp [γs] <;> constructor <;> linarith
  set Qℝ : Polynomial ℝ := lehmerTracePoly.map (Int.castRingHom ℝ)
  set Pfac : Polynomial ℝ := (X - C r₁) * ∏ i : Fin 4, (X - C (γs i))
  have hQmon : Qℝ.Monic := by
    have hm : lehmerTracePoly.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, lehmerTracePoly_natDegree]
      simp [lehmerTracePoly, Polynomial.coeff_X]
    exact hm.map (Int.castRingHom ℝ)
  have hQdeg : Qℝ.natDegree = 5 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, lehmerTracePoly_natDegree]
  have hPfac_eq : Pfac = (X - C r₁) * ((X - C r₂) * (X - C r₃) * (X - C r₄) * (X - C r₅)) := by
    simp only [Pfac, Fin.prod_univ_four, γs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
  have hPmon : Pfac.Monic := by
    rw [hPfac_eq]
    exact (Polynomial.monic_X_sub_C _).mul ((((Polynomial.monic_X_sub_C _).mul
      (Polynomial.monic_X_sub_C _)).mul (Polynomial.monic_X_sub_C _)).mul
      (Polynomial.monic_X_sub_C _))
  have hPdeg : Pfac.natDegree = 5 := by
    rw [hPfac_eq]
    have hne : ∀ x : ℝ, (X - C x : Polynomial ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero
    rw [Polynomial.natDegree_mul (hne _) (mul_ne_zero (mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _)) (hne _)),
      Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _)) (hne _),
      Polynomial.natDegree_mul (mul_ne_zero (hne _) (hne _)) (hne _),
      Polynomial.natDegree_mul (hne _) (hne _)]
    simp
  have hdvd : Pfac ∣ Qℝ := by
    have hg2 : (2 : ℝ) < (gammaSub : ℝ) := by norm_num [gammaSub]
    have hcop : ∀ a b : ℝ, a ≠ b → IsCoprime (X - C a) (X - C b) := fun a b hab =>
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
    have hd1 : X - C r₁ ∣ Qℝ := Polynomial.dvd_iff_isRoot.mpr hr₁
    have hd2 : X - C r₂ ∣ Qℝ := Polynomial.dvd_iff_isRoot.mpr hr₂
    have hd3 : X - C r₃ ∣ Qℝ := Polynomial.dvd_iff_isRoot.mpr hr₃
    have hd4 : X - C r₄ ∣ Qℝ := Polynomial.dvd_iff_isRoot.mpr hr₄
    have hd5 : X - C r₅ ∣ Qℝ := Polynomial.dvd_iff_isRoot.mpr hr₅
    have h23 : (X - C r₂) * (X - C r₃) ∣ Qℝ :=
      (hcop r₂ r₃ (ne_of_lt (by linarith))).mul_dvd hd2 hd3
    have h234 : (X - C r₂) * (X - C r₃) * (X - C r₄) ∣ Qℝ :=
      ((hcop r₂ r₄ (ne_of_lt (by linarith))).mul_left (hcop r₃ r₄ (ne_of_lt (by linarith)))).mul_dvd
        h23 hd4
    have h2345 : (X - C r₂) * (X - C r₃) * (X - C r₄) * (X - C r₅) ∣ Qℝ :=
      (((hcop r₂ r₅ (ne_of_lt (by linarith))).mul_left (hcop r₃ r₅ (ne_of_lt (by linarith)))).mul_left
        (hcop r₄ r₅ (ne_of_lt (by linarith)))).mul_dvd h234 hd5
    rw [hPfac_eq]
    refine (((((hcop r₁ r₂ (ne_of_gt (by linarith))).mul_right
      (hcop r₁ r₃ (ne_of_gt (by linarith)))).mul_right
      (hcop r₁ r₄ (ne_of_gt (by linarith)))).mul_right
      (hcop r₁ r₅ (ne_of_gt (by linarith))))).mul_dvd hd1 h2345
  obtain ⟨R, hR⟩ := hdvd
  have hRne : R ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hR; exact hQmon.ne_zero hR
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
  have hr₁_gt2 : 2 < r₁ := by
    have : (2 : ℝ) < (gammaSub : ℝ) := by norm_num [gammaSub]
    linarith
  obtain ⟨τ, hτ_gt, hτ_sum, hτ_mm⟩ := mahlerMeasureC_quad_of_two_lt hr₁_gt2
  have hL10_fac : lehmerPoly.map (Int.castRingHom ℂ) =
      (X ^ 2 - C (r₁ : ℂ) * X + 1) * ∏ i : Fin 4, (X ^ 2 - C (γs i : ℂ) * X + 1) := by
    let allγ : Fin 5 → ℝ := Fin.cons r₁ γs
    have hQ5 : Qℝ = ∏ i : Fin 5, (X - C (allγ i)) := by
      rw [hQeq, Fin.prod_univ_succ]
      simp [Pfac, allγ]
    have h5 := recipFromTrace_eq_prod_quad (m := 5) (Q := lehmerTracePoly)
      (le_of_eq lehmerTracePoly_natDegree) hQ5
    rw [lehmerPoly_eq_recipFromTrace, Fin.prod_univ_succ] at h5
    simpa [allγ] using h5
  have hω_eq : omega0 = τ := by
    rw [omega0, mahlerMeasure_eq_mahlerMeasureC, hL10_fac, mahlerMeasureC_mul, hτ_mm]
    have hprod1 : mahlerMeasureC (∏ i : Fin 4, (X ^ 2 - C (γs i : ℂ) * X + 1)) = 1 := by
      have hm : ∀ (s : Finset (Fin 4)),
          mahlerMeasureC (∏ i ∈ s, (X ^ 2 - C (γs i : ℂ) * X + 1)) = 1 := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, mahlerMeasureC_mul,
            mahlerMeasureC_quad_of_abs_lt_two (hγs_bd a).1 (hγs_bd a).2, ih, one_mul]
      exact hm Finset.univ
    rw [hprod1, mul_one]
  exact ⟨r₁, γs, hr₁_lo, hr₁_hi, hγs_bd, hQeq, by rwa [hω_eq], by rwa [hω_eq]⟩

theorem omega0_gt_one : 1 < omega0 := by
  obtain ⟨_, _, _, _, _, _, h1, _⟩ := lehmerTracePoly_roots_structure
  exact h1

theorem omega0_trace_gt_gammaSub : (gammaSub : ℝ) < omega0 + omega0⁻¹ := by
  obtain ⟨γ₁, _, hlo, _, _, _, _, hsum⟩ := lehmerTracePoly_roots_structure
  rwa [hsum]

theorem omega0_trace_lt_gammaSup : omega0 + omega0⁻¹ < (gammaSup : ℝ) := by
  obtain ⟨γ₁, _, _, hhi, _, _, _, hsum⟩ := lehmerTracePoly_roots_structure
  rwa [hsum]

theorem omega0_gt_lo : (1176280 : ℝ) / 1000000 < omega0 := by
  obtain ⟨γ₁, γs, _, _, hγs, hfac, h1, hsum⟩ := lehmerTracePoly_roots_structure
  set t : ℝ := (1176280 : ℝ) / 1000000
  set g : ℝ := t + t⁻¹
  have hg_gt2 : 2 < g := by norm_num [g, t]
  have hprod_pos : 0 < ∏ i : Fin 4, (g - γs i) := by
    refine Finset.prod_pos fun i _ => ?_
    have := (hγs i).2
    linarith
  have heval_neg : (lehmerTracePoly.map (Int.castRingHom ℝ)).eval g < 0 := by
    simp only [lehmerTracePoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    norm_num [g, t]
  rw [hfac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod] at heval_neg
  have heval_eq : (∏ i : Fin 4, (X - C (γs i)).eval g) = ∏ i : Fin 4, (g - γs i) := by
    refine Finset.prod_congr rfl fun i _ => by simp
  rw [heval_eq] at heval_neg
  have hglt : g < γ₁ := by nlinarith
  rw [← hsum] at hglt
  have hpos : 0 < omega0 := by linarith
  by_contra hle
  push Not at hle
  have hmul : (omega0 + omega0⁻¹) * omega0 = omega0 ^ 2 + 1 := by field_simp [ne_of_gt hpos]
  have hlt : g * omega0 < omega0 ^ 2 + 1 := by
    rw [← hmul]
    exact mul_lt_mul_of_pos_right hglt hpos
  have hquad : (omega0 - t) * (omega0 - t⁻¹) ≤ 0 := by
    have htinv : t⁻¹ < omega0 := by norm_num [t]; linarith
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr (le_of_lt htinv))
  have hexp : (omega0 - t) * (omega0 - t⁻¹) = omega0 ^ 2 + 1 - g * omega0 := by
    have ht0 : t ≠ 0 := by norm_num [t]
    simp only [g]
    field_simp [ht0]
    ring
  rw [hexp] at hquad
  linarith

theorem omega0_lt_hi : omega0 < (1176281 : ℝ) / 1000000 := by
  obtain ⟨γ₁, γs, _, _, hγs, hfac, h1, hsum⟩ := lehmerTracePoly_roots_structure
  set t : ℝ := (1176281 : ℝ) / 1000000
  set g : ℝ := t + t⁻¹
  have hg_gt2 : 2 < g := by norm_num [g, t]
  have hprod_pos : 0 < ∏ i : Fin 4, (g - γs i) := by
    refine Finset.prod_pos fun i _ => ?_
    have := (hγs i).2
    linarith
  have heval_pos : 0 < (lehmerTracePoly.map (Int.castRingHom ℝ)).eval g := by
    simp only [lehmerTracePoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    norm_num [g, t]
  rw [hfac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod] at heval_pos
  have heval_eq : (∏ i : Fin 4, (X - C (γs i)).eval g) = ∏ i : Fin 4, (g - γs i) := by
    refine Finset.prod_congr rfl fun i _ => by simp
  rw [heval_eq] at heval_pos
  have hggt : γ₁ < g := by nlinarith
  rw [← hsum] at hggt
  have hpos : 0 < omega0 := by linarith
  by_contra hge
  push Not at hge
  have hmul : (omega0 + omega0⁻¹) * omega0 = omega0 ^ 2 + 1 := by field_simp [ne_of_gt hpos]
  have hlt : omega0 ^ 2 + 1 < g * omega0 := by
    rw [← hmul]
    exact mul_lt_mul_of_pos_right hggt hpos
  have hquad : 0 ≤ (omega0 - t) * (omega0 - t⁻¹) := by
    have htinv : t⁻¹ < omega0 := by norm_num [t]; linarith
    exact mul_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr (le_of_lt htinv))
  have hexp : (omega0 - t) * (omega0 - t⁻¹) = omega0 ^ 2 + 1 - g * omega0 := by
    have ht0 : t ≠ 0 := by norm_num [t]
    simp only [g]
    field_simp [ht0]
    ring
  rw [hexp] at hquad
  linarith

theorem omega0_lt_six_fifths : omega0 < (6 : ℝ) / 5 := by
  have := omega0_lt_hi
  linarith

theorem six_fifths_lt_theta0 : (6 : ℝ) / 5 < theta0 := by
  have := theta0_gt_lo
  linarith

/-! ## Unit-Circle Reciprocity and Irreducible Factor Extraction -/

/-- Unconditional complex-conjugation proof (no Kronecker hypothesis needed): every monic
integer polynomial `P` with `P(0) ≠ 0` and `M(P) = 1` has all complex roots on the unit circle
`|r| = 1`, where `r⁻¹ = starRingEnd ℂ r`, forcing `P* = P(0) * P`. -/
theorem recipPoly_eq_constCoeff_mul_of_mahler_eq_one
    {P : Polynomial ℤ} (hmon : P.Monic)
    (h0 : P.coeff 0 ≠ 0) (hm : mahlerMeasure P = 1) :
    recipPoly P = C (P.coeff 0) * P := by
  have hPne : P ≠ 0 := hmon.ne_zero
  set PC : Polynomial ℂ := P.map (Int.castRingHom ℂ)
  have hPCne : PC ≠ 0 := map_intCast_ne_zero hPne
  have hPCmon : PC.Monic := hmon.map (Int.castRingHom ℂ)
  have hPC0 : PC.coeff 0 ≠ 0 := by
    show (P.map (Int.castRingHom ℂ)).coeff 0 ≠ 0
    rw [Polynomial.coeff_map, eq_intCast]
    exact Int.cast_ne_zero.mpr h0
  have hroots_norm : ∀ r ∈ PC.roots, ‖r‖ = 1 := by
    intro r hr
    have hroot : PC.IsRoot r := (Polynomial.mem_roots hPCne).mp hr
    have haeval : aeval r P = 0 := by
      simpa [PC, Polynomial.IsRoot.def, Polynomial.aeval_def, Polynomial.eval_map] using hroot
    have hr_ne : r ≠ 0 := by
      intro hzero
      rw [Polynomial.IsRoot.def, hzero, ← Polynomial.coeff_zero_eq_eval_zero] at hroot
      exact hPC0 hroot
    have hle1 : ‖r‖ ≤ 1 := by
      have h1 := mahlerMeasure_root_le hPne haeval
      rw [hm] at h1
      exact le_trans (le_max_right _ _) h1
    have hrec_ne : recipPoly P ≠ 0 := by
      intro hz
      have := congrArg Polynomial.leadingCoeff hz
      rw [recipPoly_leadingCoeff h0, Polynomial.leadingCoeff_zero] at this
      exact h0 this
    have hinv_root : aeval r⁻¹ (recipPoly P) = 0 := by
      rw [recipPoly_aeval_inv P (inv_ne_zero hr_ne), inv_inv, haeval, mul_zero]
    have hinv_le1 : ‖r⁻¹‖ ≤ 1 := by
      have h2 := mahlerMeasure_root_le hrec_ne hinv_root
      rw [mahlerMeasure_recip h0, hm] at h2
      exact le_trans (le_max_right _ _) h2
    have hge1 : (1 : ℝ) ≤ ‖r‖ := by
      rw [norm_inv] at hinv_le1
      have hpos : (0 : ℝ) < ‖r‖ := norm_pos_iff.mpr hr_ne
      have hmul := mul_le_mul_of_nonneg_right hinv_le1 (le_of_lt hpos)
      rw [inv_mul_cancel₀ (ne_of_gt hpos), one_mul] at hmul
      exact hmul
    exact le_antisymm hle1 hge1
  have hfac : PC = (PC.roots.map fun r : ℂ => X - C r).prod := by
    have h := mahlerMeasureC_prod_linear PC
    rw [hPCmon.leadingCoeff, map_one, one_mul] at h
    exact h
  have hrev_lin : ∀ r : ℂ, r ≠ 0 → (X - C r).reverse = C (-r) * (X - C r⁻¹) := by
    intro r hr
    have hd : (X - C r).natDegree = 1 := Polynomial.natDegree_X_sub_C r
    ext i
    rcases i with _ | _ | i
    · simp [Polynomial.coeff_reverse, hd, hr]
    · simp [Polynomial.coeff_reverse, hd]
    · have hgt : 1 < i + 2 := by omega
      rw [Polynomial.coeff_reverse, hd, Polynomial.revAt_eq_self_of_lt hgt]
      simp [Polynomial.coeff_X]
  have hrev_prod : ∀ s : Multiset ℂ, (∀ r ∈ s, ‖r‖ = 1) →
      (s.map fun r : ℂ => X - C r).prod.reverse =
        C ((s.map fun r : ℂ => -r).prod) *
          (s.map fun r : ℂ => X - C (starRingEnd ℂ r)).prod := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty =>
      have h1 : (1 : Polynomial ℂ).reverse = 1 := by simpa using Polynomial.reverse_C (1 : ℂ)
      simp [h1]
    | cons a t ih =>
      have ha1 : ‖a‖ = 1 := hs a (Multiset.mem_cons_self a t)
      have ha_ne : a ≠ 0 := by intro hz; rw [hz, norm_zero] at ha1; norm_num at ha1
      have ht : ∀ r ∈ t, ‖r‖ = 1 := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
      have hconj : a⁻¹ = starRingEnd ℂ a := Complex.inv_eq_conj ha1
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.reverse_mul_of_domain,
        ih ht, hrev_lin a ha_ne, hconj, map_mul]
      ring
  have hconst : (PC.roots.map fun r : ℂ => -r).prod = ((P.coeff 0 : ℤ) : ℂ) := by
    have h0eval : PC.eval 0 = ((P.coeff 0 : ℤ) : ℂ) := by
      show (P.map (Int.castRingHom ℂ)).eval 0 = ((P.coeff 0 : ℤ) : ℂ)
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, eq_intCast]
    have hev : PC.eval 0 = (PC.roots.map fun r : ℂ => -r).prod := by
      calc PC.eval 0
          = ((PC.roots.map fun r : ℂ => X - C r).prod).eval 0 :=
              congrArg (Polynomial.eval 0) hfac
        _ = (PC.roots.map fun r : ℂ => -r).prod := by
            rw [Polynomial.eval_multiset_prod, Multiset.map_map]
            congr 1
            refine Multiset.map_congr rfl fun r _ => ?_
            simp [Function.comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact hev.symm.trans h0eval
  have hmap_conj : (PC.roots.map fun r : ℂ => X - C (starRingEnd ℂ r)).prod = PC := by
    have h1 : PC.map (starRingEnd ℂ) = PC := by
      show (P.map (Int.castRingHom ℂ)).map (starRingEnd ℂ) = P.map (Int.castRingHom ℂ)
      rw [Polynomial.map_map,
        RingHom.ext_int ((starRingEnd ℂ).comp (Int.castRingHom ℂ)) (Int.castRingHom ℂ)]
    have hm' : PC.map (starRingEnd ℂ) =
        (PC.roots.map fun r : ℂ => X - C (starRingEnd ℂ r)).prod := by
      calc PC.map (starRingEnd ℂ)
          = ((PC.roots.map fun r : ℂ => X - C r).prod).map (starRingEnd ℂ) :=
              congrArg (Polynomial.map (starRingEnd ℂ)) hfac
        _ = (PC.roots.map fun r : ℂ => X - C (starRingEnd ℂ r)).prod := by
            rw [Polynomial.map_multiset_prod, Multiset.map_map]
            congr 1
            refine Multiset.map_congr rfl fun r _ => ?_
            simp [Function.comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact hm'.symm.trans h1
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [← recipPoly_map_eq (Int.castRingHom ℂ) Int.cast_injective P,
    Polynomial.map_mul, Polynomial.map_C, eq_intCast]
  change PC.reverse = C ((P.coeff 0 : ℤ) : ℂ) * PC
  calc PC.reverse
      = (PC.roots.map fun r : ℂ => X - C r).prod.reverse := congrArg Polynomial.reverse hfac
    _ = C ((PC.roots.map fun r : ℂ => -r).prod) *
          (PC.roots.map fun r : ℂ => X - C (starRingEnd ℂ r)).prod :=
        hrev_prod PC.roots hroots_norm
    _ = C ((P.coeff 0 : ℤ) : ℂ) * PC := by rw [hconst, hmap_conj]

/-- Unconditional UFD lemma: any nonzero `P ∈ ℤ[X]` with `P(0) ≠ 0` and `1 < M(P)` has an
irreducible factor `R ∣ P` with `R(0) ≠ 0` and `1 < M(R)`. -/
theorem exists_irreducible_factor_mahler_gt_one {P : Polynomial ℤ}
    (hP : P ≠ 0) (h0 : P.coeff 0 ≠ 0) (hgt : 1 < mahlerMeasure P) :
    ∃ R : Polynomial ℤ, Irreducible R ∧ R ∣ P ∧ R.coeff 0 ≠ 0 ∧ 1 < mahlerMeasure R := by
  obtain ⟨f, hf_irr, hf_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors P hP
  obtain ⟨u, hu⟩ := hf_assoc
  have hu_unit : (u : Polynomial ℤ) = 1 ∨ (u : Polynomial ℤ) = -1 := by
    have hunit : IsUnit (u : Polynomial ℤ) := u.isUnit
    rw [Polynomial.isUnit_iff] at hunit
    obtain ⟨r, hr, hru⟩ := hunit
    rcases Int.isUnit_iff.mp hr with rfl | rfl
    · left; rw [← hru, map_one]
    · right; rw [← hru, map_neg, map_one]
  have hm_prod : mahlerMeasure P = (f.map mahlerMeasure).prod := by
    rw [← hu, mahlerMeasure_mul]
    have hmu : mahlerMeasure (u : Polynomial ℤ) = 1 := by
      rcases hu_unit with h1 | hneg
      · rw [h1, mahlerMeasure_one]
      · rw [hneg, mahlerMeasure_neg, mahlerMeasure_one]
    rw [hmu, mul_one]
    clear hu hu_unit hmu hgt h0 hP hf_irr u
    induction f using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.prod_cons, Multiset.map_cons, mahlerMeasure_mul, ih]
  have hex : ∃ R ∈ f, 1 < mahlerMeasure R := by
    by_contra hall
    push Not at hall
    have hle : (f.map mahlerMeasure).prod ≤ 1 := by
      clear hm_prod hu hu_unit hgt h0 hP u
      induction f using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        have ha_irr : Prime a := hf_irr a (Multiset.mem_cons_self a s)
        have ha_le : mahlerMeasure a ≤ 1 := hall a (Multiset.mem_cons_self a s)
        have ha_nn : 0 ≤ mahlerMeasure a := le_of_lt (mahlerMeasure_pos ha_irr.ne_zero)
        have hs_le : (s.map mahlerMeasure).prod ≤ 1 :=
          ih (fun x hx => hf_irr x (Multiset.mem_cons_of_mem hx))
             (fun x hx => hall x (Multiset.mem_cons_of_mem hx))
        have hs_nn : 0 ≤ (s.map mahlerMeasure).prod := by
          clear ih ha_irr ha_le ha_nn hs_le hall
          induction s using Multiset.induction_on with
          | empty => simp
          | cons b t iht =>
            have hb := hf_irr b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self b t))
            simp only [Multiset.map_cons, Multiset.prod_cons]
            exact mul_nonneg (le_of_lt (mahlerMeasure_pos hb.ne_zero))
              (iht fun x hx => hf_irr x (by
                rcases Multiset.mem_cons.mp hx with rfl | hx'
                · exact Multiset.mem_cons_self _ _
                · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx')))
        simp only [Multiset.map_cons, Multiset.prod_cons]
        nlinarith
    linarith
  obtain ⟨R, hRf, hRgt⟩ := hex
  have hRdvd : R ∣ P := by
    rw [← hu]
    exact dvd_mul_of_dvd_left (Multiset.dvd_prod hRf) _
  have hR0 : R.coeff 0 ≠ 0 := by
    intro hzero
    obtain ⟨S, hS⟩ := hRdvd
    have := congrArg (fun p : Polynomial ℤ => p.coeff 0) hS
    rw [Polynomial.mul_coeff_zero, hzero, zero_mul] at this
    exact h0 this
  exact ⟨R, (hf_irr R hRf).irreducible, hRdvd, hR0, hRgt⟩

end LehmerMahler
