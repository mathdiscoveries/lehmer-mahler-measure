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
# LehmerMahler.Defs

Public pure-term, tactic-free specification definitions for `LehmerMahler`,
matching `Challenge.lean` verbatim in imports, opens, declaration order, and
kernel elaboration for exact Palomar Comparator alignment.

Generated and checked by AI systems.
-/

@[expose] public section

open scoped Polynomial BigOperators ComplexConjugate Real
open Polynomial Complex MeasureTheory Real

namespace LehmerMahler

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

end LehmerMahler
