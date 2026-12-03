/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LehmerMahler.Defs
public import LehmerMahler.Basic
public import LehmerMahler.SparsityAndPrefilter
public import LehmerMahler.Mod8SalemAndTwoBlock
public import LehmerMahler.LPCollapseAndSOS

/-!
# LehmerMahler

Pure-kernel Lean 4 (`v4.35.0`) formalization of Mahler-measure sparsity barriers,
coupled mod-8 Salem congruences, all-degree two-block reciprocal bounds, universal
`d = 12` continuous resultant-LP collapse, and exact `d = 8` SOS barrier crossing:

- `LehmerMahler.Defs`: All 37 public pure-term, tactic-free specification definitions
  matching `Challenge.lean` verbatim for exact Palomar Comparator kernel alignment.
- `LehmerMahler.Basic`: Reciprocal polynomial `recipPoly`, self-reciprocal and
  antireciprocal predicates, bidirectional trace polynomial transform (`recipFromTrace`,
  `tracePoly`, `tracePoly_spec`), exact complex-root Mahler measure `mahlerMeasure`,
  Jensen's formula (`log_mahlerMeasure_eq_circleAverage`), Lemma 1.1 deflation invariance
  (`mahlerMeasure_expand`), unconditional unit-circle self-inversiveness
  (`recipPoly_eq_constCoeff_mul_of_mahler_eq_one`, zero Kronecker hypothesis), plastic
  (`theta0`) and Lehmer (`omega0`, `lehmerTracePoly`) constants with unconditional exact
  rational root brackets, and the sole explicit classical external-theorem hypothesis
  (`SmythHypothesis`) with zero custom axioms.
- `LehmerMahler.SparsityAndPrefilter`: All-degree arbitrary-height `k ≤ 3` sparsity barrier
  (Theorem 1A, conditional on `SmythHypothesis`), unconditional unit-outer equal-inner
  quadrinomial factorization and `SmythHypothesis`-conditional height-1 barrier (Theorem 1B),
  `SmythHypothesis`-conditional self-inversiveness below `θ₀`, unconditional `|R(4)| > 47089/625 > 75`
  for monic self-reciprocal `R` of even degree `2r ≥ 4` with `M(R) < 1324718/10^6` and
  `SmythHypothesis`-conditional `x = 4` GCD pre-filter soundness (Lemma 1.2), plus `k = 5`
  pentanomial witnesses attaining `Ω₀` (Proposition 1C).
- `LehmerMahler.Mod8SalemAndTwoBlock`: Universal mod-4 and coupled mod-8 trace congruences;
  for normalized even-degree Salem traces `Q`, Gross–McMullen `|Q(2) Q(-2)| ≥ 3`, the coupled
  mod-8 second branch forcing `4 ∣ Q(0)`, `|Q(0)| ≥ 4`, and `|Q(2) Q(-2) Q(0)^2| ≥ 64` when
  `(|Q(2)|, |Q(-2)|) = (2, 2)` and `Q(0) ≠ 0`, plus degree-8 sharpness witnesses (Theorem 2A);
  and the unconditional AM-GM–Jensen two-block lower bound `M(P) ≥ (|c| + √(c^2 - 16)) / 2 ≥ 2`
  for `1 ≤ a < m`, `ε ∈ {-1, 1}`, and `|c| ≥ 4` (Theorem 2B).
- `LehmerMahler.LPCollapseAndSOS`: Constructive Arcsine-Jensen equilibrium duality and
  `θ`-excision impossibility for nonempty finite families of nonconstant integer trace
  polynomials (Theorem 3A), universal `d = 12` continuous-LP collapse across every nonempty
  finite positive cyclotomic order set, pure-kernel `decide` certification of the 16-node
  `N = 12` (`∑ p_k = 60`) certificate across all 18 cyclotomic trace polynomials up to `B = 8`
  (`φ(n) ≤ 8`), single-copy (`N = 1`) pure-kernel certificates across `B ∈ {1, 2, 4, 6, 8}`
  (`d ∈ {8, 16, 20, 26, 50}`) (Theorem 3B), and the `d = 8` SOS crossing `M(P) > 6/5 > Ω₀`
  for signed/reflected normalized degree-8 Salems and any-degree `P` with `|lc(P)| ≥ 2` (Theorem 3C).

Generated and checked by AI systems.
-/
