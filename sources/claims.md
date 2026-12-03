# Canonical Claim Ledger — `lehmer-mahler-measure` (`LehmerMahler`)

Canonical claim ledger for statement-fidelity verification of `lean/Challenge.lean` and `lean/LehmerMahler/`.
Companion record: *Lehmer Mahler Measure and Salem Polynomial Theory: Sparsity Barriers (k ≤ 3 Arbitrary Height, Height-1 Quadrinomials, k = 5 Witnesses), Coupled Mod-8 Salem Congruences, Degree-8 Salem Crossing, and Universal d = 12 Continuous-LP Collapse* (planned companion URL `https://mathdiscoveries.org/results/lehmer-mahler-measure`, not yet published).

Every compared theorem (`C01`–`C60`, in exact `Challenge.lean` and `comparator.json` order) is stated below with exact checked quantifiers, domains, numeric constants, hypotheses, and conjuncts matching `Challenge.lean`. All 10 structural theorem families (`Lemma 1.1`, `Theorem 1A`, `Theorem 1B`, `Lemma 1.2`, `Proposition 1C` witnesses, `Theorem 2A`, `Theorem 2B`, `Theorem 3A`, `Theorem 3B`, `Theorem 3C`) — including all five single-copy (`N = 1`) cyclotomic LP bounds for `B ∈ {1, 2, 4, 6, 8}` (`d ∈ {8, 16, 20, 26, 50}`) — are formalized across these 60 compared theorems in pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`, zero `sorry` in the solution library outside the `60` intentional `Challenge.lean` theorem stubs, zero `admit`, zero `native_decide`, standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}` only): 54 theorems are proved completely unconditionally (including unconditional unit-circle self-inversiveness for monic `P` with `P(0) ≠ 0` and `M(P) = 1` without Kronecker's theorem), and 6 theorems (`C15`, `C20`, `C21`, `C23`, `C26`, `C27`) are parameterized explicitly by the sole cited external literature hypothesis `LehmerMahler.SmythHypothesis` (never axiomatized).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Coverage Summary

- **Main compared theorems (`22` of `60`, covering the headline results across all `10` structural theorem families):** `C02`–`C03` (Lemma 1.1), `C04` (unconditional unit-circle self-inversiveness), `C15` (Theorem 1A, conditional on `SmythHypothesis`), `C17` (Theorem 1B(1) factorization), `C20`–`C21` (Theorem 1B barriers, conditional on `SmythHypothesis`), `C23` (Lemma 1.2(1), conditional on `SmythHypothesis`), `C25`–`C26` (Lemma 1.2(2), with `C25` unconditional and `C26` conditional on `SmythHypothesis`), `C28` (Proposition 1C witnesses), `C31`–`C33` (Theorem 2A), `C36` (Theorem 2B), `C41` and `C43` (Theorem 3A), `C46`–`C47` and `C51` (Theorem 3B), and `C55`–`C56` (Theorem 3C).
- **Supporting compared theorems (`38` of `60`):** `C01`, `C05`–`C14`, `C16`, `C18`–`C19`, `C22`, `C24`, `C27` (conditional on `SmythHypothesis`), `C29`–`C30`, `C34`–`C35`, `C37`–`C40`, `C42`, `C44`–`C45`, `C48`–`C50`, `C52`–`C54`, `C57`–`C60`.
- **Total compared Lean 4 theorems (`Challenge.lean` / `Solution.lean` / `comparator.json`):** `60 / 60` pure-kernel theorems (`10` `.lean` files, `9,731` lines, `244` `#print axioms`-verified declarations in `Verify.lean`, `37` pure-term public definitions in `Challenge.lean` / `LehmerMahler/Defs.lean`, `115` public `Sanity.lean` theorems plus `5` private helper lemmas = `120` source lemma/theorem declarations: `43` non-vacuity witnesses for all `43` binder-bearing compared theorems omitting the cited `SmythHypothesis` premise + `72` affirmative/negative definition tests covering all `36` non-`Prop` surface definitions, and `17` zero-binder compared theorems).

## Section 0: Specification Definitions (`Challenge.lean` / `LehmerMahler/Defs.lean`)

All 37 public specification definitions are pure-term, tactic-free declarations shared verbatim between `Challenge.lean` and `LehmerMahler/Defs.lean`:

- `recipPoly P := P.reverse` on `Polynomial ℤ`; `IsSelfRecip P := recipPoly P = P`; `IsSignedSelfRecip P := recipPoly P = P ∨ recipPoly P = -P`.
- `recipFromTrace m Q := ∑_{j=0}^{m} C (Q.coeff j) * X ^ (m - j) * (X ^ 2 + 1) ^ j`; `tracePolyAux` is the total recursion `tracePolyAux 0 P := C (P.coeff 0)` and `tracePolyAux (m + 1) P := C c * X ^ (m + 1) + tracePolyAux m (divX (P - C c * (X ^ 2 + 1) ^ (m + 1)))` with `c = P.coeff (2 * (m + 1))` (inverting `recipFromTrace m` on polynomials of degree `≤ 2 * m` satisfying `P.reflect (2 * m) = P`, i.e., `P.coeff j = P.coeff (2 * m - j)` for `0 ≤ j ≤ 2 * m`, and recovering `Q` when `Q.natDegree ≤ m`), and `tracePoly P := tracePolyAux (P.natDegree / 2) P` (reconstructed by `recipFromTrace (P.natDegree / 2)` when `P` is self-reciprocal of even natural degree `2 * m`).
- `mahlerMeasureC P := ‖P.leadingCoeff‖ * ∏_{r ∈ P.roots} max 1 ‖r‖` on `Polynomial ℂ`; `mahlerMeasure P := |(P.leadingCoeff : ℝ)| * ∏_{r ∈ P.aroots ℂ} max 1 ‖r‖` on `Polynomial ℤ`.
- `plasticPoly := X ^ 3 - X - 1`, `theta0 := mahlerMeasure plasticPoly`; `lehmerPoly := X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1`, `lehmerTracePoly := X ^ 5 + X ^ 4 - 5 * X ^ 3 - 5 * X ^ 2 + 4 * X + 3`, `omega0 := mahlerMeasure lehmerPoly`; `gammaSub := 2026417 / 1000000 : ℚ`, `gammaSup := 2026418 / 1000000 : ℚ`.
- `SmythHypothesis : Prop := ∀ P : Polynomial ℤ, Irreducible P → P.coeff 0 ≠ 0 → ¬ IsSignedSelfRecip P → theta0 ≤ mahlerMeasure P` (citing C. J. Smyth, *Bull. London Math. Soc.* 3 (1971), 169–175, Theorem 1).
- `pentaDeg12A := X ^ 12 - X ^ 7 - X ^ 6 - X ^ 5 + 1`, `pentaDeg12B := X ^ 12 + X ^ 7 - X ^ 6 + X ^ 5 + 1`, `pentaDeg14Neg := X ^ 14 - X ^ 11 - X ^ 7 - X ^ 3 + 1`, `pentaNewmanDeg14 := X ^ 14 + X ^ 11 + X ^ 7 + X ^ 3 + 1`.
- `IsNormalizedSalemTrace Q m` holds when `Q ∈ ℤ[t]` is monic of `natDegree = m ≥ 2` and splits over `ℝ` as `(X - C γ₁) * ∏_{i : Fin (m - 1)} (X - C (γs i))` with `γ₁ > 2` and all `γs i ∈ (-2, 2)` (note: polynomial irreducibility is not required in the predicate, which makes Theorems 2A and 3C strictly stronger). `IsNormalizedSalemPoly P m` holds when `P ∈ ℤ[x]` is monic, self-reciprocal, has `natDegree = 2 * m` with `m ≥ 2`, and `IsNormalizedSalemTrace (tracePoly P) m`.
- `salemDeg8Branch1Poly := X ^ 8 - X ^ 5 - X ^ 4 - X ^ 3 + 1`, `salemDeg8Branch1Trace := X ^ 4 - 4 * X ^ 2 - X + 1`, `salemDeg8Branch2Poly := X ^ 8 - X ^ 6 - X ^ 5 - X ^ 3 - X ^ 2 + 1`, `salemDeg8Branch2Trace := X ^ 4 - 5 * X ^ 2 - X + 4`.
- `twoBlockPoly m a ε c := (X ^ (2 * m - a) + C ε) * (X ^ a + C ε) + C c * X ^ m`.
- `cyclotomicTracePoly n` equals `X - 2` if `n = 1`, `X + 2` if `n = 2`, and `tracePoly (cyclotomic n ℤ)` otherwise; `cyclotomicOrdersB8 := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 24, 30]`, `cyclotomicOrdersB2 := [1, 2, 3, 4, 6]`, `cyclotomicOrdersB4 := [1, 2, 3, 4, 5, 6, 8, 10, 12]`, and `cyclotomicOrdersB6 := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 18]`.
- Exact ordered rational certificate node lists (`List (ℤ × ℕ × ℕ)`, entries `(num, den, weight)`):
  - `universalD12CertNodes` (`16` entries, weight sum `60`): `[(-79, 40, 1), (-59, 30, 1), (-1887, 1000, 12), (-1469, 1000, 12), (-17, 15, 1), (-117, 200, 12), (-3, 20, 1), (-1, 120, 1), (1, 120, 1), (1, 30, 1), (7, 40, 1), (457, 500, 12), (167, 120, 1), (69, 40, 1), (109, 60, 1), (229, 120, 1)]`.
  - `singleCopyB2Deg16CertNodes` (`7` entries, weight sum `7`): `[(-59, 30, 1), (-29, 20, 1), (-17, 12, 1), (-2, 5, 1), (-29, 120, 1), (71, 60, 1), (169, 120, 1)]`.
  - `singleCopyB4Deg20CertNodes` (`9` entries, weight sum `9`): `[(-59, 30, 1), (-217, 120, 1), (-29, 20, 1), (-149, 120, 1), (-2, 5, 1), (-29, 120, 1), (47, 60, 1), (71, 60, 1), (28, 15, 1)]`.
  - `singleCopyB6Deg26CertNodes` (`12` entries, weight sum `12`): `[(-59, 30, 1), (-229, 120, 1), (-41, 24, 1), (-3, 2, 1), (-47, 40, 1), (-31, 40, 1), (-29, 120, 1), (47, 120, 1), (109, 120, 1), (73, 60, 1), (191, 120, 1), (39, 20, 1)]`.
  - `singleCopyB8Deg50CertNodes` (`22` entries, weight sum `24`): `[(-119, 60, 1), (-59, 30, 1), (-233, 120, 2), (-101, 60, 1), (-63, 40, 1), (-6, 5, 1), (-139, 120, 1), (-53, 60, 1), (-4, 5, 1), (-3, 8, 1), (7, 40, 2), (11, 40, 1), (47, 60, 1), (49, 60, 1), (33, 40, 1), (73, 60, 1), (29, 20, 1), (199, 120, 1), (67, 40, 1), (53, 30, 1), (233, 120, 1), (59, 30, 1)]`.

---

## Section 1: Compared Lean 4 Theorem Claims (`C01`–`C60`)

### 1.1 Foundations, Lemma 1.1 Deflation Invariance, Unit-Circle Self-Inversiveness, and Exact Constants (`C01`–`C11`)

- **C01 (`LehmerMahler.log_mahlerMeasure_eq_circleAverage` — supporting; Jensen's formula foundation):**
  For every nonzero integer polynomial P : Polynomial ℤ, Real.log (mahlerMeasure P) equals the unit-circle average circleAverage (fun z : ℂ => Real.log ‖aeval z P‖) 0 1 on the circle of center 0 and radius 1.

- **C02 (`LehmerMahler.mahlerMeasureC_expand` — main; Lemma 1.1 complex deflation invariance):**
  For every nonzero complex polynomial P : Polynomial ℂ and natural number g ≥ 1, mahlerMeasureC (Polynomial.expand ℂ g P) = mahlerMeasureC P.

- **C03 (`LehmerMahler.mahlerMeasure_expand` — main; Lemma 1.1 integer deflation invariance):**
  For every nonzero integer polynomial P : Polynomial ℤ and natural number g ≥ 1, mahlerMeasure (Polynomial.expand ℤ g P) = mahlerMeasure P.

- **C04 (`LehmerMahler.recipPoly_eq_constCoeff_mul_of_mahler_eq_one` — main; unconditional unit-circle self-inversiveness without Kronecker's theorem):**
  For every monic integer polynomial P : Polynomial ℤ with P.coeff 0 ≠ 0 and mahlerMeasure P = 1, we have recipPoly P = C (P.coeff 0) * P.

- **C05 (`LehmerMahler.plasticPoly_mahlerMeasure_bracket` — supporting; exact plastic constant bracket):**
  There exists a real number r satisfying 1324717 / 1000000 < r, r < 1324718 / 1000000, r ^ 3 - r - 1 = 0, and theta0 = r.

- **C06 (`LehmerMahler.lehmerTracePoly_eval_gammaSub` — supporting; exact rational trace evaluation at `γ_sub`):**
  Evaluating lehmerTracePoly at gammaSub = 2026417 / 1000000 in ℚ yields aeval gammaSub lehmerTracePoly = -(37717322096892811638008143 : ℚ) / 10 ^ 30.

- **C07 (`LehmerMahler.lehmerTracePoly_roots_structure` — supporting; Lehmer trace polynomial real-root structure):**
  There exist real numbers γ₁ and γs : Fin 4 → ℝ such that (gammaSub : ℝ) < γ₁ < (gammaSup : ℝ), -2 < γs i < 2 for all i : Fin 4, lehmerTracePoly.map (Int.castRingHom ℝ) = (X - C γ₁) * ∏ i : Fin 4, (X - C (γs i)), 1 < omega0, and omega0 + omega0⁻¹ = γ₁.

- **C08 (`LehmerMahler.omega0_gt_lo` — supporting; lower rational bound on `Ω₀`):**
  The Lehmer constant satisfies (1176280 : ℝ) / 1000000 < omega0.

- **C09 (`LehmerMahler.omega0_lt_hi` — supporting; upper rational bound on `Ω₀`):**
  The Lehmer constant satisfies omega0 < (1176281 : ℝ) / 1000000.

- **C10 (`LehmerMahler.omega0_lt_six_fifths` — supporting; `Ω₀ < 6/5`):**
  The Lehmer constant satisfies omega0 < (6 : ℝ) / 5.

- **C11 (`LehmerMahler.six_fifths_lt_theta0` — supporting; `6/5 < θ₀`):**
  The plastic constant satisfies (6 : ℝ) / 5 < theta0.

### 1.2 Prong 1: Sparsity Barriers (`k ≤ 4`), Pre-Filter Soundness (Lemma 1.2), and `k = 5` Witnesses (Proposition 1C) (`C12`–`C28`)

- **C12 (`LehmerMahler.mahlerMeasure_monomial_barrier` — supporting; Theorem 1A, `k = 1`):**
  For every nonzero integer c, either mahlerMeasure (C c) = 1 or 2 ≤ mahlerMeasure (C c).

- **C13 (`LehmerMahler.mahlerMeasure_binomial_barrier` — supporting; Theorem 1A, `k = 2`):**
  For every natural number d ≥ 1 and nonzero integers c₁, c₀, either mahlerMeasure (C c₁ * X ^ d + C c₀) = 1 or 2 ≤ mahlerMeasure (C c₁ * X ^ d + C c₀).

- **C14 (`LehmerMahler.trinomial_unit_dichotomy` — supporting; Theorem 1A, `k = 3` algebraic dichotomy):**
  For all natural numbers 0 < a < d and integers a_d, c, a_0 with a_d * a_d = 1, a_0 * a_0 = 1, and c ≠ 0, setting P = C a_d * X ^ d + C c * X ^ a + C a_0, one of three cases holds: (1) d = 2 * a, a_0 = a_d, and P = C a_d * Polynomial.expand ℤ a (X ^ 2 + C (a_d * c) * X + 1); (2) d = 2 * a, a_0 = -a_d, and P = C a_d * Polynomial.expand ℤ a (X ^ 2 + C (a_d * c) * X - 1); or (3) d ≠ 2 * a, C a_0 * P - C a_d * recipPoly P = C c * (C a_0 * X ^ a - C a_d * X ^ (d - a)), C a_0 * P - C a_d * recipPoly P ≠ 0, and every nonzero complex root z of C a_0 * P - C a_d * recipPoly P satisfies ‖z‖ = 1.

- **C15 (`LehmerMahler.trinomial_mahlerMeasure_barrier` — main, conditional on cited external literature hypothesis `SmythHypothesis`; Theorem 1A, `k = 3` all-degree arbitrary-height barrier):**
  Assuming the cited external literature hypothesis SmythHypothesis (Smyth 1971, Theorem 1), for all natural numbers 0 < a < d and nonzero integers a_d, c, a_0, setting P = C a_d * X ^ d + C c * X ^ a + C a_0, either mahlerMeasure P = 1 or theta0 ≤ mahlerMeasure P.

- **C16 (`LehmerMahler.newmanTrinomial_deg5_mahlerMeasure` — supporting; Theorem 1A Newman attainment witness):**
  We have X ^ 5 + X ^ 4 + (1 : Polynomial ℤ) = cyclotomic 3 ℤ * (X ^ 3 - X + 1) and mahlerMeasure (X ^ 5 + X ^ 4 + 1) = theta0.

- **C17 (`LehmerMahler.quadrinomial_diff_factorization` — main; Theorem 1B(1) 1-line factorization):**
  For all natural numbers 0 < a < b < d, any integer c₁, and integers σ, η with σ * σ = 1 and η * η = 1, setting P = X ^ d + C (η * c₁) * X ^ b + C c₁ * X ^ a + C σ gives C σ * P - recipPoly P = C c₁ * (C σ * X ^ a - C η * X ^ (d - b)) * (C η * X ^ (b - a) + 1).

- **C18 (`LehmerMahler.quadrinomial_diff_eq_zero_iff` — supporting; Theorem 1B(1) exact non-reciprocity criterion):**
  For all natural numbers 0 < a < b < d and integers c₁, σ, η with c₁ ≠ 0, σ * σ = 1, and η * η = 1, setting P = X ^ d + C (η * c₁) * X ^ b + C c₁ * X ^ a + C σ, we have C σ * P = recipPoly P if and only if a + b = d and σ = η.

- **C19 (`LehmerMahler.quadrinomial_height1_selfRecip_factor` — supporting; Theorem 1B(2) signed self-reciprocal height-1 cyclotomic factorization):**
  For all natural numbers 0 < a < b < d with a + b = d and integers c₁, σ with c₁ * c₁ = 1 and σ * σ = 1, setting P = X ^ d + C (σ * c₁) * X ^ b + C c₁ * X ^ a + C σ gives P = (X ^ (d - a) + C c₁) * (X ^ a + C (σ * c₁)) and mahlerMeasure P = 1.

- **C20 (`LehmerMahler.quadrinomial_equal_inner_barrier` — main, conditional on cited external literature hypothesis `SmythHypothesis`; Theorem 1B equal-inner-magnitude barrier):**
  Assuming the cited external literature hypothesis SmythHypothesis (Smyth 1971, Theorem 1), for all natural numbers 0 < a < b < d and integers c₁, σ, η with c₁ ≠ 0, σ * σ = 1, η * η = 1, and ¬(a + b = d ∧ σ = η), setting P = X ^ d + C (η * c₁) * X ^ b + C c₁ * X ^ a + C σ gives 1 < mahlerMeasure P and theta0 ≤ mahlerMeasure P.

- **C21 (`LehmerMahler.quadrinomial_height1_barrier` — main, conditional on cited external literature hypothesis `SmythHypothesis`; Theorem 1B(2) all-degree height-1 quadrinomial barrier):**
  Assuming the cited external literature hypothesis SmythHypothesis (Smyth 1971, Theorem 1), for all natural numbers 0 < a < b < d and integers c₂, c₁, σ with c₂ * c₂ = 1, c₁ * c₁ = 1, and σ * σ = 1, setting P = X ^ d + C c₂ * X ^ b + C c₁ * X ^ a + C σ, either mahlerMeasure P = 1 or theta0 ≤ mahlerMeasure P.

- **C22 (`LehmerMahler.quadrinomial_theta0_witnesses` — supporting; Theorem 1B attainment witnesses):**
  Both X ^ 4 - X ^ 2 - X + (1 : Polynomial ℤ) = cyclotomic 1 ℤ * (X ^ 3 + X ^ 2 - 1) with mahlerMeasure (X ^ 4 - X ^ 2 - X + 1) = theta0 and X ^ 6 + X ^ 5 + X ^ 3 + (1 : Polynomial ℤ) = cyclotomic 2 ℤ * cyclotomic 4 ℤ * (X ^ 3 - X + 1) with mahlerMeasure (X ^ 6 + X ^ 5 + X ^ 3 + 1) = theta0 hold.

- **C23 (`LehmerMahler.self_inversive_below_theta0` — main, conditional on cited external literature hypothesis `SmythHypothesis`; Lemma 1.2(1) self-inversiveness below `θ₀`):**
  Assuming the cited external literature hypothesis SmythHypothesis (Smyth 1971, Theorem 1), for every monic integer polynomial P : Polynomial ℤ and σ ∈ {1, -1} with P.coeff 0 = σ and mahlerMeasure P < theta0, we have recipPoly P = C σ * P.

- **C24 (`LehmerMahler.height1_pentanomial_selfRecip_canonical` — supporting; Lemma 1.2(1) canonical reciprocal height-1 pentanomial form):**
  For all natural numbers 0 < a < b < c < d and integers c₁, c₂, c₃, σ with c₁ * c₁ = 1, c₂ * c₂ = 1, c₃ * c₃ = 1, and σ * σ = 1, if recipPoly (X ^ d + C c₃ * X ^ c + C c₂ * X ^ b + C c₁ * X ^ a + C σ) = C σ * (X ^ d + C c₃ * X ^ c + C c₂ * X ^ b + C c₁ * X ^ a + C σ), then d = 2 * b, σ = 1, c = 2 * b - a, c₃ = c₁, and X ^ d + C c₃ * X ^ c + C c₂ * X ^ b + C c₁ * X ^ a + C σ = (X ^ (2 * b - a) + C c₁) * (X ^ a + C c₁) + C c₂ * X ^ b.

- **C25 (`LehmerMahler.prefilter_eval_four_lower_bound` — main; Lemma 1.2(2) unconditional `x = 4` lower bound):**
  For every monic self-reciprocal integer polynomial R : Polynomial ℤ and natural number r ≥ 2 with R.natDegree = 2 * r and mahlerMeasure R < (1324718 : ℝ) / 1000000, we have (47089 : ℝ) / 625 < |((R.eval 4 : ℤ) : ℝ)| and 75 < (R.eval 4).natAbs.

- **C26 (`LehmerMahler.prefilter_gcd_sound` — main, conditional on cited external literature hypothesis `SmythHypothesis`; Lemma 1.2(2) full `x = 4` GCD pre-filter soundness):**
  Assuming the cited external literature hypothesis SmythHypothesis (Smyth 1971, Theorem 1), for every monic integer polynomial P : Polynomial ℤ and σ ∈ {1, -1} with P.coeff 0 = σ and mahlerMeasure P < theta0, setting Q = C σ * P - recipPoly P, either Q.eval 4 = 0 or 75 < Nat.gcd (P.eval 4).natAbs (Q.eval 4).natAbs.

- **C27 (`LehmerMahler.prefilter_gcd_sound_independent` — supporting, conditional on cited external literature hypothesis `SmythHypothesis`; Lemma 1.2(2) `x = 4` GCD pre-filter soundness for `1 < M(P) < θ₀`):**
  Assuming the cited external literature hypothesis SmythHypothesis (Smyth 1971, Theorem 1), for every monic integer polynomial P : Polynomial ℤ and σ ∈ {1, -1} with P.coeff 0 = σ, 1 < mahlerMeasure P, and mahlerMeasure P < theta0, setting Q = C σ * P - recipPoly P, either Q.eval 4 = 0 or 75 < Nat.gcd (P.eval 4).natAbs (Q.eval 4).natAbs.

- **C28 (`LehmerMahler.prop1C_pentanomial_omega0_witnesses` — main; Proposition 1C complete `k = 5` witnesses attaining `Ω₀`):**
  All four pentanomials satisfy their exact cyclotomic factorizations, Mahler measure omega0, 5-term supports, and coefficient bounds: (1) pentaDeg12A = cyclotomic 6 ℤ * lehmerPoly with mahlerMeasure = omega0, support = {0, 5, 6, 7, 12} of cardinality 5, and all coefficients in {-1, 0, 1}; (2) pentaDeg12B = cyclotomic 3 ℤ * lehmerPoly.comp (-X) with mahlerMeasure = omega0, support = {0, 5, 6, 7, 12} of cardinality 5, and all coefficients in {-1, 0, 1}; (3) pentaDeg14Neg = cyclotomic 10 ℤ * lehmerPoly with mahlerMeasure = omega0, support = {0, 3, 7, 11, 14} of cardinality 5, and all coefficients in {-1, 0, 1}; and (4) pentaNewmanDeg14 = cyclotomic 5 ℤ * lehmerPoly.comp (-X) with mahlerMeasure = omega0, support = {0, 3, 7, 11, 14} of cardinality 5, and all coefficients in {0, 1}.

### 1.3 Prong 2: Coupled Mod-8 Salem Dichotomy (Theorem 2A) and Two-Block Reciprocal Bounds (Theorem 2B) (`C29`–`C38`)

- **C29 (`LehmerMahler.trace_eval_two_sub_neg_two_mod_four` — supporting; Theorem 2A(1a) universal mod-4 trace congruence):**
  For every integer polynomial Q : Polynomial ℤ, (4 : ℤ) divides Q.eval 2 - Q.eval (-2).

- **C30 (`LehmerMahler.trace_eval_two_add_neg_two_sub_two_zero_mod_eight` — supporting; Theorem 2A(1b) universal coupled mod-8 trace congruence):**
  For every integer polynomial Q : Polynomial ℤ, (8 : ℤ) divides Q.eval 2 + Q.eval (-2) - 2 * Q.eval 0.

- **C31 (`LehmerMahler.salem_even_gross_mcmullen` — main; Theorem 2A(2a) Gross–McMullen mod-4 bound):**
  For every integer polynomial Q : Polynomial ℤ and natural number s satisfying IsNormalizedSalemTrace Q (2 * s), we have 4 ≤ |Q.eval 2| + |Q.eval (-2)| and 3 ≤ |Q.eval 2 * Q.eval (-2)|.

- **C32 (`LehmerMahler.salem_even_mod8_second_branch` — main; Theorem 2A(2b) coupled mod-8 second branch):**
  For every integer polynomial Q : Polynomial ℤ and natural number s satisfying IsNormalizedSalemTrace Q (2 * s), |Q.eval 2| = 2, |Q.eval (-2)| = 2, and Q.eval 0 ≠ 0, we have Q.eval 2 = -2, Q.eval (-2) = 2, (4 : ℤ) ∣ Q.eval 0, 4 ≤ |Q.eval 0|, and 64 ≤ |Q.eval 2 * Q.eval (-2) * Q.eval 0 ^ 2|.

- **C33 (`LehmerMahler.salemPoly_mod8_dichotomy` — main; Theorem 2A(2) polynomial-level mod-8 Salem dichotomy):**
  For every integer polynomial P : Polynomial ℤ and natural number s satisfying IsNormalizedSalemPoly P (2 * s), we have P.eval 1 ≤ -1, 1 ≤ P.eval (-1), 4 ≤ |P.eval 1| + |P.eval (-1)|, 3 ≤ |P.eval 1 * P.eval (-1)|, and whenever |P.eval 1| = 2, |P.eval (-1)| = 2, and aeval Complex.I P ≠ 0, we have (4 : ℝ) ≤ ‖aeval Complex.I P‖ and (64 : ℝ) ≤ |((P.eval 1 : ℤ) : ℝ)| * |((P.eval (-1) : ℤ) : ℝ)| * ‖aeval Complex.I P‖ ^ 2.

- **C34 (`LehmerMahler.salemDeg8Branch1_sharp` — supporting; Theorem 2A degree-8 Branch-1 sharpness witness):**
  salemDeg8Branch1Poly satisfies IsNormalizedSalemPoly salemDeg8Branch1Poly 4, tracePoly salemDeg8Branch1Poly = salemDeg8Branch1Trace, salemDeg8Branch1Trace.eval 2 = -1, salemDeg8Branch1Trace.eval (-2) = 3, salemDeg8Branch1Trace.eval 0 = 1, and |salemDeg8Branch1Trace.eval 2 * salemDeg8Branch1Trace.eval (-2)| = 3.

- **C35 (`LehmerMahler.salemDeg8Branch2_sharp` — supporting; Theorem 2A degree-8 Branch-2 sharpness witness):**
  salemDeg8Branch2Poly satisfies IsNormalizedSalemPoly salemDeg8Branch2Poly 4, tracePoly salemDeg8Branch2Poly = salemDeg8Branch2Trace, salemDeg8Branch2Trace.eval 2 = -2, salemDeg8Branch2Trace.eval (-2) = 2, salemDeg8Branch2Trace.eval 0 = 4, and |salemDeg8Branch2Trace.eval 2 * salemDeg8Branch2Trace.eval (-2) * salemDeg8Branch2Trace.eval 0 ^ 2| = 64.

- **C36 (`LehmerMahler.twoBlockPoly_mahlerMeasure_lower_bound` — main; Theorem 2B unconditional all-degree two-block lower bound):**
  For all natural numbers 1 ≤ a < m and integers ε, c with ε ∈ {1, -1} and 4 ≤ |c|, we have (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 - 16)) / 2 ≤ mahlerMeasure (twoBlockPoly m a ε c).

- **C37 (`LehmerMahler.twoBlockPoly_mahlerMeasure_ge_two` — supporting; Theorem 2B uniform lower bound `≥ 2`):**
  For all natural numbers 1 ≤ a < m and integers ε, c with ε ∈ {1, -1} and 4 ≤ |c|, we have (2 : ℝ) ≤ mahlerMeasure (twoBlockPoly m a ε c).

- **C38 (`LehmerMahler.twoBlockPoly_c2_deg4_cyclotomic` — supporting; Theorem 2B boundary cyclotomic witnesses at `c = 2, 2m = 4`):**
  We have twoBlockPoly 2 1 (-1) 2 = cyclotomic 4 ℤ * cyclotomic 6 ℤ with mahlerMeasure (twoBlockPoly 2 1 (-1) 2) = 1, and twoBlockPoly 2 1 1 2 = cyclotomic 3 ℤ * cyclotomic 4 ℤ with mahlerMeasure (twoBlockPoly 2 1 1 2) = 1.

### 1.4 Prong 3: Equilibrium Duality (Theorem 3A), Universal `d = 12` Continuous-LP Collapse & Single-Copy `N = 1` Bounds (Theorem 3B), and `d = 8` SOS Crossing (Theorem 3C) (`C39`–`C60`)

- **C39 (`LehmerMahler.arcsine_jensen_eq_log_mahlerMeasure` — supporting; Theorem 3A(1) Arcsine-Jensen equilibrium identity):**
  For every nonzero integer polynomial Ψ : Polynomial ℤ, (1 / π) * ∫ θ in (0 : ℝ)..π, Real.log |aeval (2 * Real.cos θ) Ψ| = Real.log (mahlerMeasure (recipFromTrace Ψ.natDegree Ψ)).

- **C40 (`LehmerMahler.arcsine_jensen_nonneg` — supporting; Theorem 3A(1) Arcsine-Jensen nonnegativity):**
  For every nonzero integer polynomial Ψ : Polynomial ℤ, 0 ≤ (1 / π) * ∫ θ in (0 : ℝ)..π, Real.log |aeval (2 * Real.cos θ) Ψ|.

- **C41 (`LehmerMahler.theta_excision_duality` — main; Theorem 3A(2) constructive `θ`-excision equilibrium duality):**
  For every natural number J ≥ 1 and finite family Ψs : Fin J → Polynomial ℤ of nonconstant integer polynomials (∀ j : Fin J, 1 ≤ (Ψs j).natDegree), there exist reals δ > 0 and κ > 0 and a compact measurable set E ⊆ Set.Icc δ (π - δ) with 0 < (volume E).toReal such that aeval (2 * Real.cos θ) (Ψs j) ≠ 0 for all θ ∈ E and j : Fin J, and κ ≤ (1 / (volume E).toReal) * ∫ θ in E, Real.log |aeval (2 * Real.cos θ) (Ψs j)| for all j : Fin J.

- **C42 (`LehmerMahler.finite_resultant_cone_pos_sup` — supporting; Theorem 3A(2) positive supremum on finite resultant cones):**
  For every natural number J ≥ 1 and finite family Ψs : Fin J → Polynomial ℤ with 1 ≤ (Ψs j).natDegree for all j : Fin J, there exists κ > 0 such that for every weight vector c : Fin J → ℝ with 0 ≤ c j for all j and 0 < ∑ j : Fin J, c j, there exists u ∈ Set.Ioo (-2 : ℝ) 2 such that aeval u (Ψs j) ≠ 0 for all j and κ * (∑ j : Fin J, c j) ≤ ∑ j : Fin J, c j * Real.log |aeval u (Ψs j)|.

- **C43 (`LehmerMahler.finite_resultant_cone_impossibility` — main; Theorem 3A(2) finite resultant-cone impossibility):**
  For every natural number J ≥ 1, finite family Ψs : Fin J → Polynomial ℤ with 1 ≤ (Ψs j).natDegree for all j : Fin J, and real η > 0, there exist γ : ℝ and M₀ : ℕ such that 2 < γ < (1 + η) + (1 + η)⁻¹, aeval γ (Ψs j) ≠ 0 for all j : Fin J, and for every m ≥ M₀ and every weight vector c : Fin J → ℝ with 0 ≤ c j for all j and 0 < ∑ j : Fin J, c j, there exists u ∈ Set.Ioo (-2 : ℝ) 2 satisfying 0 ≤ (∑ j : Fin J, c j * Real.log |aeval γ (Ψs j)|) + ((m - 1 : ℕ) : ℝ) * (∑ j : Fin J, c j * Real.log |aeval u (Ψs j)|).
  *(Technical scope note: in the proof of C43, `u` is supplied directly by C42 so `aeval u (Ψs j) ≠ 0` for all `j` and `M₀ > 1` avoids `Nat` subtraction truncation; thus the classical real argument uses only the ordinary logarithm on `(0, ∞)` without relying on Lean's `Real.log 0 = 0` totalization, though C43's formal statement omits those two extra conjuncts.)*

- **C44 (`LehmerMahler.lehmerTracePoly_irreducible_rat` — supporting; Theorem 3B foundation `ℚ`-irreducibility):**
  The rational polynomial lehmerTracePoly.map (Int.castRingHom ℚ) is irreducible over ℚ.

- **C45 (`LehmerMahler.cyclotomicTracePoly_lehmer_resultant_ge_one` — supporting; Theorem 3B foundation cyclotomic-Lehmer resultant bound):**
  For all reals γ₁ > 2 and γs : Fin 4 → ℝ satisfying lehmerTracePoly.map (Int.castRingHom ℝ) = (X - C γ₁) * ∏ i : Fin 4, (X - C (γs i)) and every natural number n ≥ 1, we have aeval (γs i) (cyclotomicTracePoly n) ≠ 0 for all i : Fin 4 and (1 : ℝ) ≤ |aeval γ₁ (cyclotomicTracePoly n)| * ∏ i : Fin 4, |aeval (γs i) (cyclotomicTracePoly n)|.

- **C46 (`LehmerMahler.universal_d12_continuous_lp_collapse_all_B` — main; Theorem 3B(2) universal `d = 12` rational Farkas certificate across all finite bases):**
  For every nonempty finite set S : Finset ℕ with 1 ≤ n for all n ∈ S, there exist γ : ℚ, N K : ℕ, u : Fin K → ℚ, and p : Fin K → ℕ satisfying (2 : ℝ) < (γ : ℝ) < omega0 + omega0⁻¹, 1 ≤ N, -2 < u k < 2 for all k : Fin K, 1 ≤ p k for all k : Fin K, ∑ k : Fin K, p k = 5 * N, and (1 : ℝ) ≤ |aeval (γ : ℝ) (cyclotomicTracePoly n)| ^ N * ∏ k : Fin K, |aeval (u k : ℝ) (cyclotomicTracePoly n)| ^ (p k) for all n ∈ S.

- **C47 (`LehmerMahler.universal_d12_lp_bound_all_B` — main; Theorem 3B(2) universal `d = 12` continuous-LP collapse across all finite bases):**
  For every nonempty finite set S : Finset ℕ with 1 ≤ n for all n ∈ S, there exists γ : ℚ satisfying (2 : ℝ) < (γ : ℝ) < omega0 + omega0⁻¹ such that for every w : ℕ → ℝ and M : ℝ with 0 ≤ w n for all n ∈ S, 0 ≤ M, and ∏ n ∈ S, |aeval u (cyclotomicTracePoly n)| ^ w n ≤ M for all u ∈ Set.Icc (-2 : ℝ) 2, we have (1 : ℝ) ≤ (∏ n ∈ S, |aeval (γ : ℝ) (cyclotomicTracePoly n)| ^ w n) * M ^ 5.

- **C48 (`LehmerMahler.mem_cyclotomicOrdersB8_iff` — supporting; Theorem 3B(3) complete `B = 8` cyclotomic order list):**
  For every natural number n, 1 ≤ n ∧ Nat.totient n ≤ 8 holds if and only if n ∈ cyclotomicOrdersB8.

- **C49 (`LehmerMahler.universalD12Cert_weights_and_domain` — supporting; Theorem 3B(3) explicit 16-node `N = 12` certificate structure):**
  universalD12CertNodes has length 16, its integer weights sum to 60, and every entry t ∈ universalD12CertNodes satisfies 0 < t.2.1, 1 ≤ t.2.2, -2 * (t.2.1 : ℤ) < t.1, and t.1 < 2 * (t.2.1 : ℤ).

- **C50 (`LehmerMahler.universalD12Cert_sound_B8` — supporting; Theorem 3B(3) explicit `N = 12, B = 8` certificate soundness):**
  For every natural number n with 1 ≤ n and Nat.totient n ≤ 8, we have (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| ^ 12 * (universalD12CertNodes.map fun t => |aeval ((t.1 : ℝ) / (t.2.1 : ℝ)) (cyclotomicTracePoly n)| ^ t.2.2).prod.

- **C51 (`LehmerMahler.universalD12Cert_lp_collapse_B8` — main; Theorem 3B(3) explicit `B = 8` continuous-LP collapse at `γ_sub`):**
  For every w : ℕ → ℝ and M : ℝ with 0 ≤ w n for all n ∈ cyclotomicOrdersB8.toFinset, 0 ≤ M, and ∏ n ∈ cyclotomicOrdersB8.toFinset, |aeval u (cyclotomicTracePoly n)| ^ w n ≤ M for all u ∈ Set.Icc (-2 : ℝ) 2, we have (1 : ℝ) ≤ (∏ n ∈ cyclotomicOrdersB8.toFinset, |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| ^ w n) * M ^ 5.

- **C52 (`LehmerMahler.singleCopyB1Deg8_cert` — supporting; Theorem 3B `B = 1, d = 8` single-copy witness):**
  Both (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly 1)| * |aeval ((-41 : ℝ) / 30) (cyclotomicTracePoly 1)| ^ 3 and (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly 2)| * |aeval ((-41 : ℝ) / 30) (cyclotomicTracePoly 2)| ^ 3 hold.

- **C53 (`LehmerMahler.singleCopyB1Deg8_lp_collapse` — supporting; Theorem 3B `B = 1, d = 8` blind-LP barrier):**
  For all reals w₁, w₂, M with 0 ≤ w₁, 0 ≤ w₂, 0 ≤ M, and |u - 2| ^ w₁ * |u + 2| ^ w₂ ≤ M for all u ∈ Set.Icc (-2 : ℝ) 2, we have (1 : ℝ) ≤ |(gammaSub : ℝ) - 2| ^ w₁ * |(gammaSub : ℝ) + 2| ^ w₂ * M ^ 3.

- **C54 (`LehmerMahler.sos_deg8_poly_identity` — supporting; Theorem 3C degree-8 SOS identity):**
  In Polynomial ℤ, (27 : Polynomial ℤ) - (2 - X) ^ 3 * (2 + X) = (X + 1) ^ 2 * ((X - 3) ^ 2 + 2).

- **C55 (`LehmerMahler.deg8_salem_mahlerMeasure_gt_six_fifths` — main; Theorem 3C degree-8 normalized Salem crossing):**
  For every integer polynomial P : Polynomial ℤ satisfying IsNormalizedSalemPoly P 4, we have (6 : ℝ) / 5 < mahlerMeasure P and omega0 < mahlerMeasure P.

- **C56 (`LehmerMahler.deg8_barrier_crossing` — main; Theorem 3C complete degree-8 barrier crossing):**
  For every integer polynomial P : Polynomial ℤ such that 2 ≤ |P.leadingCoeff|, IsNormalizedSalemPoly P 4, IsNormalizedSalemPoly (-P) 4, IsNormalizedSalemPoly (P.comp (-X)) 4, or IsNormalizedSalemPoly ((-P).comp (-X)) 4, we have (6 : ℝ) / 5 < mahlerMeasure P and omega0 < mahlerMeasure P.

- **C57 (`LehmerMahler.singleCopyB2Deg16_lp_collapse` — supporting; Theorem 3B `B = 2, d = 16` single-copy `N = 1` certificate & LP bound):**
  For every w : ℕ → ℝ and M : ℝ with 0 ≤ w n for all n ∈ cyclotomicOrdersB2.toFinset, 0 ≤ M, and ∏ n ∈ cyclotomicOrdersB2.toFinset, |aeval u (cyclotomicTracePoly n)| ^ w n ≤ M for all u ∈ Set.Icc (-2 : ℝ) 2: (1) for every n : ℕ, 1 ≤ n ∧ Nat.totient n ≤ 2 ↔ n ∈ cyclotomicOrdersB2; (2) singleCopyB2Deg16CertNodes has length 7, positive integer weights summing to 7, positive denominators, and every rational node strictly in (-2, 2); (3) for every n : ℕ with 1 ≤ n and Nat.totient n ≤ 2, (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| * (singleCopyB2Deg16CertNodes.map fun t => |aeval ((t.1 : ℝ) / (t.2.1 : ℝ)) (cyclotomicTracePoly n)| ^ t.2.2).prod; and (4) (1 : ℝ) ≤ (∏ n ∈ cyclotomicOrdersB2.toFinset, |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| ^ w n) * M ^ 7.

- **C58 (`LehmerMahler.singleCopyB4Deg20_lp_collapse` — supporting; Theorem 3B `B = 4, d = 20` single-copy `N = 1` certificate & LP bound):**
  For every w : ℕ → ℝ and M : ℝ with 0 ≤ w n for all n ∈ cyclotomicOrdersB4.toFinset, 0 ≤ M, and ∏ n ∈ cyclotomicOrdersB4.toFinset, |aeval u (cyclotomicTracePoly n)| ^ w n ≤ M for all u ∈ Set.Icc (-2 : ℝ) 2: (1) for every n : ℕ, 1 ≤ n ∧ Nat.totient n ≤ 4 ↔ n ∈ cyclotomicOrdersB4; (2) singleCopyB4Deg20CertNodes has length 9, positive integer weights summing to 9, positive denominators, and every rational node strictly in (-2, 2); (3) for every n : ℕ with 1 ≤ n and Nat.totient n ≤ 4, (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| * (singleCopyB4Deg20CertNodes.map fun t => |aeval ((t.1 : ℝ) / (t.2.1 : ℝ)) (cyclotomicTracePoly n)| ^ t.2.2).prod; and (4) (1 : ℝ) ≤ (∏ n ∈ cyclotomicOrdersB4.toFinset, |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| ^ w n) * M ^ 9.

- **C59 (`LehmerMahler.singleCopyB6Deg26_lp_collapse` — supporting; Theorem 3B `B = 6, d = 26` single-copy `N = 1` certificate & LP bound):**
  For every w : ℕ → ℝ and M : ℝ with 0 ≤ w n for all n ∈ cyclotomicOrdersB6.toFinset, 0 ≤ M, and ∏ n ∈ cyclotomicOrdersB6.toFinset, |aeval u (cyclotomicTracePoly n)| ^ w n ≤ M for all u ∈ Set.Icc (-2 : ℝ) 2: (1) for every n : ℕ, 1 ≤ n ∧ Nat.totient n ≤ 6 ↔ n ∈ cyclotomicOrdersB6; (2) singleCopyB6Deg26CertNodes has length 12, positive integer weights summing to 12, positive denominators, and every rational node strictly in (-2, 2); (3) for every n : ℕ with 1 ≤ n and Nat.totient n ≤ 6, (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| * (singleCopyB6Deg26CertNodes.map fun t => |aeval ((t.1 : ℝ) / (t.2.1 : ℝ)) (cyclotomicTracePoly n)| ^ t.2.2).prod; and (4) (1 : ℝ) ≤ (∏ n ∈ cyclotomicOrdersB6.toFinset, |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| ^ w n) * M ^ 12.

- **C60 (`LehmerMahler.singleCopyB8Deg50_lp_collapse` — supporting; Theorem 3B `B = 8, d = 50` single-copy `N = 1` certificate & LP bound):**
  For every w : ℕ → ℝ and M : ℝ with 0 ≤ w n for all n ∈ cyclotomicOrdersB8.toFinset, 0 ≤ M, and ∏ n ∈ cyclotomicOrdersB8.toFinset, |aeval u (cyclotomicTracePoly n)| ^ w n ≤ M for all u ∈ Set.Icc (-2 : ℝ) 2: (1) for every n : ℕ, 1 ≤ n ∧ Nat.totient n ≤ 8 ↔ n ∈ cyclotomicOrdersB8; (2) singleCopyB8Deg50CertNodes has length 22, positive integer weights summing to 24, positive denominators, and every rational node strictly in (-2, 2); (3) for every n : ℕ with 1 ≤ n and Nat.totient n ≤ 8, (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| * (singleCopyB8Deg50CertNodes.map fun t => |aeval ((t.1 : ℝ) / (t.2.1 : ℝ)) (cyclotomicTracePoly n)| ^ t.2.2).prod; and (4) (1 : ℝ) ≤ (∏ n ∈ cyclotomicOrdersB8.toFinset, |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| ^ w n) * M ^ 24.

---

## Section 2: External Literature Hypothesis and Items Outside Lean 4 (`BARRIERS.md`)

1. **Cited External Literature Hypothesis (`external_literature_not_in_mathlib`) — `LehmerMahler.SmythHypothesis`:**
   - **Citation:** C. J. Smyth, *"On the product of the conjugates outside the unit circle of an algebraic integer"*, *Bull. London Math. Soc.* **3** (1971), no. 2, 169–175, Theorem 1 (`doi:10.1112/blms/3.2.169`).
   - **Used by (`6` of `60` compared theorems):** `C15` (`trinomial_mahlerMeasure_barrier`), `C20` (`quadrinomial_equal_inner_barrier`), `C21` (`quadrinomial_height1_barrier`), `C23` (`self_inversive_below_theta0`), `C26` (`prefilter_gcd_sound`), and `C27` (`prefilter_gcd_sound_independent`). Never axiomatized; passed explicitly as a single-clause `Prop` premise.
   - **Barrier:** Smyth's proof uses complex-analytic power-series and Blaschke-product Parseval/Carathéodory inequalities on the open unit disk absent from Mathlib `v4.35.0`.

2. **Large Finite Bounded Polynomial Sweeps (`external_compute_scale`, executed and verified externally in exact zero-float integer/`Fraction` Python across two independent zero-shared-code verifiers, `50/50` pytest):**
   - Exhaustive audit of `83,328` monic, unit-constant coprime-exponent quadrinomials `X^d + c_2 X^b + c_1 X^a + σ` (`0 < a < b < d ≤ 30`, `gcd(a, b, d) = 1`, `σ ∈ {-1, 1}`, `c_1, c_2 ∈ {-2, -1, 1, 2}`, `max(|c_1|, |c_2|) = 2`; `3,472 × 24 = 83,328`) and `5,696` monic, unit-constant coprime-exponent height-1 quadrinomials (`0 < a < b < d ≤ 18`, `gcd(a, b, d) = 1`, `c_1, c_2, σ ∈ {-1, 1}`; `712 × 8 = 5,696`).
   - Exhaustive audit of `1,956` monic, constant-`1` coprime self-reciprocal height-1 pentanomials `X^{2m} + e_2 X^{2m-a} + e_1 X^m + e_2 X^a + 1` (`2 ≤ m ≤ 40`, `4 ≤ 2m ≤ 80`, `1 ≤ a < m`, `gcd(m, a) = 1`, `e_1, e_2 ∈ {-1, 1}`; `489 × 4 = 1,956`).
   - Exhaustive audit of `140,209` monic constant-`1` coprime-exponent Newman `{0, 1}` pentanomials `X^d + X^c + X^b + X^a + 1` (`0 < a < b < c < d ≤ 45`, `gcd(a, b, c, d) = 1`).
   - Exhaustive census of `165` (`8 + 37 + 120`) monic self-reciprocal height-1 (`c_k ∈ {-1, 0, 1}`) polynomials of degree `d ∈ {8, 12, 16}` with `P(1) < 0`, `P(-1) > 0`, no cyclotomic factors, one root outside the unit circle, and `d - 2` roots on the unit circle.
   - Exhaustive audit of `1,592` coprime two-block reciprocal polynomials `(X^{2m-a} + ε)(X^a + ε) + c X^m` (`c ∈ {-3, -2, 2, 3}`, `2 ≤ m ≤ 25`, `4 ≤ 2m ≤ 50`, `1 ≤ a < m`, `gcd(m, a) = 1`, `ε ∈ {-1, 1}`; `4 × 199 × 2 = 1,592`).

3. **Open Problem Scope:**
   - The sharp Lehmer question asks whether every integer polynomial $P \in \mathbb{Z}[x]$ with $M(P) > 1$ satisfies $M(P) \ge \Omega_0 = M(L_{10})$. This question remains open; Theorems 3A and 3B establish negative collapse barriers on continuous nonnegative-weight cyclotomic resultant LPs rather than resolving Lehmer's conjecture.
