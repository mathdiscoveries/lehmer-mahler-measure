# Lean 4 Formalization Barriers and Scope Audit (`lehmer-mahler-measure`)

This file records the exact boundary between what is proved in pure-kernel Lean 4 (`LehmerMahler`, exposed via all 60 compared theorems in `Challenge.lean` / `Solution.lean` / `comparator.json`, zero `sorry` in the solution library outside the 60 intentional `Challenge.lean` theorem stubs, zero `native_decide`, standard 3 axioms only) and what remains outside Lean 4 as a cited published external theorem or exact zero-float Python compute sweeps.

**Authorship & Review Notice:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

---

## 1. Pure-Kernel Formalization Scope and Progression

| Item | Earlier Status | Current Pure-Kernel Lean 4 Status |
|---|---|---|
| `KroneckerHypothesis` dependency on `recipPoly_eq_constCoeff_mul_of_mahler_eq_one`, Theorem 1B (`quadrinomial_equal_inner_barrier`, `quadrinomial_height1_barrier`), & Lemma 1.2 (`self_inversive_below_theta0`, `prefilter_gcd_sound`) | Assumed explicit `KroneckerHypothesis` alongside `SmythHypothesis` | **Completely eliminated in pure-kernel Lean 4:** `recipPoly_eq_constCoeff_mul_of_mahler_eq_one` is now proved unconditionally via complex conjugation (`‖r‖ = 1 → r⁻¹ = starRingEnd ℂ r`), removing `KroneckerHypothesis` from the entire codebase and Trusted Definition Surface. |
| Proposition 1C witness completeness (`pentaDeg12B`, `pentaDeg14Neg`) | Missing `.support.card = 5` & height-1 coefficient proofs | **Complete & Compared:** Added `pentaDeg12B_sparsity_and_height1`, `pentaDeg14Neg_sparsity_and_height1`, and unified bundle `prop1C_pentanomial_omega0_witnesses`. |
| Palomar Comparator Exposure (`Challenge.lean` / `Solution.lean` / `comparator.json`) | `0` compared theorems (no Palomar package) | **60 compared theorems** across all 10 structural results (Lemma 1.1, Theorem 1A, Theorem 1B, Lemma 1.2, Proposition 1C witnesses, Theorem 2A, Theorem 2B, Theorem 3A, Theorem 3B including single-copy `N = 1` bounds at `B = 1, 2, 4, 6, 8`, and Theorem 3C), backed by 37 pure-term tactic-free definitions and 14 excluded internal proof-helper definitions. |
| Single-Copy (`N = 1`) Rational LP Certificates (`B = 2, 4, 6, 8`; `d = 16, 20, 26, 50`) | Certified externally in Python only | **Complete & Compared in Pure-Kernel Lean 4:** All four single-copy (`N = 1`) tables (`5 + 9 + 13 + 18` cyclotomic trace inequalities, at most 597 bits in cleared arithmetic) are now certified by pure-kernel `decide`, linked directly to `cyclotomicTracePoly`, and exposed as `singleCopyB2Deg16_lp_collapse`, `singleCopyB4Deg20_lp_collapse`, `singleCopyB6Deg26_lp_collapse`, and `singleCopyB8Deg50_lp_collapse`. |
| Non-Vacuity & Definition Sanity Suite (`LehmerMahler/Sanity.lean`) | Missing | **Complete:** `115` public Sanity theorems (`43` canonical `∃ ..., True` non-vacuity witnesses for all `43` binder-bearing compared theorems with cited `SmythHypothesis` binders omitted, plus `72` affirmative/negative definition tests covering all `36` non-`Prop` surface definitions) plus `5` private helper lemmas (`120` source lemma/theorem declarations), alongside `17` zero-binder compared theorems. Across the full library: `10` `.lean` files, `9,731` lines, `244` `#print axioms` declarations in `Verify.lean`. |

---

## 2. External Literature Premise and Externally Verified Bounded Sweeps

### 2.1 Cited External Literature Not Yet in Mathlib (`external_literature_not_in_mathlib`)

1. **Smyth's Theorem (1971) — `LehmerMahler.SmythHypothesis`:**
   - **Citation:** C. J. Smyth, *"On the product of the conjugates outside the unit circle of an algebraic integer"*, *Bull. London Math. Soc.* **3** (1971), no. 2, 169–175, Theorem 1 (`doi:10.1112/blms/3.2.169`).
   - **Scope:** Passed explicitly as a single-clause `Prop` hypothesis `SmythHypothesis` (zero custom axioms) on exactly 6 of the 60 compared theorems (`trinomial_mahlerMeasure_barrier`, `quadrinomial_equal_inner_barrier`, `quadrinomial_height1_barrier`, `self_inversive_below_theta0`, `prefilter_gcd_sound`, `prefilter_gcd_sound_independent`). All 54 remaining compared theorems — including Lemma 1.1, Jensen's formula, unconditional unit-circle reciprocity, all algebraic cores of Theorems 1A–1B and Lemma 1.2 (`prefilter_eval_four_lower_bound`), the four named Proposition 1C witnesses, Theorem 2A, Theorem 2B, Theorem 3A, Theorem 3B (both all-`B` for nonempty finite positive order sets, explicit `N = 12, B = 8` kernel `decide`, single-copy `N = 1, B = 1` kernel-checked arithmetic via `simp`/`norm_num`, and single-copy `N = 1, B ∈ {2, 4, 6, 8}` kernel `decide` certifications), and Theorem 3C — are proved **100% unconditionally**.
   - **Why irreducible here:** Smyth's proof uses complex-analytic power-series and Blaschke-product Parseval/Carathéodory inequalities on the open unit disk not yet in Mathlib `v4.35.0`.

### 2.2 Finite Bounded Polynomial Sweeps Executed Externally (`external_compute_scale`)

None of the 60 Lean theorems consumes any sweep result as a premise; these five finite bounded polynomial sweeps are separate computational surveys executed and verified externally in exact zero-float, zero-complex, zero-`ast.Div` integer/`Fraction` Python in the companion archive (`https://mathdiscoveries.org/results/lehmer-mahler-measure`; `50/50` pytest passing across two independent zero-shared-code verifiers; archival receipt SHA-256 `649d4cc0eb300185ec6962f1de53ca8c62a195bcfb9a2e492b5ff8c6a60ff0c3`) rather than re-executed inside Lean 4 (reported as external verification rather than an established kernel impossibility):

1. **Monic Unit-Constant Quadrinomial Sweeps:** `83,328` monic, unit-constant coprime-exponent quadrinomials `X^d + c_2 X^b + c_1 X^a + σ` (`0 < a < b < d ≤ 30`, `gcd(a, b, d) = 1`, `σ ∈ {-1, 1}`, `c_1, c_2 ∈ {-2, -1, 1, 2}`, `max(|c_1|, |c_2|) = 2`; `3,472 × 24 = 83,328`) and `5,696` monic, unit-constant coprime-exponent height-1 quadrinomials (`0 < a < b < d ≤ 18`, `gcd(a, b, d) = 1`, `c_1, c_2, σ ∈ {-1, 1}`; `712 × 8 = 5,696`). The all-degree height-1 barrier is proved in Lean 4 assuming `SmythHypothesis` (`quadrinomial_height1_barrier`), while the bounded height-2 sweep is external Python evidence.
2. **Reciprocal Height-1 Pentanomial Sweep:** `1,956` monic, constant-`1` coprime self-reciprocal height-1 pentanomials `X^{2m} + e_2 X^{2m-a} + e_1 X^m + e_2 X^a + 1` (`2 ≤ m ≤ 40`, `4 ≤ 2m ≤ 80`, `1 ≤ a < m`, `gcd(m, a) = 1`, `e_1, e_2 ∈ {-1, 1}`; `489 × 4 = 1,956`); the four named $\Omega_0$-attaining witnesses are proved in pure-kernel Lean 4 (`prop1C_pentanomial_omega0_witnesses`).
3. **Newman `{0, 1}` Pentanomial Sweep:** `140,209` monic constant-`1` coprime-exponent Newman pentanomials `X^d + X^c + X^b + X^a + 1` (`0 < a < b < c < d ≤ 45`, `gcd(a, b, c, d) = 1`); the named $\Omega_0$ witness $N_{14,5}(x)$ is proved in pure-kernel Lean 4 (`prop1C_pentanomial_omega0_witnesses`), while its uniqueness on the bounded $d \le 45$ census belongs to the external Python sweep.
4. **Height-1 Irreducible Salem Census:** `165` (`8 + 37 + 120`) monic self-reciprocal height-1 (`c_k ∈ {-1, 0, 1}`) polynomials of degree $d \in \{8, 12, 16\}$ with $P(1) < 0$, $P(-1) > 0$, no cyclotomic factors, one root outside the unit circle, and $d - 2$ roots on the unit circle; exact sharpness witnesses attaining `3` and `64` at $d = 8$ are proved in pure-kernel Lean 4 (`salemDeg8Branch1_sharp`, `salemDeg8Branch2_sharp`).
5. **Two-Block `|c| ∈ {2, 3}` Sweep:** `1,592` coprime two-block reciprocal polynomials `(X^{2m-a} + ε)(X^a + ε) + c X^m` (`c ∈ {-3, -2, 2, 3}`, `2 ≤ m ≤ 25`, `4 ≤ 2m ≤ 50`, `1 ≤ a < m`, `gcd(m, a) = 1`, `ε ∈ {-1, 1}`; `4 × 199 × 2 = 1,592`); the exact $c = 2, 2m = 4$ cyclotomic factorizations are proved in pure-kernel Lean 4 (`twoBlockPoly_c2_deg4_cyclotomic`), and all two-block polynomials with $1 \le a < m$, $\varepsilon \in \{-1, 1\}$, and $|c| \ge 4$ are proved unconditionally in Lean 4 (`twoBlockPoly_mahlerMeasure_lower_bound`, `twoBlockPoly_mahlerMeasure_ge_two`).

### 2.3 Open Problem Note

The sharp Lehmer question asks whether every integer polynomial $P \in \mathbb{Z}[x]$ with $M(P) > 1$ satisfies $M(P) \ge \Omega_0 = M(L_{10})$. This question remains open; Theorem 3A and Theorem 3B establish negative collapse barriers on continuous nonnegative-weight cyclotomic resultant LPs rather than resolving Lehmer's conjecture.
