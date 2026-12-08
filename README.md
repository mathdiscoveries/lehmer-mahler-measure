# Lehmer Mahler Measure and Salem Polynomial Theory: Sparsity Barriers, Coupled Mod-8 Salem Congruences, Degree-8 Salem Crossing, and Universal `d = 12` Continuous-LP Collapse

Pure-kernel Lean 4 formalization with Mathlib packaged for the Palomar Registry (`Solution.lean` and the audited `LehmerMahler` library contain zero `sorry`, zero `native_decide`, and standard axioms only, while `Challenge.lean` holds the `60` intentional Palomar Comparator `sorry` placeholders; Palomar Comparator checks `Solution.lean` against `Challenge.lean` after submission).

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/lehmer-mahler-measure
- **Repository:** https://github.com/mathdiscoveries/lehmer-mahler-measure
- **License:** Apache-2.0

## Scope Summary

This package (`10` `.lean` files, `9,734` lines, `244` `#print axioms`-verified declarations across the five core library modules in `LehmerMahler/Verify.lean`, `37` pure-term public definitions in `Challenge.lean` / `LehmerMahler/Defs.lean`, and separately verified `115` public `LehmerMahler/Sanity.lean` theorems plus `5` private helper lemmas = `120` source lemma/theorem declarations: `43` non-vacuity witnesses omitting cited `SmythHypothesis` + `72` affirmative/negative definition tests covering all `36` non-`Prop` surface definitions, alongside `17` zero-binder compared theorems) exposes `60` compared theorems in `Challenge.lean` / `Solution.lean` (`comparator.json`), covering all `10` structural results of the companion record (`54` proved unconditionally, plus `6` conditional on Smyth's 1971 theorem passed explicitly as `SmythHypothesis`, with zero custom axioms and Kronecker's theorem completely eliminated):

- **Foundations & Lemma 1.1:** Complex-root Mahler measure, Jensen's formula, deflation invariance `M(P(x^g)) = M(P(x))` for nonzero `P` and `g ≥ 1`, unconditional unit-circle self-inversiveness for monic `P ∈ ℤ[x]` with `P(0) ≠ 0` and `M(P) = 1` (`P* = P(0) P` via complex conjugation, no Kronecker hypothesis), and exact rational brackets for `θ₀` and `Ω₀` (`Ω₀ < 6/5 < θ₀`).
- **Prong 1 (Theorems 1A–1B, Lemma 1.2, Proposition 1C):** All-degree arbitrary-height `k ≤ 3` sparsity barrier (given `SmythHypothesis`), 1-line factorization for unit-outer equal-inner quadrinomials `x^d + η c₁ x^b + c₁ x^a + σ` (`0 < a < b < d`, `σ, η ∈ {±1}`, `c₁ ∈ ℤ`) and monic height-1 quadrinomial barrier (given `SmythHypothesis`), self-inversiveness `P* = σ P` for monic `P` with `P(0) = σ ∈ {±1}` and `M(P) < θ₀` (given `SmythHypothesis`), canonical monic reciprocal height-1 pentanomial form, unconditional lower bound `|R(4)| > 47089/625 > 75` for monic self-reciprocal `R ∈ ℤ[x]` of even degree `2r ≥ 4` with `M(R) < 1324718/10^6`, Smyth-conditional `x = 4` GCD pre-filter disjunction, and complete verification of the four named `k = 5` height-1 / Newman pentanomial witnesses attaining `Ω₀`.
- **Prong 2 (Theorems 2A–2B):** Universal mod-4 and coupled mod-8 trace congruences, Gross–McMullen `|Q(2) Q(-2)| ≥ 3` and the coupled mod-8 second branch forcing `4 ∣ Q(0)` and `|Q(2) Q(-2) Q(0)^2| ≥ 64` for normalized even-degree Salem traces (`2s ≥ 2`) with `(|Q(2)|, |Q(-2)|) = (2, 2)` and `Q(0) ≠ 0` (respectively `P(i) ≠ 0` at polynomial degree `4s`), with degree-8 sharpness witnesses, and the unconditional all-degree AM-GM–Jensen two-block lower bound `M((x^(2m-a) + ε)(x^a + ε) + c x^m) ≥ (|c| + √(c^2 - 16)) / 2 ≥ 2` for `1 ≤ a < m`, `ε ∈ {-1, 1}`, and `|c| ≥ 4` plus `c = 2, 2m = 4` cyclotomic witnesses.
- **Prong 3 (Theorems 3A–3C):** Constructive Arcsine-Jensen equilibrium duality and `θ`-excision impossibility for nonempty finite families of nonconstant integer trace polynomials (barring continuous nonnegative-weight finite resultant cones), universal `d = 12` continuous cyclotomic LP collapse across every nonempty finite set `S` of positive orders with an explicit `N = 12, B = 8` kernel-decided 16-node rational certificate across all 18 orders `1 ≤ n, φ(n) ≤ 8` plus all five single-copy (`N = 1`) pure-kernel certificates at `B ∈ {1, 2, 4, 6, 8}` (`d ∈ {8, 16, 20, 26, 50}`), and the direct SOS crossing `M(P) > 6/5 > Ω₀` for degree-8 polynomials with a signed or reflected normalized Salem form (`IsNormalizedSalemPoly · 4`, which does not require irreducibility and therefore applies to a broader class than irreducible degree-8 Salem polynomials; for irreducible degree-8 Salem numbers, the established classical minimum `≈ 1.280638` in exhaustive tables such as Mossinghoff–Rhin–Wu 2008 is strictly stronger than `6/5`, and Theorem 3C's contribution is the direct pure-kernel SOS proof crossing the continuous-LP / `Ω₀` barrier rather than improving the numerical minimum) and for integer polynomials of any degree with `|lc(P)| ≥ 2`.

Large bounded computational sweeps (83,328 monic unit-constant height-2 and 5,696 height-1 coprime-exponent quadrinomials, 1,956 monic constant-1 reciprocal height-1 pentanomials, 140,209 monic constant-1 Newman `{0, 1}` pentanomials, 165 canonical height-1 Salems at `d ∈ {8, 12, 16}`, and 1,592 coprime two-block `|c| ∈ {2, 3}` polynomials) were executed and verified externally in exact zero-float Python; see `BARRIERS.md` and the companion archive at `https://mathdiscoveries.org/results/lehmer-mahler-measure`.

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **D. H. Lehmer**, *"Factorization of Certain Cyclotomic Functions"* (`doi:10.2307/1968172`) — Ann. of Math. (2) 34 (1933), no. 3, 461-479. Introduced Lehmer's polynomial L_10 and the Mahler-measure problem.
- **C. J. Smyth**, *"On the Product of the Conjugates Outside the Unit Circle of an Algebraic Integer"* (`doi:10.1112/blms/3.2.169`) — Bull. London Math. Soc. 3 (1971), no. 2, 169-175, Theorem 1. Cited explicitly via the Prop hypothesis SmythHypothesis (zero custom axioms) on 6 of the 60 compared theorems.
- **Wilhelm Ljunggren**, *"On the Irreducibility of Certain Trinomials and Quadrinomials"* (`doi:10.7146/math.scand.a-10593`) — Math. Scand. 8 (1960), 65-70. Prior work on factorization of sparse height-1 polynomials. Theorems C14 and C17-C21 give the trinomial and quadrinomial factorizations and Smyth-conditional Mahler-measure bounds stated in this package.
- **W. H. Mills**, *"The Factorization of Certain Quadrinomials"* (`doi:10.7146/math.scand.a-12105`) — Math. Scand. 57 (1985), 44-50. Classical prior work on height-1 quadrinomial factorizations.
- **Benedict H. Gross and Curtis T. McMullen**, *"Automorphisms of Even Unimodular Lattices and Unramified Salem Numbers"* (`doi:10.1016/S0021-8693(02)00552-5`) — J. Algebra 257 (2002), no. 2, 265-290, Proposition 3.3. Independently formalized in salem_even_gross_mcmullen (|Q(2)Q(-2)| >= 3 at d = 0 mod 4) and sharpened by the coupled mod-8 second branch salem_even_mod8_second_branch.
- **Michael J. Mossinghoff, Georges Rhin, and Qiang Wu**, *"Minimal Mahler Measures"* (`doi:10.1080/10586458.2008.10128872`) — Experimental Mathematics 17 (2008), no. 4, 451-458. Exhaustive small-Mahler frontier using non-cyclotomic auxiliary polynomials (including the established minimum degree-8 irreducible Salem number `≈ 1.280638 > 6/5`), contrasting with the pure cyclotomic LP collapse proved in Theorem 3B and contextualizing Theorem 3C's direct SOS crossing `M(P) > 6/5 > Ω₀` over the broader (not necessarily irreducible) predicate `IsNormalizedSalemPoly · 4`.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent Palomar Comparator verification and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
