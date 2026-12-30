# Cited places

These are the places in earlier works from which this package takes a statement or a method. The 1971 article of C. J. Smyth was not opened; its bound is used as the 2008 survey and P. M. Voutier (2026) state it. The 2008 article of M. J. Mossinghoff, G. Rhin, and Q. Wu was not opened; its exhaustive bound is quoted as Y. Chervonyi, S. Gukov, and T. Luong (2026) state it in Table 1.

| Key | Citation & URL / DOI | Access date | Read depth | Supported claim |
|---|---|---|---|---|
| `smyth2008` | C. J. Smyth, "The Mahler measure of algebraic numbers: a survey", in *Number Theory and Polynomials*, LMS Lecture Note Ser. 352, Cambridge Univ. Press (2008), 322-349. `doi:10.1017/cbo9780511721274.021`, `arXiv:math/0701397v2` | 2026-12-29 | full text of Section 5.1 read | Statement of Smyth's 1971 bound for nonreciprocal algebraic integers and outline of its proof, adapted in `smyth_theorem`. |
| `em2025` | S. El-Serafy, J. McKee, "Small Mahler measures with bounds on the house and shortness", *Canad. Math. Bull.* 68 (2025), 603-619. `doi:10.4153/s0008439524000900` | 2026-12-29 | full text of Table 1 and of pp. 609-610 read | The four pentanomials of `prop1C_pentanomial_omega0_witnesses`: two in the table and two by changing the sign of the variable. |
| `voutier2026b` | P. M. Voutier, "On Boyd's conjecture and the spectrum of the Mahler measure for non-reciprocal polynomials", `arXiv:2612.35409v1` (2026). `https://arxiv.org/abs/2612.35409` | 2026-12-30 | full text of Section 1.1 read | Statement of Smyth's 1971 theorem for irreducible nonreciprocal integer polynomials with nonzero constant term, the form proved in `smyth_theorem`. |
| `chervonyi2026` | Y. Chervonyi, S. Gukov, T. Luong, "Breaking the high-degree barrier in Lehmer's problem with a human-AI discovery loop", `arXiv:2610.30277v2` (2026). `https://arxiv.org/abs/2610.30277v2` | 2026-12-30 | full text of Table 1 on p. 5 read | Quotes Mossinghoff, Rhin and Wu (2008) for the exhaustive bound $M(P) \ge M(L) \approx 1.17628$ for non-cyclotomic $P \in \mathbb{Z}[x]$ of degree $d \le 55$ (even $d \le 54$), whose degree-8 Salem case is independently proved in `deg8_salem_mahlerMeasure_gt_six_fifths`. |

```json
{
  "standard": "cited-places v1",
  "places": [
    {
      "key": "smyth2008",
      "place": "Section 5.1",
      "opened": "https://arxiv.org/abs/math/0701397v2",
      "edition": "arXiv:math/0701397v2, 28 January 2008, pp. 327-329",
      "words": "5.1. Results for nonreciprocal algebraic numbers and polynomials. ... In 1971 Smyth [155] independently improved the constant in (14), showing for α a nonreciprocal algebraic integer ... The method of proof of (15) was based on the Maclaurin expansion of the rational function"
    },
    {
      "key": "em2025",
      "place": "Table 1",
      "opened": "https://doi.org/10.4153/s0008439524000900",
      "edition": "Version of record, Canad. Math. Bull. 68 (2025), no. 2, p. 610",
      "words": "Table 1: All primitive monic reciprocal polynomials in Z[z] that have length 5 and house at least Lehmer’s number, along with their Mahler measures. Only one of P(z) and P(−z) is shown."
    },
    {
      "key": "voutier2026b",
      "place": "Section 1.1",
      "opened": "https://arxiv.org/abs/2612.35409v1",
      "edition": "arXiv:2612.35409v1, 21 December 2026, pp. 1-2",
      "words": "1.1. Background. ... In this paper a non-reciprocal polynomial is assumed to have positive degree and nonzero constant term. ... Smyth [10] proved that for irreducible non-reciprocal polynomials P, we have"
    },
    {
      "key": "chervonyi2026",
      "place": "Table 1",
      "opened": "https://arxiv.org/abs/2610.30277v2",
      "edition": "arXiv:2610.30277v2, 17 December 2026, p. 5",
      "words": "Table 1 | Historical progression of unconditional general lower bounds on the Mahler measure M (P ) for non-cyclotomic P ∈ Z[x] of degree d, contrasted with Lehmer’s conjecture and Conjecture 1. ... Mossinghoff–Rhin–Wu [31] 2008 M (P ) ≥ M (L) ≈ 1.17628 Exhaustive, d ≤ 55 (even d ≤ 54; odd via [33])"
    }
  ]
}
```
