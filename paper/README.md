# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic 100% zero-float exact verification script for lehmer-mahler-measure. | Sections 2, 3 | 6 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Primitive zero-float scans find 0 cases in (1, theta_0) across 5,696 monic H=1 (d<=18) and 83,328 monic \|a_0\|=1 inner-H=2 (d<=30) quadrinomials and 1,592 \|c\| in {2,3}, 2m<=50 two-blocks (with two d=4, c=+2 M=1 cases), and 0 cases in (1, Omega_0) across 1,956 monic H=1 reciprocal (2m<=80) and 140,209 Newman (d<=45) pentanomials. | The full claim relies on a certificate. Lean does not check the scans; compute.py does. Its fast filter leaves out 228,232 polynomials with the test p4 <= 0 or 64 q^2 >= 125 p4, where p4 = P(4) and q = (sigma\*P-P\*)(4). Lean proves the theorem that it uses (Theorem 23, prefilter_gcd_sound_unconditional): if P is monic with constant term sigma = 1 or -1 and its Mahler measure is below theta_0, then sigma\*P = P\*. The rest of the argument is by hand. All filtered quadrinomials and Newman pentanomials are monic with constant term 1 or -1. P(4) is positive: a quadrinomial of degree d has coefficients of absolute value at most 2, so P(4) >= 4^d - 2(4^d - 1)/3 > 0, and a Newman polynomial has no negative term. So the test can hold only if q is not 0. Then sigma\*P is not P\*, and the Mahler measure of P is at least theta_0. For the Newman pentanomials this is enough because Omega_0 < theta_0. The test holds for 228,232 of the 228,332 q=(sigma\*P-P\*)(4)!=0 entries: 5,496 H=1 quads, 82,718 inner-H=2 quads and 140,018 Newman pents. For the remaining 4,549 entries compute.py makes deterministic checks without floating-point numbers (4,325 Graeffe coefficient bounds, 217 complete cyclotomic factorizations, 5 exact L_10(+-x) matches after factor removal, and 2 exact Mahler-measure interval certifications; Tables 1-2). | `paper/compute.py` |

The paper lists these external checks.

- `paper/compute.py` checks the hypothesis Exhaustive primitive integer-arithmetic scans across 232,781 candidates (5,696 H=1 d<=18 and 83,328 inner-H=2 d<=30 quadrinomials; 1,592 two-blocks \|c\| in {2,3}, 2m<=50; 1,956 monic H=1 reciprocal 2m<=80 and 140,209 Newman d<=45 pentanomials): the implemented test 64 q^2 >= 125 P(4) selects 228,232 of the 228,332 entries with q=(sigma\*P-P\*)(4)!=0 (5,496 H=1 quads, 82,718 inner-H=2 quads, 140,018 Newman pents), pruning them under unconditional Theorem 23; the remaining 4,549 entries are resolved deterministically without floats via 4,325 Graeffe coefficient bounds, 217 complete cyclotomic factorizations, 5 exact L_10(+-x) matches after cyclotomic factor removal, and 2 exact Mahler-measure interval certifications.

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. The `numbers.json` that they gave is the copy here, not the original that Checksums names beside it.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-30-v10 of the paper.
<!-- edition folder 2026-12-30-v10 -->

## Checksums

`SHA256SUMS` covers the files that were laid into this folder and its subfolders for the paper, except this `README.md` and `SHA256SUMS` itself. A file here that it does not list comes with the Lean package. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `inputs/lean/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `963880c225f75fbd93a29970ef6b3dc32634f5487ea66e244ce02f6c14570aea`; of this copy: `fe56ef16cd80c5d467fe1df3309f74abf35de781570d88594a4bd1c002ec5898`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `b07681b69d5d2cf4fb298f61d2677c88b93e3b60675424b8b03eaf9c592cd5ac`; of this copy: `9d1458d0cc5b6d0cf5d427a5b6b5adc0ea527ab159d6fa3022bebbbccd35464b`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and where no path is given the output goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `e34c648491cdf0cc92153c5d6545cfa35dc35957951ee163f99b71e2f11d5ef7`; of this copy: `fe56ef16cd80c5d467fe1df3309f74abf35de781570d88594a4bd1c002ec5898`.
