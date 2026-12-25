# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic 100% zero-float exact verification script for lehmer-mahler-measure. | Sections 2, 3 | 45 s |
| `paper/figures/make_figures.py` | Generate publication-quality PNG figures for lehmer-mahler-measure. | not named in the text | 25 s |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Primitive zero-float scans find 0 cases in (1, theta_0) across 5,696 monic H=1 (d<=18) and 83,328 monic \|a_0\|=1 inner-H=2 (d<=30) quadrinomials and 1,592 \|c\| in {2,3}, 2m<=50 two-blocks (with two d=4, c=+2 M=1 cases), and 0 cases in (1, Omega_0) across 1,956 monic H=1 reciprocal (2m<=80) and 140,209 Newman (d<=45) pentanomials. | by the program, not in Lean | `paper/compute.py` |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-12-v6 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `inputs/lean/receipt.json`: the receipt as the Lean package here holds it. SHA-256 of the original: `e763bdfe604908be6fcf28f049859a58ad17a67215021d453b6cbfc99f3edfae`; of this copy: `9e96520887b21c858947b20ac9d7a0e2b4ae365dda3283192af18aa518c8937e`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `57340f6f61f4c3f91d745ef5b5204a5beb6cb703dd3639b8638baeb9851ec2c3`; of this copy: `51c7ff6f0b08badbd90860551779800088000a32c7c410dbfe2361ec2c508225`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
- `receipt.json`: the receipt as the Lean package here holds it. SHA-256 of the original: `a321a1a1b5a296c17d4023c61f27c96cbe04d3882a869d9f658748fcd2596232`; of this copy: `9e96520887b21c858947b20ac9d7a0e2b4ae365dda3283192af18aa518c8937e`.
