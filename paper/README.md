# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Numerical checks for three-vector-rademacher-complexity-bound. | Sections 1, 5, 6 | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.15.
The Python import scan found no third-party imports.

## Copies with changes

Programs supplied with changes:

- `compute.py`: a copy; comments say which checks use floating point with a tolerance and which Python is needed; no line of code differs. SHA-256 of the original: `24ab1fa103a88f9b07db0af25503d035c40f66da24b8b1ffa429efbd070de609`; of this copy: `862a7b0554b00424a388f4cc3dd8bfa20c490ba082db707e72a5473df992e7da`.

These files belong to the edition 2026-12-28-v6 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `c7642f472de5d3034546203fbe667662857c207b90f10db4a5ba8b473bebfc2a`; of this copy: `1b0d8a6b1bc1b88ec8a3d08d607ad4e9b9d92e6e740035bc77c4d31eac82febe`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
