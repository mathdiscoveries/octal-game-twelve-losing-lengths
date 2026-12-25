# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact recomputation for Flammenkamp's twelve losing lengths (.0^{k-1}7). | Sections 1, 2, 4, 6, 7 | 61 s |
| `paper/figures/make_architecture.py` | Generate Discovery & Proof Architecture schematic (7.00 in x 2.45 in, 300 DPI). | not named in the text | 20 s |
| `paper/figures/make_hero.py` | Generate Page-1 wide hero graphic at 1:1 print scale (6.50 in x 1.56 in, 300 DPI). | not named in the text | 4 s |
| `paper/figures/make_runs_and_thresholds.py` | Generate Body Figure 2: Nimber Run Structure & Symbolic Threshold Bound (7.00 in x 2.72 in, 300 DPI). | not named in the text | 13 s |
| `paper/sweep/kint.c` | kint.c -- Grundy values of the remove-k-pins game .0^(k-1)7 for ONE k, on integers, by lazy per-run cursors in a two-level calendar. | not named in the text | not run for this page |
| `paper/sweep/ksym.c` | ksym.c -- the remove-k-pins game .0^(k-1)7 for ALL large k at once. | not named in the text | not run for this page |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.
The programs in C need a C compiler.

## The programs in `sweep/`

Part 2 of Proposition 6 rests on them: a thirteenth losing form 8255k - 2441 for every k >= 265, and a fourteenth, 11247k - 3475, for every k >= 433. It is not proved in Lean. The twelve forms of the main theorem do not rest on these programs. `sweep/README.md` has the commands.

On 25 December 2026, on a Linux machine:

- `ksym.c` ran again for both forms. It gives 8255k - 2441 for all k from 349 on, and 11247k - 3475 for all k from 433 on.
- `kint.c` ran again for k = 300 and for every k from 332 to 348, with exactly the thirteen losing lengths from k on.
- `kint.c` was not run again for k = 265 to 299 and k = 301 to 331, about an hour for each k. For those k, the thirteenth form rests on the recorded runs.

These files belong to the edition 2026-12-13-v7 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `0fb102be000326158b18aa44f61885daca7d1ab6aba0296175bef637833ca1c5`; of this copy: `111ad8a5c5aebbece4cd292b39d439ae1295afc659b7f4e6cd88a935584f6943`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
