# Flammenkamp's Twelve Losing Lengths in the Octal Game `.0^(k-1)7` for Every `k ≥ 4`

Companion paper, verification archive, and prior-work search logs: [https://mathdiscoveries.org/results/octal-game-twelve-losing-lengths](https://mathdiscoveries.org/results/octal-game-twelve-losing-lengths).

Unconditional Lean 4 (`v4.35.0`) + Mathlib formalization proving the following and selecting them for Palomar comparison. `Solution.lean` and the `OctalGameTwelve` library have zero `sorry`, zero `native_decide` and only Lean's standard axioms; `Challenge.lean` states the 25 compared theorems with intentional `sorry` placeholders:

- **Flammenkamp's twelve losing lengths (Theorem 1):** for every `k ≥ 4`, the losing lengths `n` with `k ≤ n ≤ 69k - 19` of the game in which a move removes `k` adjacent pins from a row are exactly `3k-1, 5k-1, 9k-3, 13k-5, 17k-5, 21k-7, 29k-9, 33k-11, 41k-11, 49k-13, 65k-19, 69k-19`, both for the Sprague–Grundy value `G k n = 0` and for the normal-play losing predicate `IsLosing k n`. For every `k ≥ 23` the values of `G k` on `[0, 70k)` agree with one pattern of 175 runs, which fails at `k = 22`; the law fails at `k = 2` and `k = 3`, and the thirteenth losing length is `259` at `k = 4` and `328` at `k = 5`.
- **The first losing length (Proposition 2):** `3k - 1` is the first losing length `n ≥ k` for every `k ≥ 2`, proved by hand from the definition of `G`.
- **Candidate parity (Lemma 3):** every losing length `n ≥ k` (`k ≥ 2`) has `n - k` odd and `n = 2e - 1 + k` for a breakpoint `e ≥ 1` of `G k`.
- **Symbolic-interval soundness and threshold bound (Lemma 4, Theorem 5):** for every horizon `M ≥ 1`, the runs computed by the executable symbolic algorithm `symRunAlgo M` agree with `G k` on `[0, Mk)` for every `k` above its recorded threshold `T(M)`, and `T(M) ≤ M / 2`.
- **First occurrences of 8 and 16 (Proposition 6, Lean part):** `G k` first takes the value `8` at `20k - 5` for every `k ≥ 3` and the value `16` at `40k - 10` for every `k ≥ 5`, with the stated failures for small `k`.
- **The Sprague–Grundy theorem for `.0^(k-1)7`:** a multi-row position is losing iff the nim-sum of its row values is `0`.

Main results: 5 of 6 in pure-kernel Lean 4 (all 5 selected for Palomar comparison: Theorem 1, Proposition 2, Lemmas 3 and 4, and Theorem 5); Proposition 6 partly in Lean (the first occurrences of `8` and `16` are selected for comparison; the values `32`, `64` and `128` rest on the computation in the companion archive (https://mathdiscoveries.org/results/octal-game-twelve-losing-lengths), and part 2 rests on archived sweeps); Conjecture 7 open and not counted. `comparator.json` selects 25 theorems for Palomar comparison.

Logged prior-work searches (litsearch gate runs across OEIS, arXiv, zbMATH, OpenAlex, Semantic Scholar and Stack Exchange; CORE 2026-11-20; Google Scholar 2026-11-22) did not find a prior proof of the twelve-length law for all `k ≥ 4`.

AI systems generated and checked this work. No human mathematician has yet refereed the proof.

## Build & Verify

```bash
lake build OctalGameTwelve Challenge Solution OctalGameTwelve.Sanity OctalGameTwelve.Verify
lake env lean OctalGameTwelve/Verify.lean
```

Independent `Challenge`/`Solution` comparison runs via Palomar Comparator tooling configured in `.github/workflows/palomar-preflight.yml` (not a standalone `lakefile.toml` target).

## Prior Work and Antecedents

- **Achim Flammenkamp**, *"Sprague-Grundy Values of Octal Games"* (`https://wwwhomes.uni-bielefeld.de/achim/octal.html`, fetched 2026-11-30) — States the twelve-length conjecture for `.0^(k-1)7` in the text after Table 4, confirmed there numerically for `3 < k < 32`, and tabulates the first positions `20k-5` (`k > 2`) and `40k-10` (`k > 4`) of the values `8` and `16`.
- **Richard K. Guy and Cedric A. B. Smith**, *"The G-values of various games"* (`https://doi.org/10.1017/S0305004100031509`) — Origin of octal-game notation; cited as standard background (not read).
- **Antoine Dailly, Eric Duchêne, Urban Larsson and Gabrielle Paris**, *"Partition games"* (`https://arxiv.org/abs/1803.02621`, `https://doi.org/10.1016/j.dam.2020.05.032`) — Nim-sequence laws valid for whole families of cut-sets of the game CUT.
- **Elwyn R. Berlekamp, John H. Conway, and Richard K. Guy**, *"Winning Ways for Your Mathematical Plays"* (`https://doi.org/10.1201/9780429487330`, CRC Press, 2018) — Standard reference for impartial normal play and octal notation (not read).
- **Aaron Siegel**, *"Combinatorial Game Theory"* (`https://doi.org/10.1090/gsm/146`, AMS GSM 146, 2013) — Standard reference for impartial games and the Sprague–Grundy theorem (not read).
- **Éric Duchêne, Victor Marsault, Aline Parreau, and Michel Rigo**, *"Taking-and-merging games as rewrite games"* (`https://doi.org/10.23638/DMTCS-22-4-5`, `https://arxiv.org/abs/1902.07011`, DMTCS 22(4), article 5200, 2020) — Taking-and-merging games on words (open-access text read).
- **Paul Ellis and Thotsaporn Aek Thanatipanonda**, *"The arithmetic-periodicity of CUT for C = {1, 2c}"* (`https://doi.org/10.1016/j.dam.2022.08.027`, `https://arxiv.org/abs/2203.02457`, Discrete Applied Mathematics 322, 2022) — Uniform arithmetic-periodic nim-sequence law across a game family (open-access text read).
- **Adrien Guignard and Éric Sopena**, *"Compound Node-Kayles on paths"* (`https://doi.org/10.1016/j.tcs.2008.12.053`, `https://arxiv.org/abs/0806.3033`, Theoretical Computer Science 410, 2009) — Compound Node-Kayles rules on paths (open-access text read).
- **Sierra Brown, Spencer Daugherty, Eugene Fiorini, Barbara Maldonado, Diego Manzano-Ruiz, Sean Rainville, Riley Waechter, and Tony W. H. Wong**, *"Nimber sequences of Node-Kayles games"* (*Journal of Integer Sequences* 23(3), Article 20.3.5, 2020; Zbl 1437.91109) — Matches Node-Kayles on the square and cube of a path with `.11337` and `.1113337` (open-access text read).
- **J. P. Grossmann and Richard J. Nowakowski**, *"A ruler regularity in hexadecimal games"* (*Games of No Chance 4*, MSRI 63, 2015; Zbl 1380.91045) — Ruler regularity in hexadecimal games (open-access text read).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
