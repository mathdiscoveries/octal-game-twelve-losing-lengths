# Flammenkamp's Twelve Losing Lengths in `.0^(k-1)7` for Every `k >= 4`

Unconditional pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization proving Achim Flammenkamp's twelve losing-length conjecture for every integer `k >= 4`, together with the normal-play Sprague–Grundy theorem, the hand proof for `3k - 1` (`k >= 2`), exact failures at `k = 2` and `k = 3`, and first-occurrence companion laws for nimbers `8` (`20k - 5`, `k >= 3`) and `16` (`40k - 10`, `k >= 5`).

- **Companion paper & verification archive:** https://mathdiscoveries.org/results/octal-game-twelve-losing-lengths
- **Coverage:** 21 compared theorems in `Challenge.lean` / `Solution.lean` / `comparator.json` (896 audited declarations in the companion verification archive, `0 sorry`, `0 native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only).
- **Author & status:** Directed by Tyler B. Hughes; generated and mechanically checked by AI systems. No human mathematician has yet refereed the proof.

## Build

```sh
lake build
```

## Prior Work and Antecedents

- **Achim Flammenkamp**, *"Sprague-Grundy Values of Octal Games"* ([https://wwwhomes.uni-bielefeld.de/achim/octal.html](https://wwwhomes.uni-bielefeld.de/achim/octal.html)) — Achim Flammenkamp's octal-games table (2026) poses the conjecture listing the exact twelve P-positions of the octal game .0^(k-1)7 for all k >= 4, proved here in pure-kernel Lean 4.
- **Sierra Brown, Spencer Daugherty, Eugene Fiorini, Barbara Maldonado, Diego Manzano-Ruiz, Sean Rainville, Riley Waechter, Tony W. H. Wong**, *"Nimber sequences of Node-Kayles games"* ([https://cs.uwaterloo.ca/journals/JIS/VOL23/Wong/wong25.html](https://cs.uwaterloo.ca/journals/JIS/VOL23/Wong/wong25.html)) — Brown et al. (2020), J. Integer Seq. 23, Art. 20.3.5 (citing OEIS A071426 and A071441), study Node-Kayles on powers of paths, an equivalent formulation of .0^(k-1)7.
- **Antoine Dailly, Éric Duchêne, Urban Larsson, Gabrielle Paris**, *"Partition games"* ([arXiv:1803.02621](https://arxiv.org/abs/1803.02621), [doi:10.1016/j.dam.2020.05.032](https://doi.org/10.1016/j.dam.2020.05.032)) — Dailly, Duchêne, Larsson, and Paris (2020), Discrete Appl. Math. 285, 509-525 (DOI 10.1016/j.dam.2020.05.032; arXiv:1803.02621), establish parametric laws for partition-game families.
- **Elwyn R. Berlekamp, John H. Conway, Richard K. Guy**, *"Winning Ways for Your Mathematical Plays"* ([doi:10.1201/9780429487330](https://doi.org/10.1201/9780429487330)) — Berlekamp, Conway, and Guy (2nd ed., 2001; CRC Press 2018, DOI 10.1201/9780429487330), standard reference for octal-game notation and Sprague-Grundy theory (print edition not read in full).
- **Paul Ellis, Thotsaporn Aek Thanatipanonda**, *"The arithmetic-periodicity of CUT for C = {1, 2c}"* ([arXiv:2203.02457](https://arxiv.org/abs/2203.02457), [doi:10.1016/j.dam.2022.08.027](https://doi.org/10.1016/j.dam.2022.08.027)) — Ellis and Thanatipanonda (2022), Discrete Appl. Math. 322, 391-403 (DOI 10.1016/j.dam.2022.08.027; arXiv:2203.02457), prove arithmetic-periodicity for parametric CUT games.
