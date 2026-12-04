# Flammenkamp's Twelve Losing Lengths in `.0^(k-1)7` for Every `k >= 4`

Unconditional pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization proving Achim Flammenkamp's twelve losing-length conjecture for every integer `k >= 4`, together with the normal-play Sprague–Grundy theorem, the hand proof for `3k - 1` (`k >= 2`), exact failures at `k = 2` and `k = 3`, and first-occurrence companion laws for nimbers `8` (`20k - 5`, `k >= 3`) and `16` (`40k - 10`, `k >= 5`).

- **Companion paper & verification archive:** https://mathdiscoveries.org/results/octal-game-twelve-losing-lengths
- **Coverage:** 21 compared theorems in `Challenge.lean` / `Solution.lean` / `comparator.json` (896 audited declarations in the companion verification archive, `0 sorry`, `0 native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only).
- **Author & status:** Directed by Tyler B. Hughes; generated and mechanically checked by AI research agents. No human mathematician has yet refereed the proof.

## Build

```sh
lake build
```

## Prior Work and Antecedents

- *"[Flammenkamp, "Sprague-Grundy Values of Octal"* ([Flammenkamp, "Sprague-Grundy Values of Octal).
- **Brown et al.**, *"Nimber Sequences of Node-Kayles Games"* (Brown et al., "Nimber Sequences of Node-Kayles Games", *J. Integer) — Brown et al., "Nimber Sequences of Node-Kayles Games", *J. Integer
- **Dailly, Duchene, Larsson, and Paris**, *"Partition games"* (Dailly, Duchene, Larsson and Paris, "Partition games",) — Dailly, Duchene, Larsson and Paris, "Partition games",
- *"Winning Ways"* (*Winning Ways*, chapter 4, "Sparse Space) — *Winning Ways*, chapter 4, "Sparse Space
