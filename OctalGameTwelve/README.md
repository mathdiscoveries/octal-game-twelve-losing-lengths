# `OctalGameTwelve` — Lean 4 Formalization: Flammenkamp's Twelve Losing Lengths for `.0^(k-1)7`

Unconditional Lean 4 (`v4.35.0` + Mathlib) formalization of the octal game `.0^(k-1)7`, in which a move removes `k` adjacent pins from a row:

1. **Flammenkamp's twelve losing lengths**: for every `k ≥ 4` and `k ≤ n ≤ 69k - 19`, `G k n = 0` iff `n ∈ flammenkampTwelve k`, with the 175-run pattern on `[0, 70k)` for every `k ≥ 23` (sharp at `k = 22`) and the failures at `k = 2, 3`.
2. **The general theory**: the first losing length `3k - 1` among `n ≥ k` (for `k ≥ 2`), candidate parity, soundness of the all-`k` symbolic-interval algorithm `symRunAlgo`, and its half-range threshold bound `T(M) ≤ M / 2`.

The companion paper and verification archive are at https://mathdiscoveries.org/results/octal-game-twelve-losing-lengths.

## Module Layout

| File | Contents |
|---|---|
| `OctalGameTwelve.lean` | Library root re-exporting all modules |
| `OctalGameTwelve/Defs.lean` | `mex`, the Sprague–Grundy function `G k n` (well-founded recursion), `Move`, `IsWinningPos`, `IsLosingPos`, `IsLosing`, `xorSum`, the Sprague–Grundy theorem `isLosingPos_iff_xorSum_eq_zero` / `isLosing_iff_G_eq_zero`, and `flammenkampPairs` / `flammenkampTwelve` |
| `OctalGameTwelve/HandProof.lean` | Hand proof from the definition of `G` that `3k - 1` is the first losing length `n ≥ k` |
| `OctalGameTwelve/RunVerifier.lean` | Abstract run-table soundness `runs_sound` and reflected concrete and symbolic run-table verifiers |
| `OctalGameTwelve/BlockVerifier.lean` | Blocked verifier with depth-5 value buckets and block-indexed lower-bound witnesses, keeping kernel recursion shallow |
| `OctalGameTwelve/SymbolicCert.lean` | The 175 symbolic runs `symRuns70` on `[0, 70k)`, checked in the kernel for every `k ≥ 23` |
| `OctalGameTwelve/Concrete2To5.lean` … `Concrete18To22.lean` | Concrete run-table certificates on `[0, 70k)` for `k = 2, …, 22` |
| `OctalGameTwelve/Main.lean` | Theorem 1 and its supporting statements for every `k`, the `k = 2, 3` failures, the thirteenth losing lengths at `k = 4, 5`, and the first occurrences of `8` and `16` |
| `OctalGameTwelve/SymbolicAlgo.lean` | Lemma 3 (candidate parity), the algorithm `symRunAlgo`, Lemma 4 (soundness) and Theorem 5 (threshold bound), plus the conditional `prop_beyond_block69_consequences` (not compared) |
| `OctalGameTwelve/Verify.lean` | 917 `#print axioms` queries, including all 25 compared theorems |
| `OctalGameTwelve/Sanity.lean` | Kernel sanity file (not imported by `OctalGameTwelve`): an affirmative and a negative test for each Challenge definition and a hypothesis-satisfiability witness for every compared theorem with hypotheses |
| `OctalGameTwelve/receipt.json` | Machine-generated kernel verification receipt (build, axioms, local specification comparison, definition audit, sanity) |

## English-to-Lean Theorem Mapping

| Mathematical Claim | Lean Declaration | Exact Signature |
|---|---|---|
| Theorem 1: twelve losing lengths for every `k ≥ 4` | `flammenkamp_twelve_losing_lengths` (`Main.lean`) | `4 ≤ k → k ≤ n → n ≤ 69 * k - 19 → (G k n = 0 ↔ n ∈ flammenkampTwelve k)` |
| Theorem 1 for normal-play losing positions | `flammenkamp_twelve_losing_positions` (`Main.lean`) | `… → (IsLosing k n ↔ n ∈ flammenkampTwelve k)` |
| Theorem 1 as an ordered list | `flammenkamp_first_twelve_losing_list` (`Main.lean`) | `4 ≤ k → (List.range (69 * k - 18)).filter (k ≤ n ∧ G k n = 0) = flammenkampTwelve k` |
| Only the twelve below `70k` for `k ≥ 6` | `flammenkamp_losing_below_70k_of_ge_6` (`Main.lean`) | `6 ≤ k → k ≤ n → n < 70 * k → (G k n = 0 ↔ n ∈ flammenkampTwelve k)` |
| 175-run pattern for `k ≥ 23`, sharp at `22` | `symRuns70_characterization_sharp` (`Main.lean`) | `symRuns70.length = 175 ∧ (∀ k ≥ 23, G k agrees with each run on [0, 70k)) ∧ (a run disagrees with G 22 at 1539)` |
| The law fails at `k = 2`, `k = 3` | `flammenkamp_fails_k2`, `flammenkamp_fails_k3` (`Main.lean`) | exact losing lengths on `[2, 63]` and `[3, 112]`, and `¬` the law |
| Thirteenth losing length at `k = 4`, `5` | `thirteenth_losing_k4`, `thirteenth_losing_k5` (`Main.lean`) | `G 4 259 = 0 ∧ …` and `G 5 328 = 0 ∧ …` |
| Proposition 2: first losing length `3k - 1` (`n ≥ k`, `k ≥ 2`) | `first_losing_length_eq_three_mul_sub_one` (`HandProof.lean`) | `2 ≤ k → G k (3k-1) = 0 ∧ IsLosing k (3k-1) ∧ ∀ n, k ≤ n → n < 3k-1 → G k n ≠ 0 ∧ ¬ IsLosing k n` |
| Values of `G` on the first blocks | `G_of_lt` (`Defs.lean`), `G_eq_one_of_mem_Ico`, `G_eq_two_of_mem_Ico`, `G_three_mul_sub_one` (`HandProof.lean`) | `G k n = 0, 1, 2` on `[0, k)`, `[k, 2k)`, `[2k, 3k-1)` and `G k (3k-1) = 0` |
| Lemma 3: candidate parity | `lem_candidate_parity`, `lem_candidate_parity_isLosing` (`SymbolicAlgo.lean`) | `2 ≤ k → k ≤ n → G k n = 0 → (n-k) % 2 = 1 ∧ G k ((n-k-1)/2) ≠ G k ((n-k+1)/2) ∧ ∃ e ≥ 1, n = 2e-1+k ∧ G k e ≠ G k (e-1)` |
| Lemma 4: symbolic-interval soundness | `lem_symbolic_soundness` (`SymbolicAlgo.lean`) | `1 ≤ M → ∀ k > T(M)`, the breakpoints of `symRunAlgo M` run strictly upward from `(0, 0)` to `(M, 0)`, each run agrees with `G k` on its interval, and the runs cover `[0, Mk)` (contiguity of consecutive runs: `symRunAlgo_core`, not compared) |
| Theorem 5: breakpoint invariant and `T(M) ≤ M / 2` | `thm_threshold_bound` (`SymbolicAlgo.lean`) | final breakpoints `p ≠ 0` have `b ≤ 0`, `1 ≤ φ`; `(symRunAlgo M).2 ≤ M / 2` with coverage for `k > M / 2`; and the `M = 2k - 1` instance |
| Sprague–Grundy theorem | `isLosingPos_iff_xorSum_eq_zero`, `isLosing_iff_G_eq_zero` (`Defs.lean`) | `0 < k → (IsLosingPos k P ↔ xorSum k P = 0)` and `0 < k → (IsLosing k n ↔ G k n = 0)` |
| Proposition 6 (Lean part): first `8` and `16` | `first_val_8_all_k_ge_3`, `first_val_8_fails_k2`, `first_val_16_all_k_ge_5`, `first_val_16_fails_k2_k3_k4` (`Main.lean`) | `3 ≤ k → G k (20k-5) = 8 ∧ ∀ n < 20k-5, G k n ≠ 8`, and likewise `40k-10` for `16` with `5 ≤ k` |
| Example values at `k = 4` | `k4_values_0_to_20` (`Main.lean`) | `(List.range 21).map (G 4) = [0, 0, 0, 0, 1, …, 0, 4]` |

## Trust Boundary

- **Zero external or unproved assumptions** in the 25 compared theorems. `prop_beyond_block69_consequences` is conditional on a hypothesis about block 69 and is not compared.
- **Kernel axioms only**: `Verify.lean` issues 917 `#print axioms` queries, including all 25 compared theorems; public definitions and structures such as `G`, `Move`, `Form` and `symRunAlgo` are not queried there, and `receipt.json` records the separate audit of the 1564-entry trusted definition surface. Only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) appear — zero `sorry`, zero custom axioms, zero `native_decide`.
- **Faithful game objects**: `G` is the mex of the nim-sums over all splits of a row, defined by well-founded recursion; `IsLosingPos` is the normal-play losing predicate on multi-row positions (lists of row lengths), defined from `Move` independently of `G`; `IsLosing k n` is `IsLosingPos k [n]`, and `isLosing_iff_G_eq_zero` connects it to `G`.
- **Scope notes**: part 1 of Theorem 5 covers the breakpoints of the final run list `runBreakpoints (symRunAlgo M).1`, not every intermediate breakpoint; `symRuns70_characterization_sharp` asserts agreement with each run and sharpness, not that the runs partition `[0, 70k)`. The values `32`, `64`, `128` and part 2 of Proposition 6 are outside the Lean package, and Conjecture 7 is open.
