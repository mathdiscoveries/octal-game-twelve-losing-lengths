/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OctalGameTwelve.Defs
public import OctalGameTwelve.HandProof
public import OctalGameTwelve.SymbolicCert
public import OctalGameTwelve.Concrete2To5
public import OctalGameTwelve.Concrete6To9
public import OctalGameTwelve.Concrete10To13
public import OctalGameTwelve.Concrete14To17
public import OctalGameTwelve.Concrete18To22

import Mathlib.Tactic

/-!
# Main Unconditional Theorems: Flammenkamp's Twelve Losing Lengths for `.0^(k-1)7`

Unifies the pure-kernel symbolic 175-run certificate (`k ≥ 23`) and the 21 concrete pure-kernel
certificates (`k = 2, ..., 22`) into unconditional theorems covering every `k`:

1. **`flammenkamp_twelve_losing_lengths` & `flammenkamp_twelve_losing_positions`**:
   For every `k ≥ 4` and every `n` with `k ≤ n ≤ 69 * k - 19`,
   `G k n = 0 ↔ n ∈ flammenkampTwelve k` (and `IsLosing k n ↔ n ∈ flammenkampTwelve k`).
2. **`flammenkamp_first_twelve_losing_list`**:
   For every `k ≥ 4`, the ordered list of all losing lengths in `[k, 69 * k - 19]` is strictly
   increasing and equals `flammenkampTwelve k = [3k-1, 5k-1, 9k-3, 13k-5, 17k-5, 21k-7, 29k-9,
   33k-11, 41k-11, 49k-13, 65k-19, 69k-19]`.
3. **`flammenkamp_losing_below_70k_of_ge_6`**:
   For every `k ≥ 6` and `k ≤ n < 70 * k`, `G k n = 0 ↔ n ∈ flammenkampTwelve k`.
4. **`thirteenth_losing_k4`, `thirteenth_losing_k5`, `k4_values_0_to_20`**:
   Exact 13th losing lengths `259` (`k = 4`) and `328` (`k = 5`), plus exact values `G 4 0..20`.
5. **`flammenkamp_fails_k2`, `flammenkamp_fails_k3`**:
   Exact first twelve losing lengths and explicit counterexamples (`n = 25` for `k = 2`,
   `n = 32` for `k = 3`) showing Flammenkamp's formula fails at `k = 2` and `k = 3`.
6. **`symRuns70_characterization_sharp`**:
   The 175-run symbolic pattern holds for all `k ≥ 23` (and in particular `k ≥ 28`) on `[0, 70*k)`
   and fails at `k = 22` (`n = 1539 = 70*22 - 1`), proving threshold `23` is sharp.
7. **`first_val_8_all_k_ge_3`, `first_val_16_all_k_ge_5`** (with sharp failures at `k = 2` and
   `k = 3, 4`): Flammenkamp's companion first-occurrence laws `20*k - 5` (value `8`) and
   `40*k - 10` (value `16`).
-/

@[expose] public section

namespace OctalGameTwelve

/-! ## Section 1: Strict-Order Uniqueness Helper for Ordered Lists -/

/-- Two strictly increasing lists of natural numbers with identical membership are equal. -/
theorem eq_of_pairwise_lt_of_mem_iff : ∀ {l₁ l₂ : List ℕ},
    l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, hmem => by
    exfalso
    have := (hmem y).mpr (List.mem_cons_self ..)
    cases this
  | x :: xs, [], _, _, hmem => by
    exfalso
    have := (hmem x).mp (List.mem_cons_self ..)
    cases this
  | x :: xs, y :: ys, h1, h2, hmem => by
    rcases List.pairwise_cons.mp h1 with ⟨hx, hxs⟩
    rcases List.pairwise_cons.mp h2 with ⟨hy, hys⟩
    have hxy : x = y := by
      have hx_in : x ∈ y :: ys := (hmem x).mp (List.mem_cons_self ..)
      have hy_in : y ∈ x :: xs := (hmem y).mpr (List.mem_cons_self ..)
      rcases List.mem_cons.mp hx_in with h1' | h1'
      · exact h1'
      · rcases List.mem_cons.mp hy_in with h2' | h2'
        · exact h2'.symm
        · have := hy x h1'; have := hx y h2'; omega
    subst hxy
    congr 1
    refine eq_of_pairwise_lt_of_mem_iff hxs hys (fun z => ?_)
    constructor
    · intro hz
      have hzx : x < z := hx z hz
      have hz' : z ∈ x :: ys := (hmem z).mp (List.mem_cons_of_mem x hz)
      rcases List.mem_cons.mp hz' with rfl | hz''
      · omega
      · exact hz''
    · intro hz
      have hzx : x < z := hy z hz
      have hz' : z ∈ x :: xs := (hmem z).mpr (List.mem_cons_of_mem x hz)
      rcases List.mem_cons.mp hz' with rfl | hz''
      · omega
      · exact hz''

theorem pairwise_lt_range (N : ℕ) : (List.range N).Pairwise (· < ·) := by
  induction N with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    simp only [List.mem_range] at ha
    simp only [List.mem_singleton] at hb
    omega

/-- Filtering `List.range N` by a predicate matching a strictly increasing list `L ⊆ [0, N)`
recovers `L` identically. -/
theorem filter_range_eq_of_strictlyIncreasing {N : ℕ} {p : ℕ → Bool} {L : List ℕ}
    (hL : L.Pairwise (· < ·))
    (hbound : ∀ x ∈ L, x < N)
    (hiff : ∀ n < N, p n = true ↔ n ∈ L) :
    (List.range N).filter p = L := by
  refine eq_of_pairwise_lt_of_mem_iff ((pairwise_lt_range N).filter p) hL (fun x => ?_)
  simp only [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hxN, hpx⟩
    exact (hiff x hxN).mp hpx
  · intro hxL
    have hxN := hbound x hxL
    exact ⟨hxN, (hiff x hxN).mpr hxL⟩

/-! ## Section 2: Flammenkamp's Conjecture for Every `k ≥ 4` (Unconditional) -/

/-- For every `k ≥ 6` and every `n` with `k ≤ n < 70 * k`, `G k n = 0` iff `n` is one of
Flammenkamp's twelve losing lengths. -/
theorem flammenkamp_losing_below_70k_of_ge_6 {k n : ℕ} (hk : 6 ≤ k)
    (hlo : k ≤ n) (hhi : n < 70 * k) :
    G k n = 0 ↔ n ∈ flammenkampTwelve k := by
  by_cases h23 : 23 ≤ k
  · exact G_eq_zero_iff_flammenkamp_of_ge_23 h23 hlo hhi
  · have hk_cases :
        k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨
        k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact G_eq_zero_iff_flammenkamp_k6 hlo hhi
    · exact G_eq_zero_iff_flammenkamp_k7 hlo hhi
    · exact G_eq_zero_iff_flammenkamp_k8 hlo hhi
    · exact G_eq_zero_iff_flammenkamp_k9 hlo hhi
    · exact G_eq_zero_iff_flammenkamp_k10 hlo hhi
    · exact G_eq_zero_iff_flammenkamp_k11 hlo hhi
    · exact G_eq_zero_iff_flammenkamp_k12 hlo hhi
    · exact G_eq_zero_iff_flammenkamp_k13 hlo hhi
    · exact G_eq_zero_iff_flammenkamp_k14 hlo hhi
    · exact G_eq_zero_iff_flammenkamp_k15 hlo hhi
    · exact G_eq_zero_iff_flammenkamp_k16 hlo hhi
    · exact G_eq_zero_iff_flammenkamp_k17 hlo hhi
    · exact G_eq_zero_iff_flammenkamp_k18 hlo hhi
    · exact G_eq_zero_iff_flammenkamp_k19 hlo hhi
    · exact G_eq_zero_iff_flammenkamp_k20 hlo hhi
    · exact G_eq_zero_iff_flammenkamp_k21 hlo hhi
    · exact G_eq_zero_iff_flammenkamp_k22 hlo hhi

/-- **Main Theorem (Flammenkamp's Conjecture, all `k ≥ 4`)**:
For every `k ≥ 4` and every `n` with `k ≤ n ≤ 69 * k - 19`, `G k n = 0` if and only if
`n ∈ {3k-1, 5k-1, 9k-3, 13k-5, 17k-5, 21k-7, 29k-9, 33k-11, 41k-11, 49k-13, 65k-19, 69k-19}`. -/
theorem flammenkamp_twelve_losing_lengths {k n : ℕ} (hk : 4 ≤ k)
    (hlo : k ≤ n) (hhi : n ≤ 69 * k - 19) :
    G k n = 0 ↔ n ∈ flammenkampTwelve k := by
  by_cases h6 : 6 ≤ k
  · exact flammenkamp_losing_below_70k_of_ge_6 h6 hlo (by omega)
  · have h45 : k = 4 ∨ k = 5 := by omega
    rcases h45 with rfl | rfl
    · exact G_eq_zero_iff_flammenkamp_k4 hlo hhi
    · exact G_eq_zero_iff_flammenkamp_k5 hlo hhi

/-- **Main Theorem (Normal-Play Game-Tree Formulation, all `k ≥ 4`)**:
For every `k ≥ 4` and every `n` with `k ≤ n ≤ 69 * k - 19`, a single row of `n` pins is a
normal-play losing position (`IsLosing k n`) iff `n ∈ flammenkampTwelve k`. -/
theorem flammenkamp_twelve_losing_positions {k n : ℕ} (hk : 4 ≤ k)
    (hlo : k ≤ n) (hhi : n ≤ 69 * k - 19) :
    IsLosing k n ↔ n ∈ flammenkampTwelve k := by
  rw [isLosing_iff_G_eq_zero (by omega)]
  exact flammenkamp_twelve_losing_lengths hk hlo hhi

/-- **Ordered First-Twelve Formulation (Flammenkamp's Conjecture)**:
For every `k ≥ 4`, the ordered list of all losing lengths `n ≥ k` up to `69 * k - 19` is
strictly increasing of length 12 and equals `flammenkampTwelve k`. -/
theorem flammenkamp_first_twelve_losing_list {k : ℕ} (hk : 4 ≤ k) :
    (List.range (69 * k - 18)).filter (fun n => decide (k ≤ n) && (G k n == 0)) =
      flammenkampTwelve k := by
  refine filter_range_eq_of_strictlyIncreasing
    (flammenkampTwelve_strictlyIncreasing (by omega))
    (fun x hx => by have := (flammenkampTwelve_bounds (by omega) hx).2; omega)
    (fun n hn => ?_)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hkn, hg0⟩
    exact (flammenkamp_twelve_losing_lengths hk hkn (by omega)).mp hg0
  · intro hmem
    have hb := flammenkampTwelve_bounds (by omega) hmem
    exact ⟨hb.1, (flammenkamp_twelve_losing_lengths hk hb.1 hb.2).mpr hmem⟩

/-! ## Section 3: Exact Thirteenth Losing Lengths at `k = 4, 5` and Opening Values at `k = 4` -/

/-- For `k = 4`, the 13th losing length is `259` (immediately after `257 = 69*4 - 19`, with
`258` winning), and the losing lengths in `[4, 280)` are `flammenkampTwelve 4 ++ [259]`. -/
theorem thirteenth_losing_k4 :
    G 4 259 = 0 ∧ IsLosing 4 259 ∧ G 4 258 ≠ 0 ∧
    ∀ n, 4 ≤ n → n < 280 → (G 4 n = 0 ↔ n ∈ flammenkampTwelve 4 ++ [259]) := by
  have hall : ∀ n, 4 ≤ n → n < 280 → (G 4 n = 0 ↔ n ∈ flammenkampTwelve 4 ++ [259]) :=
    fun _ h1 h2 => G_eq_zero_iff_k4_below_280 h1 h2
  have h259 : G 4 259 = 0 := (hall 259 (by omega) (by omega)).mpr (by simp [flammenkampTwelve_eq])
  have h258 : G 4 258 ≠ 0 := by
    intro h0
    have := (hall 258 (by omega) (by omega)).mp h0
    simp [flammenkampTwelve_eq] at this
  exact ⟨h259, (isLosing_iff_G_eq_zero (by omega)).mpr h259, h258, hall⟩

/-- For `k = 5`, the 13th losing length is `328` (immediately after `326 = 69*5 - 19`, with
`327` winning), and the losing lengths in `[5, 350)` are `flammenkampTwelve 5 ++ [328]`. -/
theorem thirteenth_losing_k5 :
    G 5 328 = 0 ∧ IsLosing 5 328 ∧ G 5 327 ≠ 0 ∧
    ∀ n, 5 ≤ n → n < 350 → (G 5 n = 0 ↔ n ∈ flammenkampTwelve 5 ++ [328]) := by
  have hall : ∀ n, 5 ≤ n → n < 350 → (G 5 n = 0 ↔ n ∈ flammenkampTwelve 5 ++ [328]) :=
    fun _ h1 h2 => G_eq_zero_iff_k5_below_350 h1 h2
  have h328 : G 5 328 = 0 := (hall 328 (by omega) (by omega)).mpr (by simp [flammenkampTwelve_eq])
  have h327 : G 5 327 ≠ 0 := by
    intro h0
    have := (hall 327 (by omega) (by omega)).mp h0
    simp [flammenkampTwelve_eq] at this
  exact ⟨h328, (isLosing_iff_G_eq_zero (by omega)).mpr h328, h327, hall⟩

/-- Exact Sprague–Grundy values `G 4 n` for `n = 0, ..., 20`. -/
theorem k4_values_0_to_20 :
    (List.range 21).map (G 4) =
      [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 0, 4] :=
  G_k4_values_0_to_20

/-! ## Section 4: Failure of the Twelve-Length Formula for `k = 2` and `k = 3` -/

/-- **Failure for `k = 2` (Dawson's Kayles)**: the first twelve losing lengths are
`[5, 9, 15, 21, 25, 29, 35, 39, 43, 55, 59, 63]`; the 5th is `25` rather than `17*2 - 5 = 29`,
so Flammenkamp's twelve-length law fails at `k = 2`. -/
theorem flammenkamp_fails_k2 :
    (∀ n, 2 ≤ n → n ≤ 63 →
      (G 2 n = 0 ↔ n ∈ [5, 9, 15, 21, 25, 29, 35, 39, 43, 55, 59, 63])) ∧
    (G 2 25 = 0 ∧ IsLosing 2 25 ∧ 25 ∉ flammenkampTwelve 2) ∧
    ¬ (∀ n, 2 ≤ n → n ≤ 69 * 2 - 19 → (G 2 n = 0 ↔ n ∈ flammenkampTwelve 2)) := by
  have h25not : 25 ∉ flammenkampTwelve 2 := by decide
  refine ⟨fun n h1 h2 => G_eq_zero_iff_k2 h1 h2,
    ⟨G_k2_25, (isLosing_iff_G_eq_zero (by omega)).mpr G_k2_25, h25not⟩, ?_⟩
  intro hall
  exact h25not ((hall 25 (by omega) (by omega)).mp G_k2_25)

/-- **Failure for `k = 3`** (remove three adjacent pins): the first twelve losing lengths are
`[8, 14, 24, 32, 34, 46, 56, 66, 78, 88, 100, 112]`; the 4th is `32` rather than `13*3 - 5 = 34`,
so Flammenkamp's twelve-length law fails at `k = 3`. -/
theorem flammenkamp_fails_k3 :
    (∀ n, 3 ≤ n → n ≤ 112 →
      (G 3 n = 0 ↔ n ∈ [8, 14, 24, 32, 34, 46, 56, 66, 78, 88, 100, 112])) ∧
    (G 3 32 = 0 ∧ IsLosing 3 32 ∧ 32 ∉ flammenkampTwelve 3) ∧
    ¬ (∀ n, 3 ≤ n → n ≤ 69 * 3 - 19 → (G 3 n = 0 ↔ n ∈ flammenkampTwelve 3)) := by
  have h32not : 32 ∉ flammenkampTwelve 3 := by decide
  refine ⟨fun n h1 h2 => G_eq_zero_iff_k3 h1 h2,
    ⟨G_k3_32, (isLosing_iff_G_eq_zero (by omega)).mpr G_k3_32, h32not⟩, ?_⟩
  intro hall
  exact h32not ((hall 32 (by omega) (by omega)).mp G_k3_32)

/-! ## Section 5: Sharp Symbolic Run-Pattern Threshold `k ≥ 23` (and `k ≥ 28`) -/

/-- **Sharpness of the 175-run Symbolic Pattern on `[0, 70 * k)`**:
1. `symRuns70` has exactly `175` runs.
2. For every `k ≥ 23` (and in particular every `k ≥ 28`), `G k n` agrees with `symRuns70` on all
   of `[0, 70 * k)`.
3. At `k = 22`, the pattern fails at `n = 1539 = 70 * 22 - 1` (the run has value `18`; the
   exact value `G 22 1539 = 23` is the separate library theorem `G_k22_1539`), proving
   that `23` is the exact threshold of the 175-run pattern below `70 * k`. -/
theorem symRuns70_characterization_sharp :
    symRuns70.length = 175 ∧
    (∀ k, 23 ≤ k → ∀ n < 70 * k, ∀ u ∈ symRuns70,
      u.l.eval k ≤ n → n ≤ u.r.eval k → G k n = u.val) ∧
    (∃ u ∈ symRuns70, u.l.eval 22 ≤ 1539 ∧ 1539 ≤ u.r.eval 22 ∧ G 22 1539 ≠ u.val) := by
  refine ⟨symRuns70_length, fun k hk n hn u hu h1 h2 => G_eq_symRuns70 hk hn hu h1 h2, ?_⟩
  refine ⟨⟨⟨70, 19⟩, ⟨70, 1⟩, 18⟩, ?_, by decide, by decide, ?_⟩
  · change ⟨⟨70, 19⟩, ⟨70, 1⟩, 18⟩ ∈ symRuns70Blocks.flatten
    exact List.mem_flatten.mpr ⟨symRuns70B10, by simp [symRuns70Blocks], by decide⟩
  · rw [G_k22_1539]
    decide

/-! ## Section 6: Companion First-Occurrence Laws (`8` at `20*k - 5`, `16` at `40*k - 10`) -/

/-- **First-Occurrence Companion (Value 8)**: for every `k ≥ 3`, the least `n` with `G k n = 8`
is `20 * k - 5`. At `k = 2`, the law fails (`G 2 35 = 0 ≠ 8`, and the first `8` is at `69`). -/
theorem first_val_8_all_k_ge_3 {k : ℕ} (hk : 3 ≤ k) :
    G k (20 * k - 5) = 8 ∧ ∀ n < 20 * k - 5, G k n ≠ 8 := by
  by_cases h23 : 23 ≤ k
  · exact first_val_8_of_ge_23 h23
  · have hk_cases :
        k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨
        k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨
        k = 22 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact first_val_8_k3
    · exact first_val_8_k4
    · exact first_val_8_k5
    · exact first_val_8_k6
    · exact first_val_8_k7
    · exact first_val_8_k8
    · exact first_val_8_k9
    · exact first_val_8_k10
    · exact first_val_8_k11
    · exact first_val_8_k12
    · exact first_val_8_k13
    · exact first_val_8_k14
    · exact first_val_8_k15
    · exact first_val_8_k16
    · exact first_val_8_k17
    · exact first_val_8_k18
    · exact first_val_8_k19
    · exact first_val_8_k20
    · exact first_val_8_k21
    · exact first_val_8_k22

theorem first_val_8_fails_k2 :
    G 2 (20 * 2 - 5) ≠ 8 ∧ G 2 69 = 8 ∧ ∀ n < 69, G 2 n ≠ 8 := by
  refine ⟨?_, first_val_8_k2.1, first_val_8_k2.2⟩
  change G 2 35 ≠ 8
  rw [G_k2_35]
  decide

/-- **First-Occurrence Companion (Value 16)**: for every `k ≥ 5`, the least `n` with `G k n = 16`
is `40 * k - 10`. At `k = 3` and `k = 4`, the law fails. -/
theorem first_val_16_all_k_ge_5 {k : ℕ} (hk : 5 ≤ k) :
    G k (40 * k - 10) = 16 ∧ ∀ n < 40 * k - 10, G k n ≠ 16 := by
  by_cases h23 : 23 ≤ k
  · exact first_val_16_of_ge_23 h23
  · have hk_cases :
        k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨
        k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact first_val_16_k5
    · exact first_val_16_k6
    · exact first_val_16_k7
    · exact first_val_16_k8
    · exact first_val_16_k9
    · exact first_val_16_k10
    · exact first_val_16_k11
    · exact first_val_16_k12
    · exact first_val_16_k13
    · exact first_val_16_k14
    · exact first_val_16_k15
    · exact first_val_16_k16
    · exact first_val_16_k17
    · exact first_val_16_k18
    · exact first_val_16_k19
    · exact first_val_16_k20
    · exact first_val_16_k21
    · exact first_val_16_k22

theorem first_val_16_fails_k3_k4 :
    G 3 (40 * 3 - 10) ≠ 16 ∧ G 4 (40 * 4 - 10) ≠ 16 := by
  refine ⟨?_, ?_⟩
  · change G 3 110 ≠ 16; rw [G_k3_110]; decide
  · change G 4 150 ≠ 16; rw [G_k4_150]; decide

/-- Companion 16 also fails at `k = 2` (`G 2 70 = 1 ≠ 16`), completing the exact threshold
characterization of companion `16` (`40 * k - 10`) for all `k ≥ 2` in pure-kernel Lean 4. -/
theorem first_val_16_fails_k2 :
    G 2 (40 * 2 - 10) ≠ 16 := by
  change G 2 70 ≠ 16
  rw [G_k2_70]
  decide

theorem first_val_16_fails_k2_k3_k4 :
    G 2 (40 * 2 - 10) ≠ 16 ∧ G 3 (40 * 3 - 10) ≠ 16 ∧ G 4 (40 * 4 - 10) ≠ 16 :=
  ⟨first_val_16_fails_k2, first_val_16_fails_k3_k4.1, first_val_16_fails_k3_k4.2⟩

end OctalGameTwelve
