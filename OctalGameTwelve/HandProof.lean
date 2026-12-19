/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OctalGameTwelve.Defs

import Mathlib.Tactic

/-!
# Elementary Hand Proof of the First Losing Length `3 * k - 1`

Proves directly from the mex recurrence defining `G k`, without run-table certificates:
1. `G k n = 0` for `n < k`.
2. `G k n = 1` for `k ≤ n < 2 * k` (every `k ≥ 1`).
3. `G k n = 2` for `2 * k ≤ n < 3 * k - 1` (every `k ≥ 2`).
4. `G k (3 * k - 1) = 0` for every `k ≥ 1`, and hence `3 * k - 1` is the exact first nontrivial
   losing length `n ≥ k` of `.0^(k-1)7` for every `k ≥ 2` (and `k ≥ 1`).
-/

@[expose] public section

namespace OctalGameTwelve

/-- For every `k ≥ 1` and `k ≤ n < 2 * k`, `G k n = 1`. -/
theorem G_eq_one_of_mem_Ico {k n : ℕ} (hk : 1 ≤ k) (hlo : k ≤ n) (hhi : n < 2 * k) :
    G k n = 1 := by
  rw [G_eq_iff hk hlo]
  refine ⟨?_, ?_⟩
  · intro w hw
    have hw0 : w = 0 := by omega
    subst hw0
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [G_of_lt (by omega : 0 < k), G_of_lt (by omega : n - k - 0 < k)]
    rfl
  · intro a ha
    rw [G_of_lt (by omega : a < k), G_of_lt (by omega : n - k - a < k)]
    decide

/-- For every `k ≥ 2` and `2 * k ≤ n < 3 * k - 1`, `G k n = 2`. -/
theorem G_eq_two_of_mem_Ico {k n : ℕ} (hk : 2 ≤ k) (hlo : 2 * k ≤ n) (hhi : n < 3 * k - 1) :
    G k n = 2 := by
  have hk1 : 0 < k := by omega
  have hkn : k ≤ n := by omega
  rw [G_eq_iff hk1 hkn]
  refine ⟨?_, ?_⟩
  · intro w hw
    have hcases : w = 0 ∨ w = 1 := by omega
    rcases hcases with rfl | rfl
    · refine ⟨k - 1, by omega, ?_⟩
      rw [G_of_lt (by omega : k - 1 < k), G_of_lt (by omega : n - k - (k - 1) < k)]
      rfl
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [G_of_lt (by omega : 0 < k),
        G_eq_one_of_mem_Ico (by omega) (by omega : k ≤ n - k - 0) (by omega : n - k - 0 < 2 * k)]
      rfl
  · intro a ha
    have hga : G k a = 0 ∨ G k a = 1 := by
      by_cases h1 : a < k
      · exact Or.inl (G_of_lt h1)
      · exact Or.inr (G_eq_one_of_mem_Ico (by omega) (by omega) (by omega))
    have hgb : G k (n - k - a) = 0 ∨ G k (n - k - a) = 1 := by
      by_cases h1 : n - k - a < k
      · exact Or.inl (G_of_lt h1)
      · exact Or.inr (G_eq_one_of_mem_Ico (by omega) (by omega) (by omega))
    rcases hga with h1 | h1 <;> rcases hgb with h2 | h2 <;>
      rw [h1, h2] <;> decide

/-- Exact hand proof: `3 * k - 1` is a losing length (`G k (3 * k - 1) = 0`) for every `k ≥ 1`. -/
theorem G_three_mul_sub_one {k : ℕ} (hk : 1 ≤ k) : G k (3 * k - 1) = 0 := by
  rw [G_eq_zero_iff hk (by omega : k ≤ 3 * k - 1)]
  intro a ha
  by_cases h1 : a < k
  · rw [G_of_lt h1,
      G_eq_one_of_mem_Ico hk (by omega : k ≤ 3 * k - 1 - k - a)
        (by omega : 3 * k - 1 - k - a < 2 * k)]
    decide
  · rw [G_eq_one_of_mem_Ico hk (by omega : k ≤ a) (by omega : a < 2 * k),
      G_of_lt (by omega : 3 * k - 1 - k - a < k)]
    decide

/-- For every `k ≥ 2`, `3 * k - 1` is the exact first nontrivial losing length `n ≥ k`
of `.0^(k-1)7` (both in terms of `G k n = 0` and normal-play `IsLosing k n`). -/
theorem first_losing_length_eq_three_mul_sub_one {k : ℕ} (hk : 2 ≤ k) :
    G k (3 * k - 1) = 0 ∧
    IsLosing k (3 * k - 1) ∧
    ∀ n, k ≤ n → n < 3 * k - 1 → G k n ≠ 0 ∧ ¬ IsLosing k n := by
  have hk1 : 0 < k := by omega
  have h0 : G k (3 * k - 1) = 0 := G_three_mul_sub_one (by omega)
  refine ⟨h0, (isLosing_iff_G_eq_zero hk1).mpr h0, fun n hlo hhi => ?_⟩
  have hne : G k n ≠ 0 := by
    by_cases h2k : n < 2 * k
    · rw [G_eq_one_of_mem_Ico (by omega) hlo h2k]; decide
    · rw [G_eq_two_of_mem_Ico hk (by omega) hhi]; decide
  exact ⟨hne, by rwa [isLosing_iff_G_eq_zero hk1]⟩

end OctalGameTwelve
