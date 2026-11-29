/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Range

@[expose] public section

namespace OctalGameTwelve

def mexAux (s : List ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => m
  | fuel + 1 => if m ∈ s then mexAux s (m + 1) fuel else m

def mex (s : List ℕ) : ℕ := mexAux s 0 (s.length + 1)

def G_aux (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if 0 < k ∧ k ≤ n then
      mex ((List.range (n - k + 1)).map fun a =>
        G_aux k fuel a ^^^ G_aux k fuel (n - k - a))
    else 0

def G (k n : ℕ) : ℕ := G_aux k (n + 1) n

inductive Move (k : ℕ) : List ℕ → List ℕ → Prop
  | split {pre suf : List ℕ} {n a : ℕ} (hn : k ≤ n) (ha : a ≤ n - k) :
      Move k (pre ++ n :: suf) (pre ++ a :: (n - k - a) :: suf)

def IsWinningPosAux (k : ℕ) : ℕ → List ℕ → Prop
  | 0, _ => False
  | fuel + 1, P => 0 < k ∧ ∃ Q, Move k P Q ∧ ¬ IsWinningPosAux k fuel Q

def IsWinningPos (k : ℕ) (P : List ℕ) : Prop :=
  IsWinningPosAux k (P.sum + 1) P

def IsLosingPos (k : ℕ) (P : List ℕ) : Prop :=
  ¬ IsWinningPos k P

def IsLosing (k n : ℕ) : Prop :=
  IsLosingPos k [n]

def xorSum (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | n :: rest => G k n ^^^ xorSum k rest

def flammenkampPairs : List (ℕ × ℕ) :=
  [(3, 1), (5, 1), (9, 3), (13, 5), (17, 5), (21, 7),
   (29, 9), (33, 11), (41, 11), (49, 13), (65, 19), (69, 19)]

def flammenkampTwelve (k : ℕ) : List ℕ :=
  flammenkampPairs.map fun p => p.1 * k - p.2

theorem isLosingPos_iff_xorSum_eq_zero {k : ℕ} (hk : 0 < k) (P : List ℕ) :
    IsLosingPos k P ↔ xorSum k P = 0 := by
  sorry

theorem isLosing_iff_G_eq_zero {k n : ℕ} (hk : 0 < k) :
    IsLosing k n ↔ G k n = 0 := by
  sorry

theorem flammenkampTwelve_strictlyIncreasing {k : ℕ} (hk : 2 ≤ k) :
    (flammenkampTwelve k).Pairwise (· < ·) := by
  sorry

theorem G_of_lt {k n : ℕ} (h : n < k) : G k n = 0 := by
  sorry

theorem G_eq_one_of_mem_Ico {k n : ℕ} (hk : 1 ≤ k) (hlo : k ≤ n) (hhi : n < 2 * k) :
    G k n = 1 := by
  sorry

theorem G_eq_two_of_mem_Ico {k n : ℕ} (hk : 2 ≤ k) (hlo : 2 * k ≤ n) (hhi : n < 3 * k - 1) :
    G k n = 2 := by
  sorry

theorem G_three_mul_sub_one {k : ℕ} (hk : 1 ≤ k) : G k (3 * k - 1) = 0 := by
  sorry

theorem first_losing_length_eq_three_mul_sub_one {k : ℕ} (hk : 2 ≤ k) :
    G k (3 * k - 1) = 0 ∧
    IsLosing k (3 * k - 1) ∧
    ∀ n, k ≤ n → n < 3 * k - 1 → G k n ≠ 0 ∧ ¬ IsLosing k n := by
  sorry

theorem flammenkamp_losing_below_70k_of_ge_6 {k n : ℕ} (hk : 6 ≤ k)
    (hlo : k ≤ n) (hhi : n < 70 * k) :
    G k n = 0 ↔ n ∈ flammenkampTwelve k := by
  sorry

theorem flammenkamp_twelve_losing_lengths {k n : ℕ} (hk : 4 ≤ k)
    (hlo : k ≤ n) (hhi : n ≤ 69 * k - 19) :
    G k n = 0 ↔ n ∈ flammenkampTwelve k := by
  sorry

theorem flammenkamp_twelve_losing_positions {k n : ℕ} (hk : 4 ≤ k)
    (hlo : k ≤ n) (hhi : n ≤ 69 * k - 19) :
    IsLosing k n ↔ n ∈ flammenkampTwelve k := by
  sorry

theorem flammenkamp_first_twelve_losing_list {k : ℕ} (hk : 4 ≤ k) :
    (List.range (69 * k - 18)).filter (fun n => decide (k ≤ n) && (G k n == 0)) =
      flammenkampTwelve k := by
  sorry

theorem thirteenth_losing_k4 :
    G 4 259 = 0 ∧ IsLosing 4 259 ∧ G 4 258 ≠ 0 ∧
    ∀ n, 4 ≤ n → n < 280 → (G 4 n = 0 ↔ n ∈ flammenkampTwelve 4 ++ [259]) := by
  sorry

theorem thirteenth_losing_k5 :
    G 5 328 = 0 ∧ IsLosing 5 328 ∧ G 5 327 ≠ 0 ∧
    ∀ n, 5 ≤ n → n < 350 → (G 5 n = 0 ↔ n ∈ flammenkampTwelve 5 ++ [328]) := by
  sorry

theorem k4_values_0_to_20 :
    (List.range 21).map (G 4) =
      [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 0, 4] := by
  sorry

theorem flammenkamp_fails_k2 :
    (∀ n, 2 ≤ n → n ≤ 63 →
      (G 2 n = 0 ↔ n ∈ [5, 9, 15, 21, 25, 29, 35, 39, 43, 55, 59, 63])) ∧
    (G 2 25 = 0 ∧ IsLosing 2 25 ∧ 25 ∉ flammenkampTwelve 2) ∧
    ¬ (∀ n, 2 ≤ n → n ≤ 69 * 2 - 19 → (G 2 n = 0 ↔ n ∈ flammenkampTwelve 2)) := by
  sorry

theorem flammenkamp_fails_k3 :
    (∀ n, 3 ≤ n → n ≤ 112 →
      (G 3 n = 0 ↔ n ∈ [8, 14, 24, 32, 34, 46, 56, 66, 78, 88, 100, 112])) ∧
    (G 3 32 = 0 ∧ IsLosing 3 32 ∧ 32 ∉ flammenkampTwelve 3) ∧
    ¬ (∀ n, 3 ≤ n → n ≤ 69 * 3 - 19 → (G 3 n = 0 ↔ n ∈ flammenkampTwelve 3)) := by
  sorry

theorem first_val_8_all_k_ge_3 {k : ℕ} (hk : 3 ≤ k) :
    G k (20 * k - 5) = 8 ∧ ∀ n < 20 * k - 5, G k n ≠ 8 := by
  sorry

theorem first_val_8_fails_k2 :
    G 2 (20 * 2 - 5) ≠ 8 ∧ G 2 69 = 8 ∧ ∀ n < 69, G 2 n ≠ 8 := by
  sorry

theorem first_val_16_all_k_ge_5 {k : ℕ} (hk : 5 ≤ k) :
    G k (40 * k - 10) = 16 ∧ ∀ n < 40 * k - 10, G k n ≠ 16 := by
  sorry

theorem first_val_16_fails_k3_k4 :
    G 3 (40 * 3 - 10) ≠ 16 ∧ G 4 (40 * 4 - 10) ≠ 16 := by
  sorry

end OctalGameTwelve
