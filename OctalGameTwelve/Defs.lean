/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Range

import Mathlib.Tactic

/-!
# Core Definitions for the Octal Game `.0^(k-1)7` (Remove `k` Adjacent Pins)

Formalizes the remove-`k`-pins impartial game (octal code `.0^(k-1)7`):
1. Minimum excluded value `mex` on finite lists with its exact specification `mex_eq_iff`.
2. The Sprague–Grundy function `G (k n : ℕ) : ℕ`, defined by well-founded recursion on `n`:
   - `G k n = 0` for `n < k` (or `k = 0`),
   - `G k n = mex { G k a ^^^ G k (n - k - a) | 0 ≤ a ≤ n - k }` for `0 < k ≤ n`.
3. Normal-play impartial game rules (`Move`, `IsWinningPos`, `IsLosingPos`, `IsLosing`) on
   multi-row positions `List ℕ`, and the complete Sprague–Grundy theorem
   `isLosingPos_iff_xorSum_eq_zero` yielding `isLosing_iff_G_eq_zero : IsLosing k n ↔ G k n = 0`.
4. Flammenkamp's twelve losing-length forms `flammenkampPairs` and `flammenkampTwelve k`.
-/

@[expose] public section

namespace OctalGameTwelve

/-! ## Section 1: Minimum Excluded Value (`mex`) -/

/-- Fuelled linear search for the least natural number `≥ m` not belonging to `s`. -/
def mexAux (s : List ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => m
  | fuel + 1 => if m ∈ s then mexAux s (m + 1) fuel else m

/-- Minimum excluded natural number (`mex`) of a finite list `s`. -/
def mex (s : List ℕ) : ℕ := mexAux s 0 (s.length + 1)

theorem mexAux_ge (s : List ℕ) (m fuel : ℕ) : m ≤ mexAux s m fuel := by
  induction fuel generalizing m with
  | zero => simp [mexAux]
  | succ f ih =>
    simp only [mexAux]
    split_ifs
    · exact Nat.le_trans (Nat.le_succ m) (ih (m + 1))
    · exact le_rfl

theorem mexAux_le (s : List ℕ) (m fuel : ℕ) : mexAux s m fuel ≤ m + fuel := by
  induction fuel generalizing m with
  | zero => simp [mexAux]
  | succ f ih =>
    simp only [mexAux]
    split_ifs
    · have h := ih (m + 1); omega
    · omega

theorem lt_mexAux_mem (s : List ℕ) (m fuel : ℕ) :
    ∀ w, m ≤ w → w < mexAux s m fuel → w ∈ s := by
  induction fuel generalizing m with
  | zero =>
    intro w hmw hlt
    simp only [mexAux] at hlt
    omega
  | succ f ih =>
    intro w hmw hlt
    simp only [mexAux] at hlt
    split_ifs at hlt with hm
    · by_cases hwm : w = m
      · rwa [hwm]
      · exact ih (m + 1) w (by omega) hlt
    · omega

theorem mexAux_not_mem_or_eq (s : List ℕ) (m fuel : ℕ) :
    mexAux s m fuel ∉ s ∨ mexAux s m fuel = m + fuel := by
  induction fuel generalizing m with
  | zero => right; simp [mexAux]
  | succ f ih =>
    simp only [mexAux]
    split_ifs with hm
    · rcases ih (m + 1) with hnot | heq
      · exact Or.inl hnot
      · exact Or.inr (by omega)
    · exact Or.inl hm

theorem lt_mex_mem (s : List ℕ) {w : ℕ} (hw : w < mex s) : w ∈ s :=
  lt_mexAux_mem s 0 (s.length + 1) w (Nat.zero_le w) hw

theorem mex_not_mem (s : List ℕ) : mex s ∉ s := by
  rcases mexAux_not_mem_or_eq s 0 (s.length + 1) with hnot | heq
  · exact hnot
  · exfalso
    have hall : ∀ w < s.length + 1, w ∈ s := fun w hw =>
      lt_mexAux_mem s 0 (s.length + 1) w (Nat.zero_le w) (by omega)
    have hsub : Finset.range (s.length + 1) ⊆ s.toFinset := by
      intro w hw
      exact List.mem_toFinset.mpr (hall w (Finset.mem_range.mp hw))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    have hle : s.toFinset.card ≤ s.length := List.toFinset_card_le s
    omega

theorem mex_eq_iff (s : List ℕ) (v : ℕ) :
    mex s = v ↔ (∀ w < v, w ∈ s) ∧ v ∉ s := by
  constructor
  · rintro rfl
    exact ⟨fun w hw => lt_mex_mem s hw, mex_not_mem s⟩
  · rintro ⟨hlow, hnot⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mex_not_mem s (hlow (mex s) hlt)
    · exact hnot (lt_mex_mem s hgt)

/-! ## Section 2: Sprague–Grundy Function `G k n` of `.0^(k-1)7` -/

/-- Fuelled Sprague–Grundy recurrence for `.0^(k-1)7` (structural recursion on `fuel`). -/
def G_aux (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if 0 < k ∧ k ≤ n then
      mex ((List.range (n - k + 1)).map fun a =>
        G_aux k fuel a ^^^ G_aux k fuel (n - k - a))
    else 0

/-- Sprague–Grundy (nim) value `G k n` of a single row of `n` pins in the octal game `.0^(k-1)7`
(each move removes `k` adjacent pins, leaving two rows of lengths `a` and `n - k - a`). -/
def G (k n : ℕ) : ℕ := G_aux k (n + 1) n

theorem G_aux_eq_of_lt (k : ℕ) :
    ∀ n fuel₁ fuel₂, n < fuel₁ → n < fuel₂ → G_aux k fuel₁ n = G_aux k fuel₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro fuel₁ fuel₂ h1 h2
    rcases fuel₁ with _ | f₁
    · omega
    rcases fuel₂ with _ | f₂
    · omega
    simp only [G_aux]
    split_ifs with hkn
    · congr 1
      apply List.map_congr_left
      intro a ha
      have ha_le : a ≤ n - k := by have := List.mem_range.mp ha; omega
      have ha_lt : a < n := by omega
      have hb_lt : n - k - a < n := by omega
      rw [ih a ha_lt f₁ f₂ (by omega) (by omega),
          ih (n - k - a) hb_lt f₁ f₂ (by omega) (by omega)]
    · rfl

theorem G_zero_k (n : ℕ) : G 0 n = 0 := by
  simp [G, G_aux]

theorem G_of_lt {k n : ℕ} (h : n < k) : G k n = 0 := by
  have hnot : ¬ (0 < k ∧ k ≤ n) := by omega
  simp [G, G_aux, hnot]

theorem G_eq_mex {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    G k n = mex ((List.range (n - k + 1)).map fun a => G k a ^^^ G k (n - k - a)) := by
  have hstep : G k n = mex ((List.range (n - k + 1)).map fun a =>
      G_aux k n a ^^^ G_aux k n (n - k - a)) := by
    unfold G
    simp only [G_aux, hk, hn, and_self, ↓reduceIte]
  rw [hstep]
  congr 1
  apply List.map_congr_left
  intro a ha
  have ha_le : a ≤ n - k := by have := List.mem_range.mp ha; omega
  unfold G
  rw [G_aux_eq_of_lt k a n (a + 1) (by omega) (by omega),
      G_aux_eq_of_lt k (n - k - a) n (n - k - a + 1) (by omega) (by omega)]

theorem G_eq_iff {k n v : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    G k n = v ↔
      (∀ w < v, ∃ a ≤ n - k, G k a ^^^ G k (n - k - a) = w) ∧
      (∀ a ≤ n - k, G k a ^^^ G k (n - k - a) ≠ v) := by
  rw [G_eq_mex hk hn, mex_eq_iff]
  constructor
  · rintro ⟨hlow, hnot⟩
    refine ⟨fun w hw => ?_, fun a ha heq => ?_⟩
    · rcases List.mem_map.mp (hlow w hw) with ⟨a, ha, hxor⟩
      exact ⟨a, by have := List.mem_range.mp ha; omega, hxor⟩
    · exact hnot (List.mem_map.mpr ⟨a, List.mem_range.mpr (by omega), heq⟩)
  · rintro ⟨hlow, hnot⟩
    refine ⟨fun w hw => ?_, fun hmem => ?_⟩
    · rcases hlow w hw with ⟨a, ha, hxor⟩
      exact List.mem_map.mpr ⟨a, List.mem_range.mpr (by omega), hxor⟩
    · rcases List.mem_map.mp hmem with ⟨a, ha, hxor⟩
      exact hnot a (by have := List.mem_range.mp ha; omega) hxor

theorem nat_xor_eq_zero_iff (a b : ℕ) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hi : (a ^^^ b).testBit i = (0 : ℕ).testBit i := congrArg (fun x => x.testBit i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at hi
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  · rintro rfl
    exact Nat.xor_self a

theorem G_eq_zero_iff {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    G k n = 0 ↔ ∀ a ≤ n - k, G k a ≠ G k (n - k - a) := by
  rw [G_eq_iff hk hn]
  constructor
  · rintro ⟨_, hnot⟩ a ha heq
    exact hnot a ha (by rw [heq, Nat.xor_self])
  · intro h
    refine ⟨fun w hw => by omega, fun a ha heq => ?_⟩
    exact h a ha ((nat_xor_eq_zero_iff _ _).mp heq)

/-! ## Section 3: Normal-Play Multi-Row Game Semantics and Sprague–Grundy Theorem -/

/-- One legal move in the remove-`k`-pins game `.0^(k-1)7` on a list of row lengths:
choose a row of length `n ≥ k` and remove `k` adjacent pins leaving `a` pins to the left and
`n - k - a` pins to the right. -/
inductive Move (k : ℕ) : List ℕ → List ℕ → Prop
  | split {pre suf : List ℕ} {n a : ℕ} (hn : k ≤ n) (ha : a ≤ n - k) :
      Move k (pre ++ n :: suf) (pre ++ a :: (n - k - a) :: suf)

theorem Move.sum_lt {k : ℕ} {P Q : List ℕ} (hk : 0 < k) (h : Move k P Q) :
    Q.sum < P.sum := by
  cases h with
  | split hn ha =>
    simp only [List.sum_append, List.sum_cons]
    omega

/-- Auxiliary fuel-indexed definition of normal-play winning positions. -/
def IsWinningPosAux (k : ℕ) : ℕ → List ℕ → Prop
  | 0, _ => False
  | fuel + 1, P => 0 < k ∧ ∃ Q, Move k P Q ∧ ¬ IsWinningPosAux k fuel Q

/-- Normal-play winning position (N-position): the player to move has a move to a losing position. -/
def IsWinningPos (k : ℕ) (P : List ℕ) : Prop :=
  IsWinningPosAux k (P.sum + 1) P

/-- Normal-play losing position (P-position): every legal move leads to a winning position. -/
def IsLosingPos (k : ℕ) (P : List ℕ) : Prop :=
  ¬ IsWinningPos k P

/-- Single-row losing length: starting from one row of `n` pins, the player to move loses. -/
def IsLosing (k n : ℕ) : Prop :=
  IsLosingPos k [n]

theorem isWinningPosAux_iff_of_lt (k : ℕ) :
    ∀ m (P : List ℕ), P.sum = m → ∀ fuel₁ fuel₂, m < fuel₁ → m < fuel₂ →
      (IsWinningPosAux k fuel₁ P ↔ IsWinningPosAux k fuel₂ P) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro P hP fuel₁ fuel₂ h1 h2
    rcases fuel₁ with _ | f₁
    · omega
    rcases fuel₂ with _ | f₂
    · omega
    simp only [IsWinningPosAux]
    constructor
    · rintro ⟨hk, Q, hmove, hnot⟩
      refine ⟨hk, Q, hmove, fun h => hnot ?_⟩
      have hlt : Q.sum < m := hP ▸ Move.sum_lt hk hmove
      exact (ih Q.sum hlt Q rfl f₁ f₂ (by omega) (by omega)).mpr h
    · rintro ⟨hk, Q, hmove, hnot⟩
      refine ⟨hk, Q, hmove, fun h => hnot ?_⟩
      have hlt : Q.sum < m := hP ▸ Move.sum_lt hk hmove
      exact (ih Q.sum hlt Q rfl f₁ f₂ (by omega) (by omega)).mp h

theorem isWinningPos_iff {k : ℕ} (hk : 0 < k) (P : List ℕ) :
    IsWinningPos k P ↔ ∃ Q, Move k P Q ∧ IsLosingPos k Q := by
  unfold IsWinningPos IsLosingPos
  simp only [IsWinningPosAux, hk, true_and]
  constructor
  · rintro ⟨Q, hmove, hnot⟩
    refine ⟨Q, hmove, fun h => hnot ?_⟩
    have hlt := Move.sum_lt hk hmove
    exact (isWinningPosAux_iff_of_lt k Q.sum Q rfl P.sum (Q.sum + 1) hlt (by omega)).mpr h
  · rintro ⟨Q, hmove, hnot⟩
    refine ⟨Q, hmove, fun h => hnot ?_⟩
    have hlt := Move.sum_lt hk hmove
    exact (isWinningPosAux_iff_of_lt k Q.sum Q rfl P.sum (Q.sum + 1) hlt (by omega)).mp h

theorem isLosingPos_iff {k : ℕ} (hk : 0 < k) (P : List ℕ) :
    IsLosingPos k P ↔ ∀ Q, Move k P Q → IsWinningPos k Q := by
  unfold IsLosingPos
  rw [isWinningPos_iff hk]
  simp only [IsLosingPos, not_exists, not_and, not_not]

/-- Nim-sum (bitwise XOR) of the Grundy values of all rows in a position. -/
def xorSum (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | n :: rest => G k n ^^^ xorSum k rest

theorem xorSum_append (k : ℕ) (P Q : List ℕ) :
    xorSum k (P ++ Q) = xorSum k P ^^^ xorSum k Q := by
  induction P with
  | nil => simp [xorSum]
  | cons x xs ih => simp [xorSum, ih, Nat.xor_assoc]

theorem xorSum_move {k : ℕ} {pre suf : List ℕ} {n a : ℕ} :
    xorSum k (pre ++ a :: (n - k - a) :: suf) =
      xorSum k (pre ++ n :: suf) ^^^ G k n ^^^ (G k a ^^^ G k (n - k - a)) := by
  simp only [xorSum_append, xorSum]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases (xorSum k pre).testBit i <;> cases (xorSum k suf).testBit i <;>
    cases (G k n).testBit i <;> cases (G k a).testBit i <;>
    cases (G k (n - k - a)).testBit i <;> rfl

/-- If `x > 0` and bit `Nat.log2 x` of `y` is set, then `y ^^^ x < y`. -/
theorem xor_lt_of_testBit_log2 {x y : ℕ} (hx : x ≠ 0) (hy : y.testBit (Nat.log2 x) = true) :
    y ^^^ x < y := by
  have hlog : x < 2 ^ (Nat.log2 x + 1) := (Nat.log2_lt hx).mp (Nat.lt_succ_self _)
  have hge : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le hx
  set b := Nat.log2 x
  have hxb : x.testBit b = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : x / 2 ^ b = 1 := by
      have h1 : 1 ≤ x / 2 ^ b := Nat.div_pos hge (Nat.pos_of_ne_zero (by positivity))
      have h2 : x / 2 ^ b < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        simpa [pow_succ, mul_comm] using hlog
      omega
    simp [hdiv]
  have hxhi : ∀ j > b, x.testBit j = false := by
    intro j hj
    apply Nat.testBit_lt_two_pow
    have hpow : 2 ^ (b + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    omega
  -- Compare `y ^^^ x` and `y` via their values modulo `2^b` and above `2^b`.
  have hsplit : ∀ z : ℕ, z = z % 2 ^ b + (z / 2 ^ b % 2) * 2 ^ b + (z / 2 ^ (b + 1)) * 2 ^ (b + 1) := by
    intro z
    have h1 := Nat.mod_add_div z (2 ^ b)
    have h2 := Nat.mod_add_div (z / 2 ^ b) 2
    have h3 : z / 2 ^ (b + 1) = (z / 2 ^ b) / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [h3]
    calc z = z % 2 ^ b + 2 ^ b * (z / 2 ^ b) := h1.symm
      _ = z % 2 ^ b + 2 ^ b * (z / 2 ^ b % 2 + 2 * (z / 2 ^ b / 2)) :=
        congrArg (fun t => z % 2 ^ b + 2 ^ b * t) h2.symm
      _ = z % 2 ^ b + (z / 2 ^ b % 2) * 2 ^ b + (z / 2 ^ b / 2) * 2 ^ (b + 1) := by
        rw [pow_succ]; ring
  have hhi_eq : (y ^^^ x) / 2 ^ (b + 1) = y / 2 ^ (b + 1) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor,
      hxhi (i + (b + 1)) (by omega), Bool.xor_false]
  have hy_bit : y / 2 ^ b % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hy
    simpa using hy
  have hyx_bit : (y ^^^ x) / 2 ^ b % 2 = 0 := by
    have htb : (y ^^^ x).testBit b = false := by
      rw [Nat.testBit_xor, hy, hxb]; rfl
    rw [Nat.testBit_eq_decide_div_mod_eq] at htb
    have hmod := Nat.mod_lt ((y ^^^ x) / 2 ^ b) (by norm_num : 0 < 2)
    have hne : (y ^^^ x) / 2 ^ b % 2 ≠ 1 := by simpa using htb
    omega
  have hmod_lt : (y ^^^ x) % 2 ^ b < 2 ^ b := Nat.mod_lt _ (by positivity)
  have hyx_eq := hsplit (y ^^^ x)
  have hy_eq := hsplit y
  rw [hyx_bit, hhi_eq] at hyx_eq
  rw [hy_bit] at hy_eq
  omega

/-- If bit `b` of `xorSum k P` is set, some row in `P` has bit `b` set in its Grundy value. -/
theorem exists_split_testBit_xorSum {k b : ℕ} : ∀ P : List ℕ,
    (xorSum k P).testBit b = true →
    ∃ pre n suf, P = pre ++ n :: suf ∧ (G k n).testBit b = true := by
  intro P
  induction P with
  | nil => simp [xorSum]
  | cons x xs ih =>
    intro h
    simp only [xorSum, Nat.testBit_xor] at h
    by_cases hx : (G k x).testBit b = true
    · exact ⟨[], x, xs, rfl, hx⟩
    · have hx' : (G k x).testBit b = false := Bool.eq_false_iff.mpr hx
      rw [hx', Bool.false_xor] at h
      rcases ih h with ⟨pre, n, suf, hxs, hn⟩
      exact ⟨x :: pre, n, suf, by simp [hxs], hn⟩

/-- **Sprague–Grundy Theorem for `.0^(k-1)7`**: a multi-row position `P` is a normal-play losing
position if and only if the bitwise XOR of the Grundy values of its rows is `0`. -/
theorem isLosingPos_iff_xorSum_eq_zero {k : ℕ} (hk : 0 < k) (P : List ℕ) :
    IsLosingPos k P ↔ xorSum k P = 0 := by
  induction hm : P.sum using Nat.strong_induction_on generalizing P with
  | h m ih =>
    rw [isLosingPos_iff hk]
    constructor
    · intro hlose
      by_contra hne
      set x := xorSum k P
      have hxb : x.testBit (Nat.log2 x) = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hge : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le hne
        have hlt : x < 2 ^ (Nat.log2 x + 1) := (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
        have hdiv : x / 2 ^ Nat.log2 x = 1 := by
          have h1 : 1 ≤ x / 2 ^ Nat.log2 x := Nat.div_pos hge (by positivity)
          have h2 : x / 2 ^ Nat.log2 x < 2 := by
            rw [Nat.div_lt_iff_lt_mul (by positivity)]
            simpa [pow_succ, mul_comm] using hlt
          omega
        simp [hdiv]
      rcases exists_split_testBit_xorSum P hxb with ⟨pre, n, suf, rfl, hgn⟩
      have hlt : G k n ^^^ x < G k n := xor_lt_of_testBit_log2 hne hgn
      have hn_ge : k ≤ n := by
        by_contra hlt_k
        have h0 : G k n = 0 := G_of_lt (by omega)
        omega
      have hach := ((G_eq_iff hk hn_ge).mp rfl).1 (G k n ^^^ x) hlt
      rcases hach with ⟨a, ha, ha_xor⟩
      set Q := pre ++ a :: (n - k - a) :: suf
      have hmove : Move k (pre ++ n :: suf) Q := Move.split hn_ge ha
      have hsum : Q.sum < m := hm ▸ Move.sum_lt hk hmove
      have hxorQ : xorSum k Q = 0 := by
        rw [xorSum_move, ha_xor]
        change x ^^^ G k n ^^^ (G k n ^^^ x) = 0
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_xor, Nat.zero_testBit]
        cases x.testBit i <;> cases (G k n).testBit i <;> rfl
      have hQlose : IsLosingPos k Q := (ih Q.sum hsum Q rfl).mpr hxorQ
      exact hQlose (hlose Q hmove)
    · intro hzero Q hmove
      have hsum : Q.sum < m := hm ▸ Move.sum_lt hk hmove
      by_contra hnotwin
      have hQlose : IsLosingPos k Q := hnotwin
      have hQzero : xorSum k Q = 0 := (ih Q.sum hsum Q rfl).mp hQlose
      cases hmove with
      | @split pre suf n a hn ha =>
        rw [xorSum_move, hzero, Nat.zero_xor] at hQzero
        have hneq := ((G_eq_iff hk hn).mp rfl).2 a ha
        exact hneq ((nat_xor_eq_zero_iff _ _).mp hQzero).symm

/-- For a single row of `n` pins (`k > 0`), normal-play loss is equivalent to `G k n = 0`. -/
theorem isLosing_iff_G_eq_zero {k n : ℕ} (hk : 0 < k) :
    IsLosing k n ↔ G k n = 0 := by
  unfold IsLosing
  rw [isLosingPos_iff_xorSum_eq_zero hk]
  simp [xorSum]

/-! ## Section 4: Flammenkamp's Twelve Losing-Length Formulas -/

/-- The twelve `(α, β)` coefficient pairs conjectured by Achim Flammenkamp. -/
def flammenkampPairs : List (ℕ × ℕ) :=
  [(3, 1), (5, 1), (9, 3), (13, 5), (17, 5), (21, 7),
   (29, 9), (33, 11), (41, 11), (49, 13), (65, 19), (69, 19)]

/-- Flammenkamp's twelve losing lengths `α * k - β` for parameter `k`. -/
def flammenkampTwelve (k : ℕ) : List ℕ :=
  flammenkampPairs.map fun p => p.1 * k - p.2

theorem flammenkampTwelve_length (k : ℕ) : (flammenkampTwelve k).length = 12 := rfl

theorem flammenkampTwelve_eq (k : ℕ) :
    flammenkampTwelve k =
      [3 * k - 1, 5 * k - 1, 9 * k - 3, 13 * k - 5, 17 * k - 5, 21 * k - 7,
       29 * k - 9, 33 * k - 11, 41 * k - 11, 49 * k - 13, 65 * k - 19, 69 * k - 19] := rfl

theorem flammenkampTwelve_strictlyIncreasing {k : ℕ} (hk : 2 ≤ k) :
    (flammenkampTwelve k).Pairwise (· < ·) := by
  rw [flammenkampTwelve_eq]
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
  repeat' constructor <;> omega

theorem flammenkampTwelve_bounds {k n : ℕ} (hk : 2 ≤ k) (hn : n ∈ flammenkampTwelve k) :
    k ≤ n ∧ n ≤ 69 * k - 19 := by
  rw [flammenkampTwelve_eq] at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end OctalGameTwelve
