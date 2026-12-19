/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OctalGameTwelve.Defs

import Mathlib.Tactic

/-!
# Reflected Pure-Kernel Run-Table Verifiers (Concrete and Symbolic)

Provides a unified pure-kernel reflection engine, using only Lean's standard axioms, for verifying run-length tables of
`G k n` for the octal game `.0^(k-1)7`:
1. `runs_sound`: abstract soundness theorem (strong induction on `n`) showing that any run-table
   partition of `[0, limit)` satisfying the base, lower-bound Minkowski covering, and upper-bound
   Minkowski disjointness conditions equals `G k n` everywhere on `[0, limit)`.
2. Fast pure-kernel helpers: straight-line 5-bit `xor5` (using only GMP-primitive `Nat` operations)
   and fixed-depth binary trees `BTree` for `O(1)` run lookup (depth 8, up to 256 runs) and
   value-bucket lookup (depth 5, values `< 32`).
3. Concrete verifier `checkConcreteCert` + soundness `checkConcreteCert_sound`, plus zero-set,
   first-occurrence, and point-evaluation extractors.
4. Symbolic verifier `checkSymCert` over affine forms `a * k - c` valid for all `k ≥ k0`, plus
   soundness `checkSymCert_sound`, zero-set extractor `sym_zero_iff`, and first-occurrence
   extractor `sym_first_val`.
-/

@[expose] public section

namespace OctalGameTwelve

/-! ## Section 1: Concrete Run Structure and Abstract Soundness Theorem -/

/-- A concrete inclusive run `[l, r]` of constant Sprague–Grundy value `val`. -/
structure CRun where
  l : ℕ
  r : ℕ
  val : ℕ
  deriving DecidableEq, Repr

/-- **Abstract Run-Table Soundness Theorem**: if a list `runs` of inclusive runs `[l, r]`
partitions `[0, limit)`, assigns `0` below `k`, covers every `w < val` by a Minkowski sum of two
earlier runs, and has every same-value Minkowski sum disjoint from runs of that value, then
`G k n = u.val` for every `n < limit` and every run `u ∈ runs` containing `n`. -/
theorem runs_sound {k limit : ℕ} (hk : 0 < k) (runs : List CRun)
    (hvalid : ∀ u ∈ runs, u.l ≤ u.r)
    (hcover : ∀ n < limit, ∃ u ∈ runs, u.l ≤ n ∧ n ≤ u.r)
    (hbase : ∀ u ∈ runs, ∀ n, u.l ≤ n → n ≤ u.r → n < k → u.val = 0)
    (hlow : ∀ u ∈ runs, ∀ w < u.val, ∀ n, u.l ≤ n → n ≤ u.r → k ≤ n →
      ∃ u1 ∈ runs, ∃ u2 ∈ runs,
        u1.val ^^^ u2.val = w ∧ u1.l + u2.l + k ≤ n ∧ n ≤ u1.r + u2.r + k)
    (hup : ∀ u1 ∈ runs, ∀ u2 ∈ runs, ∀ u ∈ runs,
      u1.val ^^^ u2.val = u.val →
        u1.r + u2.r + k < u.l ∨ u.r < u1.l + u2.l + k) :
    ∀ n < limit, ∀ u ∈ runs, u.l ≤ n → n ≤ u.r → G k n = u.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hlt u hu hlo hhi
    by_cases hnk : n < k
    · rw [G_of_lt hnk, hbase u hu n hlo hhi hnk]
    · have hkn : k ≤ n := by omega
      rw [G_eq_iff hk hkn]
      refine ⟨?_, ?_⟩
      · intro w hw
        rcases hlow u hu w hw n hlo hhi hkn with ⟨u1, hu1, u2, hu2, hxor, hsum_lo, hsum_hi⟩
        have hv1 := hvalid u1 hu1
        have hv2 := hvalid u2 hu2
        let a := min u1.r (n - k - u2.l)
        have ha_le : a ≤ n - k := by omega
        have ha_lo : u1.l ≤ a := by omega
        have ha_hi : a ≤ u1.r := by omega
        have hb_lo : u2.l ≤ n - k - a := by omega
        have hb_hi : n - k - a ≤ u2.r := by omega
        have ha_lt : a < n := by omega
        have hb_lt : n - k - a < n := by omega
        have hga : G k a = u1.val := ih a ha_lt (by omega) u1 hu1 ha_lo ha_hi
        have hgb : G k (n - k - a) = u2.val :=
          ih (n - k - a) hb_lt (by omega) u2 hu2 hb_lo hb_hi
        exact ⟨a, ha_le, by rw [hga, hgb, hxor]⟩
      · intro a ha heq
        have ha_lt : a < n := by omega
        have hb_lt : n - k - a < n := by omega
        rcases hcover a (by omega) with ⟨u1, hu1, ha1, ha2⟩
        rcases hcover (n - k - a) (by omega) with ⟨u2, hu2, hb1, hb2⟩
        have hga : G k a = u1.val := ih a ha_lt (by omega) u1 hu1 ha1 ha2
        have hgb : G k (n - k - a) = u2.val :=
          ih (n - k - a) hb_lt (by omega) u2 hu2 hb1 hb2
        rw [hga, hgb] at heq
        rcases hup u1 hu1 u2 hu2 u hu heq with hleft | hright
        · omega
        · omega

/-! ## Section 2: Fast Straight-Line 5-Bit XOR (`xor5`) and Fixed-Depth Binary Trees (`BTree`) -/

/-- Single-bit XOR of parity bits of `a` and `b`, using only GMP-primitive `Nat` ops. -/
def xorBit (a b : ℕ) : ℕ :=
  if a % 2 == b % 2 then 0 else 1

/-- Straight-line 5-bit XOR for numbers `< 32`. -/
def xor5 (a b : ℕ) : ℕ :=
  xorBit a b +
  2 * xorBit (a / 2) (b / 2) +
  4 * xorBit (a / 4) (b / 4) +
  8 * xorBit (a / 8) (b / 8) +
  16 * xorBit (a / 16) (b / 16)

theorem xorBit_le_one (a b : ℕ) : xorBit a b ≤ 1 := by
  unfold xorBit
  split_ifs <;> omega

theorem xor5_lt_32 (a b : ℕ) : xor5 a b < 32 := by
  unfold xor5
  have h0 := xorBit_le_one a b
  have h1 := xorBit_le_one (a / 2) (b / 2)
  have h2 := xorBit_le_one (a / 4) (b / 4)
  have h3 := xorBit_le_one (a / 8) (b / 8)
  have h4 := xorBit_le_one (a / 16) (b / 16)
  omega

theorem xorBit_eq_testBit (a b k : ℕ) :
    (xorBit (a / 2 ^ k) (b / 2 ^ k) == 1) = (a.testBit k ^^ b.testBit k) := by
  unfold xorBit
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have ha : a / 2 ^ k % 2 = 0 ∨ a / 2 ^ k % 2 = 1 := by omega
  have hb : b / 2 ^ k % 2 = 0 ∨ b / 2 ^ k % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

theorem xor5_eq_xor {a b : ℕ} (ha : a < 32) (hb : b < 32) : xor5 a b = a ^^^ b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : i < 5
  · have h0 := xorBit_le_one a b
    have h1 := xorBit_le_one (a / 2) (b / 2)
    have h2 := xorBit_le_one (a / 4) (b / 4)
    have h3 := xorBit_le_one (a / 8) (b / 8)
    have h4 := xorBit_le_one (a / 16) (b / 16)
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · rw [← xorBit_eq_testBit a b 0, Nat.testBit_eq_decide_div_mod_eq]
      simp only [pow_zero, Nat.div_one, xor5]
      have : (xorBit a b + 2 * xorBit (a / 2) (b / 2) + 4 * xorBit (a / 4) (b / 4) +
          8 * xorBit (a / 8) (b / 8) + 16 * xorBit (a / 16) (b / 16)) % 2 = xorBit a b := by omega
      rw [this]; rfl
    · rw [← xorBit_eq_testBit a b 1, Nat.testBit_eq_decide_div_mod_eq]
      simp only [pow_one, xor5]
      have : (xorBit a b + 2 * xorBit (a / 2) (b / 2) + 4 * xorBit (a / 4) (b / 4) +
          8 * xorBit (a / 8) (b / 8) + 16 * xorBit (a / 16) (b / 16)) / 2 % 2 =
          xorBit (a / 2) (b / 2) := by omega
      rw [this]; rfl
    · rw [← xorBit_eq_testBit a b 2, Nat.testBit_eq_decide_div_mod_eq]
      simp only [show (2 : ℕ) ^ 2 = 4 by rfl, xor5]
      have : (xorBit a b + 2 * xorBit (a / 2) (b / 2) + 4 * xorBit (a / 4) (b / 4) +
          8 * xorBit (a / 8) (b / 8) + 16 * xorBit (a / 16) (b / 16)) / 4 % 2 =
          xorBit (a / 4) (b / 4) := by omega
      rw [this]; rfl
    · rw [← xorBit_eq_testBit a b 3, Nat.testBit_eq_decide_div_mod_eq]
      simp only [show (2 : ℕ) ^ 3 = 8 by rfl, xor5]
      have : (xorBit a b + 2 * xorBit (a / 2) (b / 2) + 4 * xorBit (a / 4) (b / 4) +
          8 * xorBit (a / 8) (b / 8) + 16 * xorBit (a / 16) (b / 16)) / 8 % 2 =
          xorBit (a / 8) (b / 8) := by omega
      rw [this]; rfl
    · rw [← xorBit_eq_testBit a b 4, Nat.testBit_eq_decide_div_mod_eq]
      simp only [show (2 : ℕ) ^ 4 = 16 by rfl, xor5]
      have : (xorBit a b + 2 * xorBit (a / 2) (b / 2) + 4 * xorBit (a / 4) (b / 4) +
          8 * xorBit (a / 8) (b / 8) + 16 * xorBit (a / 16) (b / 16)) / 16 % 2 =
          xorBit (a / 16) (b / 16) := by omega
      rw [this]; rfl
  · have hpow : 32 ≤ 2 ^ i := by
      have : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    rw [Nat.testBit_lt_two_pow (by have := xor5_lt_32 a b; omega),
      Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
    rfl

/-- Fixed-depth complete binary tree for `O(1)` pure-kernel lookup and update. -/
inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)

/-- Build a depth-`d` binary tree with every leaf equal to `v`. -/
def BTree.replicate {α : Type} (v : α) : ℕ → BTree α
  | 0 => .leaf v
  | d + 1 =>
    let sub := BTree.replicate v d
    .node sub sub

/-- Bit-indexed lookup in a binary tree (`d` steps for depth `d`). -/
def BTree.get {α : Type} : BTree α → ℕ → α
  | .leaf v, _ => v
  | .node l r, i => if i % 2 == 0 then l.get (i / 2) else r.get (i / 2)

/-- Bit-indexed in-place functional update in a binary tree. -/
def BTree.modify {α : Type} (f : α → α) : BTree α → ℕ → BTree α
  | .leaf v, _ => .leaf (f v)
  | .node l r, i =>
    if i % 2 == 0 then .node (l.modify f (i / 2)) r
    else .node l (r.modify f (i / 2))

/-- Predicate asserting that `t` is a complete binary tree of exact depth `d`. -/
def BTree.HasDepth {α : Type} : ℕ → BTree α → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.HasDepth d ∧ r.HasDepth d
  | _, _ => False

theorem BTree.replicate_hasDepth {α : Type} (v : α) (d : ℕ) :
    (BTree.replicate v d).HasDepth d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

theorem BTree.modify_hasDepth {α : Type} {d : ℕ} {t : BTree α} (ht : t.HasDepth d)
    (f : α → α) (i : ℕ) : (t.modify f i).HasDepth d := by
  induction d generalizing t i with
  | zero =>
    cases t with
    | leaf v => trivial
    | node l r => exact False.elim ht
  | succ d ih =>
    cases t with
    | leaf v => exact False.elim ht
    | node l r =>
      rcases ht with ⟨hl, hr⟩
      simp only [BTree.modify]
      split_ifs
      · exact ⟨ih hl (i / 2), hr⟩
      · exact ⟨hl, ih hr (i / 2)⟩

theorem BTree.get_replicate {α : Type} (v : α) (d i : ℕ) :
    (BTree.replicate v d).get i = v := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    simp only [BTree.replicate, BTree.get]
    split_ifs <;> exact ih (i / 2)

theorem BTree.get_modify_self {α : Type} {d : ℕ} {t : BTree α} (ht : t.HasDepth d)
    (f : α → α) (i : ℕ) : (t.modify f i).get i = f (t.get i) := by
  induction d generalizing t i with
  | zero =>
    cases t with
    | leaf v => rfl
    | node l r => exact False.elim ht
  | succ d ih =>
    cases t with
    | leaf v => exact False.elim ht
    | node l r =>
      rcases ht with ⟨hl, hr⟩
      simp only [BTree.modify]
      split_ifs with h
      · simp only [BTree.get, h, ↓reduceIte]; exact ih hl (i / 2)
      · simp only [BTree.get, h]; exact ih hr (i / 2)

theorem BTree.get_modify_ne {α : Type} {d : ℕ} {t : BTree α} (ht : t.HasDepth d)
    (f : α → α) {i j : ℕ} (hi : i < 2 ^ d) (hj : j < 2 ^ d) (hne : i ≠ j) :
    (t.modify f i).get j = t.get j := by
  induction d generalizing t i j with
  | zero => omega
  | succ d ih =>
    cases t with
    | leaf v => exact False.elim ht
    | node l r =>
      rcases ht with ⟨hl, hr⟩
      have hi2 : i / 2 < 2 ^ d := by rw [pow_succ] at hi; omega
      have hj2 : j / 2 < 2 ^ d := by rw [pow_succ] at hj; omega
      simp only [BTree.modify]
      by_cases hip : i % 2 = 0 <;> by_cases hjp : j % 2 = 0
      · simp only [hip, hjp, beq_self_eq_true, ↓reduceIte, BTree.get]
        exact ih hl hi2 hj2 (by omega)
      · have hjp' : (j % 2 == 0) = false := by simp [hjp]
        simp only [hip, beq_self_eq_true, ↓reduceIte, BTree.get, hjp', Bool.false_eq_true]
      · have hip' : (i % 2 == 0) = false := by simp [hip]
        simp only [hip', Bool.false_eq_true, ↓reduceIte, BTree.get, hjp, beq_self_eq_true]
      · have hip' : (i % 2 == 0) = false := by simp [hip]
        have hjp' : (j % 2 == 0) = false := by simp [hjp]
        simp only [hip', hjp', Bool.false_eq_true, ↓reduceIte, BTree.get]
        exact ih hr hi2 hj2 (by omega)

theorem BTree.get_modify_prop {α : Type} {P : α → Prop} {t : BTree α}
    (ht : ∀ j, P (t.get j)) {f : α → α} (hf : ∀ x, P x → P (f x)) (i j : ℕ) :
    P ((t.modify f i).get j) := by
  induction t generalizing i j with
  | leaf v => exact hf v (ht 0)
  | node l r ihl ihr =>
    simp only [BTree.modify]
    by_cases hip : i % 2 = 0 <;> by_cases hjp : j % 2 = 0
    · simp only [hip, hjp, beq_self_eq_true, ↓reduceIte, BTree.get]
      refine ihl (fun m => ?_) (i / 2) (j / 2)
      have h2m : (2 * m) % 2 = 0 := by omega
      have hdiv : (2 * m) / 2 = m := by omega
      have h := ht (2 * m)
      simpa [BTree.get, h2m, hdiv] using h
    · have hjp' : (j % 2 == 0) = false := by simp [hjp]
      simp only [hip, beq_self_eq_true, ↓reduceIte, BTree.get, hjp', Bool.false_eq_true]
      have h := ht j
      simpa [BTree.get, hjp'] using h
    · have hip' : (i % 2 == 0) = false := by simp [hip]
      simp only [hip', Bool.false_eq_true, ↓reduceIte, BTree.get, hjp, beq_self_eq_true]
      have h := ht j
      simpa [BTree.get, hjp] using h
    · have hip' : (i % 2 == 0) = false := by simp [hip]
      have hjp' : (j % 2 == 0) = false := by simp [hjp]
      simp only [hip', hjp', Bool.false_eq_true, ↓reduceIte, BTree.get]
      refine ihr (fun m => ?_) (i / 2) (j / 2)
      have h2m : ((2 * m + 1) % 2 == 0) = false := by simp
      have hdiv : (2 * m + 1) / 2 = m := by omega
      have h := ht (2 * m + 1)
      simpa [BTree.get, h2m, hdiv] using h

/-- Populate a depth-8 lookup tree with elements of `xs` at consecutive indices `idx, idx+1, ...`. -/
def buildRunTreeAux {α : Type} : List α → ℕ → BTree (Option α) → BTree (Option α)
  | [], _, t => t
  | x :: xs, idx, t => buildRunTreeAux xs (idx + 1) (t.modify (fun _ => some x) idx)

/-- Depth-8 lookup tree mapping run indices `0..255` to `some run`. -/
def buildRunTree {α : Type} (xs : List α) : BTree (Option α) :=
  buildRunTreeAux xs 0 (BTree.replicate none 8)

theorem buildRunTreeAux_mem {α : Type} (xs : List α) (S : List α) (idx : ℕ) (t : BTree (Option α))
    (hxs : ∀ x ∈ xs, x ∈ S)
    (ht : ∀ j u, t.get j = some u → u ∈ S) :
    ∀ j u, (buildRunTreeAux xs idx t).get j = some u → u ∈ S := by
  induction xs generalizing idx t with
  | nil => exact ht
  | cons x xs ih =>
    apply ih (idx + 1) _ (fun y hy => hxs y (List.mem_cons_of_mem x hy))
    intro j u hu
    have hP : ∀ z, (∀ v, z = some v → v ∈ S) → (∀ v, (fun _ => some x) z = some v → v ∈ S) := by
      intro _ _ v hv
      cases hv
      exact hxs x (List.mem_cons_self ..)
    exact BTree.get_modify_prop (P := fun z => ∀ v, z = some v → v ∈ S) ht hP idx j u hu

theorem buildRunTree_mem {α : Type} (xs : List α) (j : ℕ) (u : α)
    (h : (buildRunTree xs).get j = some u) : u ∈ xs := by
  refine buildRunTreeAux_mem xs xs 0 (BTree.replicate none 8) (fun _ hx => hx) ?_ j u h
  intro m v hv
  rw [BTree.get_replicate] at hv
  cases hv

/-! ## Section 3: Concrete Pure-Kernel Run-Table Verifier -/

/-- Check that `runs` is a contiguous partition of `[cur, limit)` with `l ≤ r` and `val < 32`. -/
def checkConcretePartAux (cur limit : ℕ) : List CRun → Bool
  | [] => cur == limit
  | u :: rest =>
    u.l == cur && u.l ≤ u.r && u.val < 32 && checkConcretePartAux (u.r + 1) limit rest

/-- Check that `runs` partitions `[0, limit)` starting with base run `⟨0, k - 1, 0⟩`. -/
def checkConcretePart (k limit : ℕ) : List CRun → Bool
  | [] => false
  | u :: rest =>
    0 < k && u.l == 0 && u.r == k - 1 && u.val == 0 &&
    checkConcretePartAux k limit rest

theorem checkConcretePartAux_props (cur limit : ℕ) (runs : List CRun)
    (h : checkConcretePartAux cur limit runs = true) :
    cur ≤ limit ∧
    (∀ u ∈ runs, cur ≤ u.l ∧ u.l ≤ u.r ∧ u.r < limit ∧ u.val < 32) ∧
    (∀ n, cur ≤ n → n < limit → ∃ u ∈ runs, u.l ≤ n ∧ n ≤ u.r) ∧
    runs.Pairwise (fun u v => u.r < v.l) := by
  induction runs generalizing cur with
  | nil =>
    simp only [checkConcretePartAux, beq_iff_eq] at h
    refine ⟨by omega, by simp, fun n h1 h2 => by omega, List.Pairwise.nil⟩
  | cons u rest ih =>
    simp only [checkConcretePartAux, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hl, hlr⟩, hval⟩, hrest⟩
    rcases ih (u.r + 1) hrest with ⟨hle, hmem, hcov, hpw⟩
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨by omega, hlr, by omega, hval⟩
      · rcases hmem x hx with ⟨h1, h2, h3, h4⟩
        exact ⟨by omega, h2, h3, h4⟩
    · intro n hn1 hn2
      by_cases hnu : n ≤ u.r
      · exact ⟨u, List.mem_cons_self .., by omega, hnu⟩
      · rcases hcov n (by omega) hn2 with ⟨x, hx, hx1, hx2⟩
        exact ⟨x, List.mem_cons_of_mem u hx, hx1, hx2⟩
    · refine List.pairwise_cons.mpr ⟨?_, hpw⟩
      intro x hx
      have := (hmem x hx).1
      omega

/-- Build depth-5 value buckets preserving the sorted order of `runs`. -/
def buildConcreteBuckets : List CRun → BTree (List (ℕ × ℕ))
  | [] => BTree.replicate [] 5
  | u :: rest => (buildConcreteBuckets rest).modify (fun bs => (u.l, u.r) :: bs) u.val

theorem buildConcreteBuckets_hasDepth (runs : List CRun) :
    (buildConcreteBuckets runs).HasDepth 5 := by
  induction runs with
  | nil => exact BTree.replicate_hasDepth [] 5
  | cons u rest ih => exact BTree.modify_hasDepth ih _ _

theorem buildConcreteBuckets_mem {runs : List CRun} (hval : ∀ u ∈ runs, u.val < 32)
    {u : CRun} (hu : u ∈ runs) :
    (u.l, u.r) ∈ (buildConcreteBuckets runs).get u.val := by
  induction runs with
  | nil => cases hu
  | cons x rest ih =>
    have hx32 : x.val < 32 := hval x (List.mem_cons_self ..)
    have hrest32 : ∀ y ∈ rest, y.val < 32 := fun y hy => hval y (List.mem_cons_of_mem x hy)
    have hd := buildConcreteBuckets_hasDepth rest
    simp only [buildConcreteBuckets]
    rcases List.mem_cons.mp hu with rfl | hu'
    · rw [BTree.get_modify_self hd]; exact List.mem_cons_self ..
    · have hu32 : u.val < 32 := hrest32 u hu'
      by_cases heq : x.val = u.val
      · rw [heq, BTree.get_modify_self hd]
        exact List.mem_cons_of_mem _ (ih hrest32 hu')
      · rw [BTree.get_modify_ne hd _ (by simpa using hx32) (by simpa using hu32) heq]
        exact ih hrest32 hu'

theorem buildConcreteBuckets_sorted {runs : List CRun}
    (hval : ∀ u ∈ runs, u.val < 32)
    (hpw : runs.Pairwise (fun u v => u.r < v.l)) :
    ∀ w < 32, ((buildConcreteBuckets runs).get w).Pairwise (fun p q => p.2 < q.1) ∧
      ∀ p ∈ (buildConcreteBuckets runs).get w, ∃ u ∈ runs, u.l = p.1 ∧ u.r = p.2 := by
  induction runs with
  | nil =>
    intro w _
    rw [buildConcreteBuckets, BTree.get_replicate]
    exact ⟨List.Pairwise.nil, by simp⟩
  | cons x rest ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hxlt, hpw_rest⟩
    have hx32 : x.val < 32 := hval x (List.mem_cons_self ..)
    have hrest32 : ∀ y ∈ rest, y.val < 32 := fun y hy => hval y (List.mem_cons_of_mem x hy)
    have hd := buildConcreteBuckets_hasDepth rest
    intro w hw
    simp only [buildConcreteBuckets]
    by_cases heq : x.val = w
    · subst heq
      rw [BTree.get_modify_self hd]
      rcases ih hrest32 hpw_rest x.val hw with ⟨hsort, hsrc⟩
      refine ⟨List.pairwise_cons.mpr ⟨?_, hsort⟩, ?_⟩
      · intro p hp
        rcases hsrc p hp with ⟨y, hy, hy1, _⟩
        have := hxlt y hy
        omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨x, List.mem_cons_self .., rfl, rfl⟩
        · rcases hsrc p hp' with ⟨y, hy, hy1, hy2⟩
          exact ⟨y, List.mem_cons_of_mem x hy, hy1, hy2⟩
    · rw [BTree.get_modify_ne hd _ (by simpa using hx32) (by simpa using hw) heq]
      rcases ih hrest32 hpw_rest w hw with ⟨hsort, hsrc⟩
      refine ⟨hsort, fun p hp => ?_⟩
      rcases hsrc p hp with ⟨y, hy, hy1, hy2⟩
      exact ⟨y, List.mem_cons_of_mem x hy, hy1, hy2⟩

/-- Check that `[low, high]` is disjoint from every interval in a sorted bucket. -/
def checkConcreteDisjoint (low high : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (l, r) :: rest =>
    if high < l then true
    else if r < low then checkConcreteDisjoint low high rest
    else false

theorem checkConcreteDisjoint_sound {low high : ℕ} {bs : List (ℕ × ℕ)}
    (hsort : bs.Pairwise (fun p q => p.2 < q.1))
    (hvalid : ∀ p ∈ bs, p.1 ≤ p.2)
    (h : checkConcreteDisjoint low high bs = true) :
    ∀ p ∈ bs, p.2 < low ∨ high < p.1 := by
  induction bs with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨l, r⟩
    rcases List.pairwise_cons.mp hsort with ⟨hplt, hsort_rest⟩
    have hlr : l ≤ r := hvalid (l, r) (List.mem_cons_self ..)
    have hv_rest : ∀ q ∈ rest, q.1 ≤ q.2 := fun q hq => hvalid q (List.mem_cons_of_mem _ hq)
    simp only [checkConcreteDisjoint] at h
    split_ifs at h with h1 h2
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact Or.inr h1
      · have := hplt q hq'; exact Or.inr (by omega)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact Or.inl h2
      · exact ih hsort_rest hv_rest h q hq'

/-- Inner row loop for concrete upper-bound verification with early break past `limit`. -/
def checkConcreteUpperRow (limit k : ℕ) (buckets : BTree (List (ℕ × ℕ))) (u1 : CRun) :
    List CRun → Bool
  | [] => true
  | u2 :: rest =>
    let low := u1.l + u2.l + k
    if limit ≤ low then true
    else
      let high := u1.r + u2.r + k
      let w := xor5 u1.val u2.val
      checkConcreteDisjoint low high (buckets.get w) &&
        checkConcreteUpperRow limit k buckets u1 rest

/-- Outer loop for concrete upper-bound verification over all ordered pairs `(u1, u2)`. -/
def checkConcreteUpperAux (limit k : ℕ) (buckets : BTree (List (ℕ × ℕ))) : List CRun → Bool
  | [] => true
  | u1 :: rest =>
    checkConcreteUpperRow limit k buckets u1 (u1 :: rest) &&
      checkConcreteUpperAux limit k buckets rest

theorem checkConcreteUpperRow_sound {limit k : ℕ} {buckets : BTree (List (ℕ × ℕ))}
    {allRuns : List CRun} {u1 : CRun} {ys : List CRun}
    (hall_val : ∀ u ∈ allRuns, u.val < 32)
    (hall_lr : ∀ u ∈ allRuns, u.l ≤ u.r ∧ u.r < limit)
    (hb_mem : ∀ u ∈ allRuns, (u.l, u.r) ∈ buckets.get u.val)
    (hb_sort : ∀ w < 32, (buckets.get w).Pairwise (fun p q => p.2 < q.1) ∧
      ∀ p ∈ buckets.get w, ∃ u ∈ allRuns, u.l = p.1 ∧ u.r = p.2)
    (hu1_val : u1.val < 32)
    (hys_val : ∀ u ∈ ys, u.val < 32)
    (hys_inc : ys.Pairwise (fun a b => a.l ≤ b.l))
    (hcheck : checkConcreteUpperRow limit k buckets u1 ys = true) :
    ∀ u2 ∈ ys, ∀ u ∈ allRuns, u1.val ^^^ u2.val = u.val →
      u1.r + u2.r + k < u.l ∨ u.r < u1.l + u2.l + k := by
  induction ys with
  | nil => simp
  | cons u2 rest ih =>
    rcases List.pairwise_cons.mp hys_inc with ⟨hu2_le, hrest_inc⟩
    have hu2_val : u2.val < 32 := hys_val u2 (List.mem_cons_self ..)
    have hrest_val : ∀ x ∈ rest, x.val < 32 := fun x hx => hys_val x (List.mem_cons_of_mem u2 hx)
    simp only [checkConcreteUpperRow] at hcheck
    split_ifs at hcheck with hlim
    · intro x hx u hu _
      have hu_lt := (hall_lr u hu).2
      rcases List.mem_cons.mp hx with hxu | hx'
      · subst hxu; exact Or.inr (by omega)
      · have hle := hu2_le x hx'
        exact Or.inr (by omega)
    · simp only [Bool.and_eq_true] at hcheck
      rcases hcheck with ⟨hdisj, hrest⟩
      intro x hx u hu hxor
      rcases List.mem_cons.mp hx with hxu | hx'
      · subst x
        have hwx : xor5 u1.val u2.val = u.val := by rw [xor5_eq_xor hu1_val hu2_val, hxor]
        have hu32 : u.val < 32 := hall_val u hu
        rcases hb_sort u.val hu32 with ⟨hsort, hsrc⟩
        have hv_bs : ∀ p ∈ buckets.get u.val, p.1 ≤ p.2 := by
          intro p hp
          rcases hsrc p hp with ⟨y, hy, hy1, hy2⟩
          rw [← hy1, ← hy2]
          exact (hall_lr y hy).1
        rw [hwx] at hdisj
        have hres := checkConcreteDisjoint_sound hsort hv_bs hdisj (u.l, u.r) (hb_mem u hu)
        exact hres.symm
      · exact ih hrest_val hrest_inc hrest x hx' u hu hxor

theorem checkConcreteUpperAux_sound {limit k : ℕ} {buckets : BTree (List (ℕ × ℕ))}
    {allRuns sub : List CRun}
    (hall_val : ∀ u ∈ allRuns, u.val < 32)
    (hall_lr : ∀ u ∈ allRuns, u.l ≤ u.r ∧ u.r < limit)
    (hb_mem : ∀ u ∈ allRuns, (u.l, u.r) ∈ buckets.get u.val)
    (hb_sort : ∀ w < 32, (buckets.get w).Pairwise (fun p q => p.2 < q.1) ∧
      ∀ p ∈ buckets.get w, ∃ u ∈ allRuns, u.l = p.1 ∧ u.r = p.2)
    (hsub_val : ∀ u ∈ sub, u.val < 32)
    (hsub_inc : sub.Pairwise (fun a b => a.l ≤ b.l))
    (hcheck : checkConcreteUpperAux limit k buckets sub = true) :
    ∀ u1 ∈ sub, ∀ u2 ∈ sub, ∀ u ∈ allRuns, u1.val ^^^ u2.val = u.val →
      u1.r + u2.r + k < u.l ∨ u.r < u1.l + u2.l + k := by
  induction sub with
  | nil => simp
  | cons x rest ih =>
    rcases List.pairwise_cons.mp hsub_inc with ⟨hx_le, hrest_inc⟩
    have hx_val : x.val < 32 := hsub_val x (List.mem_cons_self ..)
    have hrest_val : ∀ y ∈ rest, y.val < 32 := fun y hy => hsub_val y (List.mem_cons_of_mem x hy)
    simp only [checkConcreteUpperAux, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨hrow, htail⟩
    have hcons_inc : (x :: rest).Pairwise (fun a b => a.l ≤ b.l) :=
      List.pairwise_cons.mpr ⟨hx_le, hrest_inc⟩
    have hrow_s := checkConcreteUpperRow_sound hall_val hall_lr hb_mem hb_sort
      hx_val hsub_val hcons_inc hrow
    have htail_s := ih hrest_val hrest_inc htail
    intro u1 hu1 u2 hu2 u hu hxor
    rcases List.mem_cons.mp hu1 with hu1x | hu1'
    · subst u1; exact hrow_s u2 hu2 u hu hxor
    · rcases List.mem_cons.mp hu2 with hu2x | hu2'
      · subst u2
        have hsym := hrow_s u1 (List.mem_cons_of_mem x hu1') u hu (by rw [Nat.xor_comm, hxor])
        rcases hsym with h1 | h2
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · exact htail_s u1 hu1' u2 hu2' u hu hxor

/-- Verify that a witness chain of run-index pairs `(p, q)` covers `[cur, target]` with XOR `w`. -/
def checkConcreteChain (runTree : BTree (Option CRun)) (k w cur target : ℕ) :
    List (ℕ × ℕ) → Bool
  | [] => false
  | (p, q) :: rest =>
    match runTree.get p, runTree.get q with
    | some u1, some u2 =>
      if xor5 u1.val u2.val == w && u1.l + u2.l + k ≤ cur then
        let hi := u1.r + u2.r + k
        if target ≤ hi then true
        else checkConcreteChain runTree k w (hi + 1) target rest
      else false
    | _, _ => false

theorem checkConcreteChain_sound {runs : List CRun} {runTree : BTree (Option CRun)}
    (htree : ∀ j u, runTree.get j = some u → u ∈ runs)
    (hval : ∀ u ∈ runs, u.val < 32)
    {k w cur target : ℕ} {chain : List (ℕ × ℕ)}
    (hcheck : checkConcreteChain runTree k w cur target chain = true) :
    ∀ n, cur ≤ n → n ≤ target →
      ∃ u1 ∈ runs, ∃ u2 ∈ runs,
        u1.val ^^^ u2.val = w ∧ u1.l + u2.l + k ≤ n ∧ n ≤ u1.r + u2.r + k := by
  induction chain generalizing cur with
  | nil => cases hcheck
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    simp only [checkConcreteChain] at hcheck
    cases hp : runTree.get p with
    | none => rw [hp] at hcheck; cases hcheck
    | some u1 =>
      cases hq : runTree.get q with
      | none => rw [hp, hq] at hcheck; cases hcheck
      | some u2 =>
        rw [hp, hq] at hcheck
        dsimp only at hcheck
        have hu1 : u1 ∈ runs := htree p u1 hp
        have hu2 : u2 ∈ runs := htree q u2 hq
        split_ifs at hcheck with hcond hdone
        · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          rcases hcond with ⟨hxor, hlo⟩
          rw [xor5_eq_xor (hval u1 hu1) (hval u2 hu2)] at hxor
          intro n hn1 hn2
          exact ⟨u1, hu1, u2, hu2, hxor, by omega, by omega⟩
        · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          rcases hcond with ⟨hxor, hlo⟩
          rw [xor5_eq_xor (hval u1 hu1) (hval u2 hu2)] at hxor
          intro n hn1 hn2
          by_cases hnhi : n ≤ u1.r + u2.r + k
          · exact ⟨u1, hu1, u2, hu2, hxor, by omega, hnhi⟩
          · exact ih hcheck n (by omega) hn2

/-- Verify witness chains for every target value `w ∈ [wCur, v)` of run `[l, r]`. -/
def checkConcreteRunWits (runTree : BTree (Option CRun)) (k l r wCur v : ℕ) :
    List (List (ℕ × ℕ)) → Bool
  | [] => wCur == v
  | chain :: wrest =>
    checkConcreteChain runTree k wCur l r chain &&
      checkConcreteRunWits runTree k l r (wCur + 1) v wrest

theorem checkConcreteRunWits_sound {runs : List CRun} {runTree : BTree (Option CRun)}
    (htree : ∀ j u, runTree.get j = some u → u ∈ runs)
    (hval : ∀ u ∈ runs, u.val < 32)
    {k l r v : ℕ} :
    ∀ (wlist : List (List (ℕ × ℕ))) (wCur : ℕ),
      checkConcreteRunWits runTree k l r wCur v wlist = true →
      ∀ w, wCur ≤ w → w < v → ∀ n, l ≤ n → n ≤ r →
        ∃ u1 ∈ runs, ∃ u2 ∈ runs,
          u1.val ^^^ u2.val = w ∧ u1.l + u2.l + k ≤ n ∧ n ≤ u1.r + u2.r + k := by
  intro wlist
  induction wlist with
  | nil =>
    intro wCur hcheck w hw1 hw2
    simp only [checkConcreteRunWits, beq_iff_eq] at hcheck
    omega
  | cons chain wrest ih =>
    intro wCur hcheck w hw1 hw2 n hn1 hn2
    simp only [checkConcreteRunWits, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨hch, hrest⟩
    by_cases hww : w = wCur
    · subst hww
      exact checkConcreteChain_sound htree hval hch n hn1 hn2
    · exact ih (wCur + 1) hrest w (by omega) hw2 n hn1 hn2

/-- Verify lower-bound witnesses across all runs in lockstep. -/
def checkConcreteLowerAux (runTree : BTree (Option CRun)) (k : ℕ) :
    List CRun → List (List (List (ℕ × ℕ))) → Bool
  | [], [] => true
  | u :: urest, wlist :: wrest =>
    checkConcreteRunWits runTree k u.l u.r 0 u.val wlist &&
      checkConcreteLowerAux runTree k urest wrest
  | _, _ => false

theorem checkConcreteLowerAux_sound {runs : List CRun} {runTree : BTree (Option CRun)}
    (htree : ∀ j u, runTree.get j = some u → u ∈ runs)
    (hval : ∀ u ∈ runs, u.val < 32)
    {k : ℕ} (sub : List CRun) (wits : List (List (List (ℕ × ℕ))))
    (hcheck : checkConcreteLowerAux runTree k sub wits = true) :
    ∀ u ∈ sub, ∀ w < u.val, ∀ n, u.l ≤ n → n ≤ u.r →
      ∃ u1 ∈ runs, ∃ u2 ∈ runs,
        u1.val ^^^ u2.val = w ∧ u1.l + u2.l + k ≤ n ∧ n ≤ u1.r + u2.r + k := by
  induction sub generalizing wits with
  | nil => simp
  | cons u urest ih =>
    cases wits with
    | nil => cases hcheck
    | cons wlist wrest =>
      simp only [checkConcreteLowerAux, Bool.and_eq_true] at hcheck
      rcases hcheck with ⟨hu, hrest⟩
      intro x hx w hw n hn1 hn2
      rcases List.mem_cons.mp hx with hxu | hx'
      · subst hxu
        exact checkConcreteRunWits_sound htree hval wlist 0 hu w (Nat.zero_le w) hw n hn1 hn2
      · exact ih wrest hrest x hx' w hw n hn1 hn2

/-- Complete pure-kernel certificate checker for a concrete `k` on `[0, limit)`. -/
def checkConcreteCert (k limit : ℕ) (runs : List CRun)
    (wits : List (List (List (ℕ × ℕ)))) : Bool :=
  if checkConcretePart k limit runs then
    let runTree := buildRunTree runs
    let buckets := buildConcreteBuckets runs
    checkConcreteLowerAux runTree k runs wits &&
      checkConcreteUpperAux limit k buckets runs
  else false

/-- Soundness of `checkConcreteCert`: a passing concrete certificate proves `G k n = u.val`
for every `n < limit` and every run `u ∈ runs` containing `n`. -/
theorem checkConcreteCert_sound {k limit : ℕ} {runs : List CRun}
    {wits : List (List (List (ℕ × ℕ)))}
    (h : checkConcreteCert k limit runs wits = true) :
    0 < k ∧
    (∀ n < limit, ∃ u ∈ runs, u.l ≤ n ∧ n ≤ u.r) ∧
    (∀ n < limit, ∀ u ∈ runs, u.l ≤ n → n ≤ u.r → G k n = u.val) := by
  unfold checkConcreteCert at h
  split_ifs at h with hpart
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨hlow, hup⟩
  cases runs with
  | nil => cases hpart
  | cons u0 rest =>
    simp only [checkConcretePart, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpart
    rcases hpart with ⟨⟨⟨⟨hk, hu0l⟩, hu0r⟩, hu0v⟩, hrest⟩
    rcases checkConcretePartAux_props k limit rest hrest with ⟨hkle, hrmem, hrcov, hrpw⟩
    have hall_val : ∀ u ∈ u0 :: rest, u.val < 32 := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · omega
      · exact (hrmem u hu').2.2.2
    have hall_lr : ∀ u ∈ u0 :: rest, u.l ≤ u.r ∧ u.r < limit := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · omega
      · exact ⟨(hrmem u hu').2.1, (hrmem u hu').2.2.1⟩
    have hpw_all : (u0 :: rest).Pairwise (fun a b => a.r < b.l) := by
      refine List.pairwise_cons.mpr ⟨?_, hrpw⟩
      intro x hx
      have := (hrmem x hx).1
      omega
    have hinc_all : (u0 :: rest).Pairwise (fun a b => a.l ≤ b.l) := by
      refine hpw_all.imp_of_mem ?_
      intro a b ha _ hlt
      have := (hall_lr a ha).1
      omega
    have hcov_all : ∀ n < limit, ∃ u ∈ u0 :: rest, u.l ≤ n ∧ n ≤ u.r := by
      intro n hn
      by_cases hnk : n < k
      · exact ⟨u0, List.mem_cons_self .., by omega, by omega⟩
      · rcases hrcov n (by omega) hn with ⟨u, hu, hu1, hu2⟩
        exact ⟨u, List.mem_cons_of_mem u0 hu, hu1, hu2⟩
    have hbase : ∀ u ∈ u0 :: rest, ∀ n, u.l ≤ n → n ≤ u.r → n < k → u.val = 0 := by
      intro u hu n hlo _ hnk
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hu0v
      · have := (hrmem u hu').1; omega
    have hlow_s := checkConcreteLowerAux_sound
      (buildRunTree_mem (u0 :: rest)) hall_val (u0 :: rest) wits hlow
    have hup_s := checkConcreteUpperAux_sound
      hall_val hall_lr
      (fun u hu => buildConcreteBuckets_mem hall_val hu)
      (buildConcreteBuckets_sorted hall_val hpw_all)
      hall_val hinc_all hup
    refine ⟨hk, hcov_all, runs_sound hk (u0 :: rest)
      (fun u hu => (hall_lr u hu).1) hcov_all hbase
      (fun u hu w hw n h1 h2 _ => hlow_s u hu w hw n h1 h2) hup_s⟩

/-! ## Section 4: Concrete Result Extractors (Zero Set, First Occurrence, Evaluation) -/

/-- Decidable check that the losing lengths of `runs` in `[k, bound]` are exactly `zeros`. -/
def checkConcreteZeros (k bound : ℕ) (runs : List CRun) (zeros : List ℕ) : Bool :=
  runs.all (fun u =>
    u.val != 0 || u.r < k || bound < u.l || (u.l == u.r && zeros.contains u.l)) &&
  zeros.all (fun z =>
    k ≤ z && z ≤ bound && runs.any (fun u => u.l ≤ z && z ≤ u.r && u.val == 0))

theorem concrete_zero_iff {k limit bound : ℕ} {runs : List CRun}
    {wits : List (List (List (ℕ × ℕ)))} {zeros : List ℕ}
    (hcert : checkConcreteCert k limit runs wits = true)
    (hbnd : bound < limit)
    (hzero : checkConcreteZeros k bound runs zeros = true) :
    ∀ n, k ≤ n → n ≤ bound → (G k n = 0 ↔ n ∈ zeros) := by
  rcases checkConcreteCert_sound hcert with ⟨_, hcov, hG⟩
  simp only [checkConcreteZeros, Bool.and_eq_true, List.all_eq_true] at hzero
  rcases hzero with ⟨hruns, hzs⟩
  intro n hlo hhi
  constructor
  · intro hg0
    rcases hcov n (by omega) with ⟨u, hu, hu1, hu2⟩
    have huv : u.val = 0 := by rw [← hG n (by omega) u hu hu1 hu2, hg0]
    have hru := hruns u hu
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.and_eq_true,
      beq_iff_eq, List.contains_eq_mem] at hru
    rcases hru with ((hneq | hlt) | hgt) | ⟨heq, hmem⟩
    · exact absurd huv hneq
    · omega
    · omega
    · have : n = u.l := by omega
      rwa [this]
  · intro hmem
    have hz := hzs n hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hz
    rcases hz with ⟨⟨_, _⟩, ⟨u, hu, ⟨⟨hu1, hu2⟩, huv⟩⟩⟩
    rw [hG n (by omega) u hu hu1 hu2, huv]

/-- Decidable check that `target` is the exact first `n` with `G k n = v` in `runs`. -/
def checkConcreteFirstVal (runs : List CRun) (target v : ℕ) : Bool :=
  runs.any (fun u => u.l ≤ target && target ≤ u.r && u.val == v) &&
  runs.all (fun u => u.val != v || target ≤ u.l)

theorem concrete_first_val {k limit target v : ℕ} {runs : List CRun}
    {wits : List (List (List (ℕ × ℕ)))}
    (hcert : checkConcreteCert k limit runs wits = true)
    (htgt : target < limit)
    (hfirst : checkConcreteFirstVal runs target v = true) :
    G k target = v ∧ ∀ n < target, G k n ≠ v := by
  rcases checkConcreteCert_sound hcert with ⟨_, hcov, hG⟩
  simp only [checkConcreteFirstVal, Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at hfirst
  rcases hfirst with ⟨⟨u, hu, hut⟩, hall⟩
  simp only [decide_eq_true_eq, beq_iff_eq] at hut
  refine ⟨by rw [hG target htgt u hu hut.1.1 hut.1.2, hut.2], fun n hn => ?_⟩
  rcases hcov n (by omega) with ⟨u', hu', h1, h2⟩
  rw [hG n (by omega) u' hu' h1 h2]
  have hru := hall u' hu'
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hru
  rcases hru with hne | hge
  · exact hne
  · omega

/-- Decidable point evaluation check `G k n = v` from a verified concrete run table. -/
def checkConcreteEval (runs : List CRun) (n v : ℕ) : Bool :=
  runs.any (fun u => u.l ≤ n && n ≤ u.r && u.val == v)

theorem concrete_eval_eq {k limit n v : ℕ} {runs : List CRun}
    {wits : List (List (List (ℕ × ℕ)))}
    (hcert : checkConcreteCert k limit runs wits = true)
    (hn : n < limit)
    (heval : checkConcreteEval runs n v = true) :
    G k n = v := by
  rcases checkConcreteCert_sound hcert with ⟨_, _, hG⟩
  simp only [checkConcreteEval, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at heval
  rcases heval with ⟨u, hu, ⟨⟨h1, h2⟩, hv⟩⟩
  rw [hG n hn u hu h1 h2, hv]

/-! ## Section 5: Affine Forms `a * k - c` and Symbolic Pure-Kernel Verifier -/

/-- Affine form `a * k - c` (pure `Nat` representation, valid when `c ≤ a * k`). -/
structure Form where
  a : ℕ
  c : ℕ
  deriving DecidableEq, Repr

/-- Evaluate the form `a * k - c` at `k`. -/
def Form.eval (f : Form) (k : ℕ) : ℕ := f.a * k - f.c

/-- Check that `f` has no subtraction underflow for all `k ≥ k0`. -/
def Form.wf (k0 : ℕ) (f : Form) : Bool := f.c ≤ f.a * k0

/-- Decidable check that `f.eval k ≤ g.eval k` for all `k ≥ k0`. -/
def Form.le (k0 : ℕ) (f g : Form) : Bool :=
  f.a ≤ g.a && f.a * k0 + g.c ≤ g.a * k0 + f.c

/-- Decidable check that `f.eval k < g.eval k` for all `k ≥ k0`. -/
def Form.lt (k0 : ℕ) (f g : Form) : Bool :=
  f.a ≤ g.a && f.a * k0 + g.c < g.a * k0 + f.c

/-- Minkowski sum shifted by `+ k`: `(a₁ + a₂ + 1) * k - (c₁ + c₂)`. -/
def Form.addK (f g : Form) : Form :=
  ⟨f.a + g.a + 1, f.c + g.c⟩

/-- Successor of a form with `c ≥ 1`: `a * k - (c - 1) = (a * k - c) + 1`. -/
def Form.succ (f : Form) : Form :=
  ⟨f.a, f.c - 1⟩

theorem Form.wf_le {k0 k : ℕ} {f : Form} (hwf : f.wf k0 = true) (hk : k0 ≤ k) :
    f.c ≤ f.a * k := by
  simp only [Form.wf, decide_eq_true_eq] at hwf
  exact Nat.le_trans hwf (Nat.mul_le_mul_left f.a hk)

theorem Form.le_sound {k0 k : ℕ} {f g : Form}
    (hf : f.wf k0 = true) (hg : g.wf k0 = true)
    (hle : Form.le k0 f g = true) (hk : k0 ≤ k) :
    f.eval k ≤ g.eval k := by
  simp only [Form.le, Bool.and_eq_true, decide_eq_true_eq] at hle
  have hfc := Form.wf_le hf hk
  have hgc := Form.wf_le hg hk
  have hmul : f.a * (k - k0) ≤ g.a * (k - k0) := Nat.mul_le_mul_right (k - k0) hle.1
  have hfk : f.a * k = f.a * k0 + f.a * (k - k0) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hk]
  have hgk : g.a * k = g.a * k0 + g.a * (k - k0) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hk]
  unfold Form.eval
  omega

theorem Form.lt_sound {k0 k : ℕ} {f g : Form}
    (hf : f.wf k0 = true) (hg : g.wf k0 = true)
    (hlt : Form.lt k0 f g = true) (hk : k0 ≤ k) :
    f.eval k < g.eval k := by
  simp only [Form.lt, Bool.and_eq_true, decide_eq_true_eq] at hlt
  have hfc := Form.wf_le hf hk
  have hgc := Form.wf_le hg hk
  have hmul : f.a * (k - k0) ≤ g.a * (k - k0) := Nat.mul_le_mul_right (k - k0) hlt.1
  have hfk : f.a * k = f.a * k0 + f.a * (k - k0) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hk]
  have hgk : g.a * k = g.a * k0 + g.a * (k - k0) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hk]
  unfold Form.eval
  omega

theorem Form.addK_wf {k0 : ℕ} {f g : Form} (hf : f.wf k0 = true) (hg : g.wf k0 = true) :
    (Form.addK f g).wf k0 = true := by
  simp only [Form.wf, decide_eq_true_eq] at hf hg ⊢
  simp only [Form.addK]
  nlinarith

theorem Form.addK_eval {k0 k : ℕ} {f g : Form} (hf : f.wf k0 = true) (hg : g.wf k0 = true)
    (hk : k0 ≤ k) :
    (Form.addK f g).eval k = f.eval k + g.eval k + k := by
  have hfc := Form.wf_le hf hk
  have hgc := Form.wf_le hg hk
  simp only [Form.addK, Form.eval]
  have hmul : (f.a + g.a + 1) * k = f.a * k + g.a * k + k := by ring
  omega

theorem Form.succ_wf {k0 : ℕ} {f : Form} (hf : f.wf k0 = true) :
    (Form.succ f).wf k0 = true := by
  simp only [Form.wf, decide_eq_true_eq] at hf ⊢
  simp only [Form.succ]
  omega

theorem Form.succ_eval {k0 k : ℕ} {f : Form} (hf : f.wf k0 = true) (hc : 1 ≤ f.c)
    (hk : k0 ≤ k) :
    (Form.succ f).eval k = f.eval k + 1 := by
  have hfc := Form.wf_le hf hk
  simp only [Form.succ, Form.eval]
  omega

/-- A symbolic inclusive run `[l(k), r(k)]` of constant Sprague–Grundy value `val`. -/
structure SymRun where
  l : Form
  r : Form
  val : ℕ
  deriving DecidableEq, Repr

/-- Instantiate a symbolic run at concrete `k`. -/
def SymRun.eval (u : SymRun) (k : ℕ) : CRun :=
  ⟨u.l.eval k, u.r.eval k, u.val⟩

/-- Check that `runs` is a contiguous well-formed symbolic partition of `[cur, M*k)` for `k ≥ k0`. -/
def checkSymPartAux (k0 M : ℕ) (cur : Form) : List SymRun → Bool
  | [] => cur == ⟨M, 0⟩
  | u :: rest =>
    u.l == cur && u.l.wf k0 && u.r.wf k0 && 1 ≤ u.r.c &&
    Form.le k0 u.l u.r && u.val < 32 &&
    checkSymPartAux k0 M (Form.succ u.r) rest

/-- Check that `runs` partitions `[0, M*k)` starting with base run `⟨⟨0, 0⟩, ⟨1, 1⟩, 0⟩`. -/
def checkSymPart (k0 M : ℕ) : List SymRun → Bool
  | [] => false
  | u :: rest =>
    1 ≤ k0 && u.l == ⟨0, 0⟩ && u.r == ⟨1, 1⟩ && u.val == 0 &&
    checkSymPartAux k0 M ⟨1, 0⟩ rest

theorem checkSymPartAux_props (k0 M : ℕ) (cur : Form) (runs : List SymRun)
    (hcur_wf : cur.wf k0 = true)
    (h : checkSymPartAux k0 M cur runs = true) :
    (∀ u ∈ runs, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧ 1 ≤ u.r.c ∧
      Form.le k0 cur u.l = true ∧ Form.le k0 u.l u.r = true ∧
      Form.lt k0 u.r ⟨M, 0⟩ = true ∧ u.val < 32) ∧
    (∀ k, k0 ≤ k → checkConcretePartAux (cur.eval k) (M * k) (runs.map (·.eval k)) = true) ∧
    runs.Pairwise (fun u v => Form.lt k0 u.r v.l = true) := by
  induction runs generalizing cur with
  | nil =>
    simp only [checkSymPartAux, beq_iff_eq] at h
    subst h
    refine ⟨by simp, fun k _ => ?_, List.Pairwise.nil⟩
    simp [checkConcretePartAux, Form.eval]
  | cons u rest ih =>
    simp only [checkSymPartAux, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hl, hlwf⟩, hrwf⟩, hrc⟩, hlr⟩, hval⟩, hrest⟩
    have hsucc_wf : (Form.succ u.r).wf k0 = true := Form.succ_wf hrwf
    rcases ih (Form.succ u.r) hsucc_wf hrest with ⟨hmem, hconc, hpw⟩
    have hcur_le_ul : Form.le k0 cur u.l = true := by
      subst hl; simp [Form.le]
    have hsucc_lt_M : Form.le k0 (Form.succ u.r) ⟨M, 0⟩ = true := by
      cases rest with
      | nil =>
        simp only [checkSymPartAux, beq_iff_eq] at hrest
        rw [hrest]; simp [Form.le]
      | cons v vs =>
        have hv := hmem v (List.mem_cons_self ..)
        have hv1 := hv.2.2.2.1
        have hv2 := hv.2.2.2.2.1
        have hv3 := hv.2.2.2.2.2.1
        simp only [Form.le, Form.lt, Bool.and_eq_true, decide_eq_true_eq] at hv1 hv2 hv3 ⊢
        simp only [Form.succ] at hv1 hv2 hv3 ⊢
        omega
    have hur_lt_M : Form.lt k0 u.r ⟨M, 0⟩ = true := by
      simp only [Form.le, Form.lt, Bool.and_eq_true, decide_eq_true_eq] at hsucc_lt_M ⊢
      simp only [Form.succ] at hsucc_lt_M
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨hlwf, hrwf, hrc, hcur_le_ul, hlr, hur_lt_M, hval⟩
      · rcases hmem x hx' with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        have hcur_le_x : Form.le k0 cur x.l = true := by
          subst hl
          simp only [Form.le, Bool.and_eq_true, decide_eq_true_eq] at hlr h4 ⊢
          simp only [Form.succ] at h4
          omega
        exact ⟨h1, h2, h3, hcur_le_x, h5, h6, h7⟩
    · intro k hk
      simp only [List.map_cons, checkConcretePartAux, SymRun.eval, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq]
      have hlr_k : u.l.eval k ≤ u.r.eval k := Form.le_sound hlwf hrwf hlr hk
      have hsucc_k : (Form.succ u.r).eval k = u.r.eval k + 1 := Form.succ_eval hrwf hrc hk
      refine ⟨⟨⟨by rw [hl], hlr_k⟩, hval⟩, ?_⟩
      rw [← hsucc_k]
      exact hconc k hk
    · refine List.pairwise_cons.mpr ⟨?_, hpw⟩
      intro x hx
      have hxle := (hmem x hx).2.2.2.1
      simp only [Form.le, Form.lt, Bool.and_eq_true, decide_eq_true_eq] at hxle ⊢
      simp only [Form.succ] at hxle
      omega

/-- Build depth-5 symbolic value buckets preserving the sorted order of `runs`. -/
def buildSymBuckets : List SymRun → BTree (List (Form × Form))
  | [] => BTree.replicate [] 5
  | u :: rest => (buildSymBuckets rest).modify (fun bs => (u.l, u.r) :: bs) u.val

theorem buildSymBuckets_hasDepth (runs : List SymRun) :
    (buildSymBuckets runs).HasDepth 5 := by
  induction runs with
  | nil => exact BTree.replicate_hasDepth [] 5
  | cons u rest ih => exact BTree.modify_hasDepth ih _ _

theorem buildSymBuckets_mem {runs : List SymRun} (hval : ∀ u ∈ runs, u.val < 32)
    {u : SymRun} (hu : u ∈ runs) :
    (u.l, u.r) ∈ (buildSymBuckets runs).get u.val := by
  induction runs with
  | nil => cases hu
  | cons x rest ih =>
    have hx32 : x.val < 32 := hval x (List.mem_cons_self ..)
    have hrest32 : ∀ y ∈ rest, y.val < 32 := fun y hy => hval y (List.mem_cons_of_mem x hy)
    have hd := buildSymBuckets_hasDepth rest
    simp only [buildSymBuckets]
    rcases List.mem_cons.mp hu with rfl | hu'
    · rw [BTree.get_modify_self hd]; exact List.mem_cons_self ..
    · have hu32 : u.val < 32 := hrest32 u hu'
      by_cases heq : x.val = u.val
      · rw [heq, BTree.get_modify_self hd]
        exact List.mem_cons_of_mem _ (ih hrest32 hu')
      · rw [BTree.get_modify_ne hd _ (by simpa using hx32) (by simpa using hu32) heq]
        exact ih hrest32 hu'

theorem buildSymBuckets_sorted {k0 : ℕ} {runs : List SymRun}
    (hval : ∀ u ∈ runs, u.val < 32)
    (hpw : runs.Pairwise (fun u v => Form.lt k0 u.r v.l = true)) :
    ∀ w < 32, ((buildSymBuckets runs).get w).Pairwise (fun p q => Form.lt k0 p.2 q.1 = true) ∧
      ∀ p ∈ (buildSymBuckets runs).get w, ∃ u ∈ runs, u.l = p.1 ∧ u.r = p.2 := by
  induction runs with
  | nil =>
    intro w _
    rw [buildSymBuckets, BTree.get_replicate]
    exact ⟨List.Pairwise.nil, by simp⟩
  | cons x rest ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hxlt, hpw_rest⟩
    have hx32 : x.val < 32 := hval x (List.mem_cons_self ..)
    have hrest32 : ∀ y ∈ rest, y.val < 32 := fun y hy => hval y (List.mem_cons_of_mem x hy)
    have hd := buildSymBuckets_hasDepth rest
    intro w hw
    simp only [buildSymBuckets]
    by_cases heq : x.val = w
    · subst heq
      rw [BTree.get_modify_self hd]
      rcases ih hrest32 hpw_rest x.val hw with ⟨hsort, hsrc⟩
      refine ⟨List.pairwise_cons.mpr ⟨?_, hsort⟩, ?_⟩
      · intro p hp
        rcases hsrc p hp with ⟨y, hy, hy1, _⟩
        rw [← hy1]
        exact hxlt y hy
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨x, List.mem_cons_self .., rfl, rfl⟩
        · rcases hsrc p hp' with ⟨y, hy, hy1, hy2⟩
          exact ⟨y, List.mem_cons_of_mem x hy, hy1, hy2⟩
    · rw [BTree.get_modify_ne hd _ (by simpa using hx32) (by simpa using hw) heq]
      rcases ih hrest32 hpw_rest w hw with ⟨hsort, hsrc⟩
      refine ⟨hsort, fun p hp => ?_⟩
      rcases hsrc p hp with ⟨y, hy, hy1, hy2⟩
      exact ⟨y, List.mem_cons_of_mem x hy, hy1, hy2⟩

/-- Check that `[low(k), high(k)]` is disjoint from every symbolic interval in a sorted bucket
for all `k ≥ k0`. -/
def checkSymDisjoint (k0 : ℕ) (low high : Form) : List (Form × Form) → Bool
  | [] => true
  | (l, r) :: rest =>
    if Form.lt k0 high l then true
    else if Form.lt k0 r low then checkSymDisjoint k0 low high rest
    else false

theorem checkSymDisjoint_sound {k0 : ℕ} {low high : Form} {bs : List (Form × Form)}
    (hlow_wf : low.wf k0 = true) (hhigh_wf : high.wf k0 = true)
    (hsort : bs.Pairwise (fun p q => Form.lt k0 p.2 q.1 = true))
    (hvalid : ∀ p ∈ bs, p.1.wf k0 = true ∧ p.2.wf k0 = true ∧ Form.le k0 p.1 p.2 = true)
    (h : checkSymDisjoint k0 low high bs = true) :
    ∀ k, k0 ≤ k → ∀ p ∈ bs, p.2.eval k < low.eval k ∨ high.eval k < p.1.eval k := by
  induction bs with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨l, r⟩
    rcases List.pairwise_cons.mp hsort with ⟨hplt, hsort_rest⟩
    rcases hvalid (l, r) (List.mem_cons_self ..) with ⟨hlwf, hrwf, hlr⟩
    have hv_rest : ∀ q ∈ rest, q.1.wf k0 = true ∧ q.2.wf k0 = true ∧ Form.le k0 q.1 q.2 = true :=
      fun q hq => hvalid q (List.mem_cons_of_mem _ hq)
    simp only [checkSymDisjoint] at h
    split_ifs at h with h1 h2
    · intro k hk q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact Or.inr (Form.lt_sound hhigh_wf hlwf h1 hk)
      · have hq1 := (hv_rest q hq').1
        have hlt1 := Form.lt_sound hhigh_wf hlwf h1 hk
        have hle2 := Form.le_sound hlwf hrwf hlr hk
        have hlt3 := Form.lt_sound hrwf hq1 (hplt q hq') hk
        exact Or.inr (by omega)
    · intro k hk q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact Or.inl (Form.lt_sound hrwf hlow_wf h2 hk)
      · exact ih hsort_rest hv_rest h k hk q hq'

/-- Inner row loop for symbolic upper-bound verification with early break past `M * k`. -/
def checkSymUpperRow (k0 M : ℕ) (buckets : BTree (List (Form × Form))) (u1 : SymRun) :
    List SymRun → Bool
  | [] => true
  | u2 :: rest =>
    let low := Form.addK u1.l u2.l
    if Form.le k0 ⟨M, 0⟩ low then true
    else
      let high := Form.addK u1.r u2.r
      let w := xor5 u1.val u2.val
      checkSymDisjoint k0 low high (buckets.get w) &&
        checkSymUpperRow k0 M buckets u1 rest

/-- Outer loop for symbolic upper-bound verification over all ordered pairs `(u1, u2)`. -/
def checkSymUpperAux (k0 M : ℕ) (buckets : BTree (List (Form × Form))) : List SymRun → Bool
  | [] => true
  | u1 :: rest =>
    checkSymUpperRow k0 M buckets u1 (u1 :: rest) &&
      checkSymUpperAux k0 M buckets rest

theorem checkSymUpperRow_sound {k0 M : ℕ} {buckets : BTree (List (Form × Form))}
    {allRuns : List SymRun} {u1 : SymRun} {ys : List SymRun}
    (hall_wf : ∀ u ∈ allRuns, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧
      Form.le k0 u.l u.r = true ∧ Form.lt k0 u.r ⟨M, 0⟩ = true ∧ u.val < 32)
    (hb_mem : ∀ u ∈ allRuns, (u.l, u.r) ∈ buckets.get u.val)
    (hb_sort : ∀ w < 32, (buckets.get w).Pairwise (fun p q => Form.lt k0 p.2 q.1 = true) ∧
      ∀ p ∈ buckets.get w, ∃ u ∈ allRuns, u.l = p.1 ∧ u.r = p.2)
    (hu1_wf : u1.l.wf k0 = true ∧ u1.r.wf k0 = true ∧ u1.val < 32)
    (hys_wf : ∀ u ∈ ys, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧ u.val < 32)
    (hys_inc : ys.Pairwise (fun a b => Form.le k0 a.l b.l = true))
    (hcheck : checkSymUpperRow k0 M buckets u1 ys = true) :
    ∀ k, k0 ≤ k → ∀ u2 ∈ ys, ∀ u ∈ allRuns, u1.val ^^^ u2.val = u.val →
      u1.r.eval k + u2.r.eval k + k < u.l.eval k ∨ u.r.eval k < u1.l.eval k + u2.l.eval k + k := by
  induction ys with
  | nil => simp
  | cons u2 rest ih =>
    rcases List.pairwise_cons.mp hys_inc with ⟨hu2_le, hrest_inc⟩
    have hu2_wf := hys_wf u2 (List.mem_cons_self ..)
    have hrest_wf : ∀ x ∈ rest, x.l.wf k0 = true ∧ x.r.wf k0 = true ∧ x.val < 32 :=
      fun x hx => hys_wf x (List.mem_cons_of_mem u2 hx)
    simp only [checkSymUpperRow] at hcheck
    split_ifs at hcheck with hlim
    · intro k hk x hx u hu _
      have hMwf : (Form.mk M 0).wf k0 = true := by simp [Form.wf]
      have hlow_wf : (Form.addK u1.l u2.l).wf k0 = true := Form.addK_wf hu1_wf.1 hu2_wf.1
      have hM_le := Form.le_sound hMwf hlow_wf hlim hk
      rw [Form.addK_eval hu1_wf.1 hu2_wf.1 hk] at hM_le
      have hu_lt := Form.lt_sound (hall_wf u hu).2.1 hMwf (hall_wf u hu).2.2.2.1 hk
      rcases List.mem_cons.mp hx with hxu | hx'
      · subst hxu; exact Or.inr (by omega)
      · have hle := Form.le_sound hu2_wf.1 (hrest_wf x hx').1 (hu2_le x hx') hk
        exact Or.inr (by omega)
    · simp only [Bool.and_eq_true] at hcheck
      rcases hcheck with ⟨hdisj, hrest⟩
      intro k hk x hx u hu hxor
      rcases List.mem_cons.mp hx with hxu | hx'
      · subst x
        have hwx : xor5 u1.val u2.val = u.val := by rw [xor5_eq_xor hu1_wf.2.2 hu2_wf.2.2, hxor]
        have hu32 : u.val < 32 := (hall_wf u hu).2.2.2.2
        rcases hb_sort u.val hu32 with ⟨hsort, hsrc⟩
        have hv_bs : ∀ p ∈ buckets.get u.val,
            p.1.wf k0 = true ∧ p.2.wf k0 = true ∧ Form.le k0 p.1 p.2 = true := by
          intro p hp
          rcases hsrc p hp with ⟨y, hy, hy1, hy2⟩
          rw [← hy1, ← hy2]
          exact ⟨(hall_wf y hy).1, (hall_wf y hy).2.1, (hall_wf y hy).2.2.1⟩
        rw [hwx] at hdisj
        have hlow_wf := Form.addK_wf hu1_wf.1 hu2_wf.1
        have hhigh_wf := Form.addK_wf hu1_wf.2.1 hu2_wf.2.1
        have hres := checkSymDisjoint_sound hlow_wf hhigh_wf hsort hv_bs hdisj k hk
          (u.l, u.r) (hb_mem u hu)
        rw [Form.addK_eval hu1_wf.1 hu2_wf.1 hk, Form.addK_eval hu1_wf.2.1 hu2_wf.2.1 hk] at hres
        exact hres.symm
      · exact ih hrest_wf hrest_inc hrest k hk x hx' u hu hxor

theorem checkSymUpperAux_sound {k0 M : ℕ} {buckets : BTree (List (Form × Form))}
    {allRuns sub : List SymRun}
    (hall_wf : ∀ u ∈ allRuns, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧
      Form.le k0 u.l u.r = true ∧ Form.lt k0 u.r ⟨M, 0⟩ = true ∧ u.val < 32)
    (hb_mem : ∀ u ∈ allRuns, (u.l, u.r) ∈ buckets.get u.val)
    (hb_sort : ∀ w < 32, (buckets.get w).Pairwise (fun p q => Form.lt k0 p.2 q.1 = true) ∧
      ∀ p ∈ buckets.get w, ∃ u ∈ allRuns, u.l = p.1 ∧ u.r = p.2)
    (hsub_wf : ∀ u ∈ sub, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧ u.val < 32)
    (hsub_inc : sub.Pairwise (fun a b => Form.le k0 a.l b.l = true))
    (hcheck : checkSymUpperAux k0 M buckets sub = true) :
    ∀ k, k0 ≤ k → ∀ u1 ∈ sub, ∀ u2 ∈ sub, ∀ u ∈ allRuns, u1.val ^^^ u2.val = u.val →
      u1.r.eval k + u2.r.eval k + k < u.l.eval k ∨ u.r.eval k < u1.l.eval k + u2.l.eval k + k := by
  induction sub with
  | nil => simp
  | cons x rest ih =>
    rcases List.pairwise_cons.mp hsub_inc with ⟨hx_le, hrest_inc⟩
    have hx_wf := hsub_wf x (List.mem_cons_self ..)
    have hrest_wf : ∀ y ∈ rest, y.l.wf k0 = true ∧ y.r.wf k0 = true ∧ y.val < 32 :=
      fun y hy => hsub_wf y (List.mem_cons_of_mem x hy)
    simp only [checkSymUpperAux, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨hrow, htail⟩
    have hcons_inc : (x :: rest).Pairwise (fun a b => Form.le k0 a.l b.l = true) :=
      List.pairwise_cons.mpr ⟨hx_le, hrest_inc⟩
    have hrow_s := checkSymUpperRow_sound hall_wf hb_mem hb_sort hx_wf hsub_wf hcons_inc hrow
    have htail_s := ih hrest_wf hrest_inc htail
    intro k hk u1 hu1 u2 hu2 u hu hxor
    rcases List.mem_cons.mp hu1 with hu1x | hu1'
    · subst u1; exact hrow_s k hk u2 hu2 u hu hxor
    · rcases List.mem_cons.mp hu2 with hu2x | hu2'
      · subst u2
        have hsym := hrow_s k hk u1 (List.mem_cons_of_mem x hu1') u hu (by rw [Nat.xor_comm, hxor])
        rcases hsym with h1 | h2
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · exact htail_s k hk u1 hu1' u2 hu2' u hu hxor

/-- Verify that a symbolic witness chain covers `[cur(k), target(k)]` with XOR `w` for all `k ≥ k0`. -/
def checkSymChain (runTree : BTree (Option SymRun)) (k0 w : ℕ) (cur target : Form) :
    List (ℕ × ℕ) → Bool
  | [] => false
  | (p, q) :: rest =>
    match runTree.get p, runTree.get q with
    | some u1, some u2 =>
      let low := Form.addK u1.l u2.l
      if xor5 u1.val u2.val == w && Form.le k0 low cur then
        let hi := Form.addK u1.r u2.r
        if Form.le k0 target hi then true
        else if 1 ≤ hi.c then checkSymChain runTree k0 w (Form.succ hi) target rest
        else false
      else false
    | _, _ => false

theorem checkSymChain_sound {k0 : ℕ} {runs : List SymRun} {runTree : BTree (Option SymRun)}
    (htree : ∀ j u, runTree.get j = some u → u ∈ runs)
    (hwf : ∀ u ∈ runs, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧ u.val < 32)
    {w : ℕ} {cur target : Form} (hcur_wf : cur.wf k0 = true) (htgt_wf : target.wf k0 = true)
    {chain : List (ℕ × ℕ)}
    (hcheck : checkSymChain runTree k0 w cur target chain = true) :
    ∀ k, k0 ≤ k → ∀ n, cur.eval k ≤ n → n ≤ target.eval k →
      ∃ u1 ∈ runs, ∃ u2 ∈ runs,
        u1.val ^^^ u2.val = w ∧
        u1.l.eval k + u2.l.eval k + k ≤ n ∧ n ≤ u1.r.eval k + u2.r.eval k + k := by
  induction chain generalizing cur with
  | nil => cases hcheck
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    simp only [checkSymChain] at hcheck
    cases hp : runTree.get p with
    | none => rw [hp] at hcheck; cases hcheck
    | some u1 =>
      cases hq : runTree.get q with
      | none => rw [hp, hq] at hcheck; cases hcheck
      | some u2 =>
        rw [hp, hq] at hcheck
        dsimp only at hcheck
        have hu1 : u1 ∈ runs := htree p u1 hp
        have hu2 : u2 ∈ runs := htree q u2 hq
        have h1 := hwf u1 hu1
        have h2 := hwf u2 hu2
        have hlow_wf : (Form.addK u1.l u2.l).wf k0 = true := Form.addK_wf h1.1 h2.1
        have hhi_wf : (Form.addK u1.r u2.r).wf k0 = true := Form.addK_wf h1.2.1 h2.2.1
        split_ifs at hcheck with hcond hdone hhic
        · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨hxor, hlo⟩
          rw [xor5_eq_xor h1.2.2 h2.2.2] at hxor
          intro k hk n hn1 hn2
          have hlo_k := Form.le_sound hlow_wf hcur_wf hlo hk
          have hhi_k := Form.le_sound htgt_wf hhi_wf hdone hk
          rw [Form.addK_eval h1.1 h2.1 hk] at hlo_k
          rw [Form.addK_eval h1.2.1 h2.2.1 hk] at hhi_k
          exact ⟨u1, hu1, u2, hu2, hxor, by omega, by omega⟩
        · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨hxor, hlo⟩
          rw [xor5_eq_xor h1.2.2 h2.2.2] at hxor
          intro k hk n hn1 hn2
          have hlo_k := Form.le_sound hlow_wf hcur_wf hlo hk
          rw [Form.addK_eval h1.1 h2.1 hk] at hlo_k
          by_cases hnhi : n ≤ u1.r.eval k + u2.r.eval k + k
          · exact ⟨u1, hu1, u2, hu2, hxor, by omega, hnhi⟩
          · have hsucc_k : (Form.succ (Form.addK u1.r u2.r)).eval k =
                u1.r.eval k + u2.r.eval k + k + 1 := by
              rw [Form.succ_eval hhi_wf hhic hk, Form.addK_eval h1.2.1 h2.2.1 hk]
            exact ih (Form.succ_wf hhi_wf) hcheck k hk n (by omega) hn2

/-- Verify symbolic witness chains for every target value `w ∈ [wCur, v)` of run `[l, r]`. -/
def checkSymRunWits (runTree : BTree (Option SymRun)) (k0 : ℕ) (l r : Form) (wCur v : ℕ) :
    List (List (ℕ × ℕ)) → Bool
  | [] => wCur == v
  | chain :: wrest =>
    checkSymChain runTree k0 wCur l r chain &&
      checkSymRunWits runTree k0 l r (wCur + 1) v wrest

theorem checkSymRunWits_sound {k0 : ℕ} {runs : List SymRun} {runTree : BTree (Option SymRun)}
    (htree : ∀ j u, runTree.get j = some u → u ∈ runs)
    (hwf : ∀ u ∈ runs, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧ u.val < 32)
    {l r : Form} (hl : l.wf k0 = true) (hr : r.wf k0 = true) {v : ℕ} :
    ∀ (wlist : List (List (ℕ × ℕ))) (wCur : ℕ),
      checkSymRunWits runTree k0 l r wCur v wlist = true →
      ∀ k, k0 ≤ k → ∀ w, wCur ≤ w → w < v → ∀ n, l.eval k ≤ n → n ≤ r.eval k →
        ∃ u1 ∈ runs, ∃ u2 ∈ runs,
          u1.val ^^^ u2.val = w ∧
          u1.l.eval k + u2.l.eval k + k ≤ n ∧ n ≤ u1.r.eval k + u2.r.eval k + k := by
  intro wlist
  induction wlist with
  | nil =>
    intro wCur hcheck k _ w hw1 hw2
    simp only [checkSymRunWits, beq_iff_eq] at hcheck
    omega
  | cons chain wrest ih =>
    intro wCur hcheck k hk w hw1 hw2 n hn1 hn2
    simp only [checkSymRunWits, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨hch, hrest⟩
    by_cases hww : w = wCur
    · subst hww
      exact checkSymChain_sound htree hwf hl hr hch k hk n hn1 hn2
    · exact ih (wCur + 1) hrest k hk w (by omega) hw2 n hn1 hn2

/-- Verify symbolic lower-bound witnesses across all runs in lockstep. -/
def checkSymLowerAux (runTree : BTree (Option SymRun)) (k0 : ℕ) :
    List SymRun → List (List (List (ℕ × ℕ))) → Bool
  | [], [] => true
  | u :: urest, wlist :: wrest =>
    checkSymRunWits runTree k0 u.l u.r 0 u.val wlist &&
      checkSymLowerAux runTree k0 urest wrest
  | _, _ => false

theorem checkSymLowerAux_sound {k0 : ℕ} {runs : List SymRun} {runTree : BTree (Option SymRun)}
    (htree : ∀ j u, runTree.get j = some u → u ∈ runs)
    (hwf : ∀ u ∈ runs, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧ u.val < 32)
    (sub : List SymRun) (hsub : ∀ u ∈ sub, u.l.wf k0 = true ∧ u.r.wf k0 = true)
    (wits : List (List (List (ℕ × ℕ))))
    (hcheck : checkSymLowerAux runTree k0 sub wits = true) :
    ∀ k, k0 ≤ k → ∀ u ∈ sub, ∀ w < u.val, ∀ n, u.l.eval k ≤ n → n ≤ u.r.eval k →
      ∃ u1 ∈ runs, ∃ u2 ∈ runs,
        u1.val ^^^ u2.val = w ∧
        u1.l.eval k + u2.l.eval k + k ≤ n ∧ n ≤ u1.r.eval k + u2.r.eval k + k := by
  induction sub generalizing wits with
  | nil => simp
  | cons u urest ih =>
    cases wits with
    | nil => cases hcheck
    | cons wlist wrest =>
      simp only [checkSymLowerAux, Bool.and_eq_true] at hcheck
      rcases hcheck with ⟨hu, hrest⟩
      have hu_wf := hsub u (List.mem_cons_self ..)
      have hrest_wf : ∀ x ∈ urest, x.l.wf k0 = true ∧ x.r.wf k0 = true :=
        fun x hx => hsub x (List.mem_cons_of_mem u hx)
      intro k hk x hx w hw n hn1 hn2
      rcases List.mem_cons.mp hx with hxu | hx'
      · subst hxu
        exact checkSymRunWits_sound htree hwf hu_wf.1 hu_wf.2 wlist 0 hu k hk
          w (Nat.zero_le w) hw n hn1 hn2
      · exact ih hrest_wf wrest hrest k hk x hx' w hw n hn1 hn2

/-- Complete pure-kernel symbolic certificate checker valid for all `k ≥ k0` on `[0, M * k)`. -/
def checkSymCert (k0 M : ℕ) (runs : List SymRun)
    (wits : List (List (List (ℕ × ℕ)))) : Bool :=
  if checkSymPart k0 M runs then
    let runTree := buildRunTree runs
    let buckets := buildSymBuckets runs
    checkSymLowerAux runTree k0 runs wits &&
      checkSymUpperAux k0 M buckets runs
  else false

/-- Soundness of `checkSymCert`: a passing symbolic certificate proves `G k n = u.val` for
EVERY `k ≥ k0`, EVERY `n < M * k`, and EVERY symbolic run `u ∈ runs` containing `n`. -/
theorem checkSymCert_sound {k0 M : ℕ} {runs : List SymRun}
    {wits : List (List (List (ℕ × ℕ)))}
    (h : checkSymCert k0 M runs wits = true) :
    1 ≤ k0 ∧
    (∀ k, k0 ≤ k → ∀ n < M * k, ∃ u ∈ runs, u.l.eval k ≤ n ∧ n ≤ u.r.eval k) ∧
    (∀ k, k0 ≤ k → ∀ n < M * k, ∀ u ∈ runs, u.l.eval k ≤ n → n ≤ u.r.eval k → G k n = u.val) := by
  unfold checkSymCert at h
  split_ifs at h with hpart
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨hlow, hup⟩
  cases runs with
  | nil => cases hpart
  | cons u0 rest =>
    simp only [checkSymPart, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpart
    rcases hpart with ⟨⟨⟨⟨hk0, hu0l⟩, hu0r⟩, hu0v⟩, hrest⟩
    have h10_wf : (Form.mk 1 0).wf k0 = true := by simp [Form.wf]
    rcases checkSymPartAux_props k0 M ⟨1, 0⟩ rest h10_wf hrest with ⟨hrmem, hrconc, hrpw⟩
    have hM_ge_1 : 1 ≤ M := by
      cases rest with
      | nil =>
        simp only [checkSymPartAux, beq_iff_eq, Form.mk.injEq] at hrest
        omega
      | cons v vs =>
        have hv := hrmem v (List.mem_cons_self ..)
        have h1 := hv.2.2.2.1
        have h2 := hv.2.2.2.2.1
        have h3 := hv.2.2.2.2.2.1
        simp only [Form.le, Form.lt, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 h3
        omega
    have hu0_wf : u0.l.wf k0 = true ∧ u0.r.wf k0 = true ∧ Form.le k0 u0.l u0.r = true ∧
        Form.lt k0 u0.r ⟨M, 0⟩ = true ∧ u0.val < 32 := by
      rw [hu0l, hu0r, hu0v]
      simp only [Form.wf, Form.le, Form.lt, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, by omega, ⟨by omega, by omega⟩, ⟨by omega, by nlinarith⟩, by omega⟩
    have hall_wf : ∀ u ∈ u0 :: rest, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧
        Form.le k0 u.l u.r = true ∧ Form.lt k0 u.r ⟨M, 0⟩ = true ∧ u.val < 32 := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hu0_wf
      · rcases hrmem u hu' with ⟨h1, h2, _, _, h5, h6, h7⟩
        exact ⟨h1, h2, h5, h6, h7⟩
    have hall_wf3 : ∀ u ∈ u0 :: rest, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧ u.val < 32 :=
      fun u hu => ⟨(hall_wf u hu).1, (hall_wf u hu).2.1, (hall_wf u hu).2.2.2.2⟩
    have hall_val : ∀ u ∈ u0 :: rest, u.val < 32 := fun u hu => (hall_wf u hu).2.2.2.2
    have hpw_all : (u0 :: rest).Pairwise (fun a b => Form.lt k0 a.r b.l = true) := by
      refine List.pairwise_cons.mpr ⟨?_, hrpw⟩
      intro x hx
      have hx1 := (hrmem x hx).2.2.2.1
      rw [hu0r]
      simp only [Form.le, Form.lt, Bool.and_eq_true, decide_eq_true_eq] at hx1 ⊢
      omega
    have hinc_all : (u0 :: rest).Pairwise (fun a b => Form.le k0 a.l b.l = true) := by
      refine hpw_all.imp_of_mem ?_
      intro a b ha _ hlt
      have hlr := (hall_wf a ha).2.2.1
      simp only [Form.le, Form.lt, Bool.and_eq_true, decide_eq_true_eq] at hlr hlt ⊢
      omega
    have hlow_s := checkSymLowerAux_sound
      (buildRunTree_mem (u0 :: rest)) hall_wf3 (u0 :: rest)
      (fun u hu => ⟨(hall_wf u hu).1, (hall_wf u hu).2.1⟩) wits hlow
    have hup_s := checkSymUpperAux_sound
      hall_wf
      (fun u hu => buildSymBuckets_mem hall_val hu)
      (buildSymBuckets_sorted hall_val hpw_all)
      hall_wf3 hinc_all hup
    have hcov_k : ∀ k, k0 ≤ k → ∀ n < M * k,
        ∃ u ∈ u0 :: rest, u.l.eval k ≤ n ∧ n ≤ u.r.eval k := by
      intro k hk n hn
      have hpart_k := hrconc k hk
      simp only [Form.eval, one_mul, Nat.sub_zero] at hpart_k
      rcases checkConcretePartAux_props k (M * k) (rest.map (·.eval k)) hpart_k with
        ⟨_, _, hrcov_k, _⟩
      by_cases hnk : n < k
      · refine ⟨u0, List.mem_cons_self .., ?_, ?_⟩
        · rw [hu0l]; simp [Form.eval]
        · rw [hu0r]; simp [Form.eval]; omega
      · rcases hrcov_k n (by omega) hn with ⟨c, hc, hc1, hc2⟩
        rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩
        exact ⟨u, List.mem_cons_of_mem u0 hu, hc1, hc2⟩
    refine ⟨hk0, hcov_k, fun k hk => ?_⟩
    have hpart_k := hrconc k hk
    simp only [Form.eval, one_mul, Nat.sub_zero] at hpart_k
    rcases checkConcretePartAux_props k (M * k) (rest.map (·.eval k)) hpart_k with
      ⟨_, hrmem_k, _, _⟩
    let cruns := (u0 :: rest).map (·.eval k)
    have hsound := runs_sound (k := k) (limit := M * k) (by omega) cruns
      (by
        intro c hc
        rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩
        exact Form.le_sound (hall_wf u hu).1 (hall_wf u hu).2.1 (hall_wf u hu).2.2.1 hk)
      (by
        intro n hn
        rcases hcov_k k hk n hn with ⟨u, hu, h1, h2⟩
        exact ⟨u.eval k, List.mem_map.mpr ⟨u, hu, rfl⟩, h1, h2⟩)
      (by
        intro c hc n hlo _ hnk
        rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hu0v
        · have h1 := (hrmem_k (u.eval k) (List.mem_map.mpr ⟨u, hu', rfl⟩)).1
          simp only [SymRun.eval] at h1 hlo
          omega)
      (by
        intro c hc w hw n hlo hhi _
        rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩
        rcases hlow_s k hk u hu w hw n hlo hhi with ⟨u1, hu1, u2, hu2, hxor, ha, hb⟩
        exact ⟨u1.eval k, List.mem_map.mpr ⟨u1, hu1, rfl⟩,
          u2.eval k, List.mem_map.mpr ⟨u2, hu2, rfl⟩, hxor, ha, hb⟩)
      (by
        intro c1 hc1 c2 hc2 c hc hxor
        rcases List.mem_map.mp hc1 with ⟨u1, hu1, rfl⟩
        rcases List.mem_map.mp hc2 with ⟨u2, hu2, rfl⟩
        rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩
        exact hup_s k hk u1 hu1 u2 hu2 u hu hxor)
    intro n hn u hu h1 h2
    exact hsound n hn (u.eval k) (List.mem_map.mpr ⟨u, hu, rfl⟩) h1 h2

/-! ## Section 6: Symbolic Result Extractors (Zero Set and First Occurrence) -/

/-- Decidable check that the nontrivial zero runs of `runs` are exactly the singletons `zeroForms`. -/
def checkSymZeros (runs : List SymRun) (zeroForms : List Form) : Bool :=
  runs.all (fun u =>
    u.val != 0 || (u.l == ⟨0, 0⟩ && u.r == ⟨1, 1⟩) || (u.l == u.r && zeroForms.contains u.l)) &&
  zeroForms.all (fun f =>
    runs.any (fun u => u.l == f && u.r == f && u.val == 0))

theorem sym_zero_iff {k0 M : ℕ} {runs : List SymRun}
    {wits : List (List (List (ℕ × ℕ)))} {zeroForms : List Form}
    (hcert : checkSymCert k0 M runs wits = true)
    (hzero : checkSymZeros runs zeroForms = true)
    (hbounds : ∀ f ∈ zeroForms, ∀ k, k0 ≤ k → f.eval k < M * k) :
    ∀ k, k0 ≤ k → ∀ n, k ≤ n → n < M * k →
      (G k n = 0 ↔ n ∈ zeroForms.map (·.eval k)) := by
  rcases checkSymCert_sound hcert with ⟨_, hcov, hG⟩
  simp only [checkSymZeros, Bool.and_eq_true, List.all_eq_true] at hzero
  rcases hzero with ⟨hruns, hzs⟩
  intro k hk n hkn hnM
  constructor
  · intro hg0
    rcases hcov k hk n hnM with ⟨u, hu, h1, h2⟩
    have huv : u.val = 0 := by rw [← hG k hk n hnM u hu h1 h2, hg0]
    have hru := hruns u hu
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq,
      List.contains_eq_mem, decide_eq_true_eq] at hru
    rcases hru with (hne | ⟨_, hur⟩) | ⟨heq, hmem⟩
    · exact absurd huv hne
    · rw [hur] at h2
      simp only [Form.eval, one_mul] at h2
      omega
    · rw [← heq] at h2
      have hne : n = u.l.eval k := by omega
      rw [hne]
      exact List.mem_map.mpr ⟨u.l, hmem, rfl⟩
  · intro hmem
    rcases List.mem_map.mp hmem with ⟨f, hf, rfl⟩
    have hzf := hzs f hf
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hzf
    rcases hzf with ⟨u, hu, ⟨⟨hl, hr⟩, hv⟩⟩
    rw [hG k hk (f.eval k) (hbounds f hf k hk) u hu (by rw [hl]) (by rw [hr]), hv]

/-- Decidable check that `target(k)` is the exact first `n` with `G k n = v` in symbolic `runs`. -/
def checkSymFirstVal (k0 : ℕ) (runs : List SymRun) (target : Form) (v : ℕ) : Bool :=
  target.wf k0 &&
  runs.any (fun u => u.l == target && u.r.wf k0 && Form.le k0 target u.r && u.val == v) &&
  runs.all (fun u => u.val != v || (u.l.wf k0 && Form.le k0 target u.l))

theorem sym_first_val {k0 M v : ℕ} {runs : List SymRun}
    {wits : List (List (List (ℕ × ℕ)))} {target : Form}
    (hcert : checkSymCert k0 M runs wits = true)
    (hfirst : checkSymFirstVal k0 runs target v = true)
    (htgt : ∀ k, k0 ≤ k → target.eval k < M * k) :
    ∀ k, k0 ≤ k → G k (target.eval k) = v ∧ ∀ n < target.eval k, G k n ≠ v := by
  rcases checkSymCert_sound hcert with ⟨_, hcov, hG⟩
  simp only [checkSymFirstVal, Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at hfirst
  rcases hfirst with ⟨⟨htwf, ⟨u, hu, huf⟩⟩, hall⟩
  simp only [beq_iff_eq] at huf
  rcases huf with ⟨⟨⟨hl, hrwf⟩, htr⟩, hv⟩
  intro k hk
  have htlt := htgt k hk
  have hle : target.eval k ≤ u.r.eval k := Form.le_sound htwf hrwf htr hk
  refine ⟨by rw [hG k hk (target.eval k) htlt u hu (by rw [hl]) hle, hv], fun n hn => ?_⟩
  rcases hcov k hk n (by omega) with ⟨u', hu', h1, h2⟩
  rw [hG k hk n (by omega) u' hu' h1 h2]
  have hru := hall u' hu'
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true] at hru
  rcases hru with hne | ⟨hu'wf, htle⟩
  · exact hne
  · have hle' := Form.le_sound htwf hu'wf htle hk
    omega


end OctalGameTwelve
