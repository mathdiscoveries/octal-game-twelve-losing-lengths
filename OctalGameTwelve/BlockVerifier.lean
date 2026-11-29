/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OctalGameTwelve.RunVerifier

import Mathlib.Tactic

/-!
# Recursion-Safe Blocked Verifier with Literal Depth-5 Buckets and Direct Block Indexing

Avoids deep `List.cons` / `BTree.modify` nesting during pure-kernel `rfl` reduction (keeping
recursion depth ≤ 60 across all certificates with zero `set_option`):
1. Runs are partitioned into blocks of size `≤ 16` (`blocks : List (List Run)`).
2. Lower-bound witnesses reference runs directly by `(bi, ri)` block/offset pairs via `getBlockRun`
   (depth `≤ #blocks + 16 ≤ 28`, zero `BTree` construction).
3. Upper-bound value buckets are given as a literal depth-5 `BTree` (`get` takes 5 steps!),
   verified once via `BTree.allLeaves` (sortedness & well-formedness) and `checkBucketsContain`
   (completeness against `blocks`).
-/

@[expose] public section

namespace OctalGameTwelve

/-! ## Section 1: `BTree.allLeaves` and Direct Block Lookup `getBlockRun` -/

/-- Check predicate `p` on every leaf of a `BTree`. -/
def BTree.allLeaves {α : Type} (p : α → Bool) : BTree α → Bool
  | .leaf v => p v
  | .node l r => l.allLeaves p && r.allLeaves p

theorem BTree.allLeaves_get {α : Type} {p : α → Bool} {t : BTree α}
    (h : t.allLeaves p = true) (i : ℕ) : p (t.get i) = true := by
  induction t generalizing i with
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [BTree.allLeaves, Bool.and_eq_true] at h
    simp only [BTree.get]
    split_ifs
    · exact ihl h.1 (i / 2)
    · exact ihr h.2 (i / 2)

/-- Direct 2-level block/offset lookup into `blocks : List (List α)`. -/
def getBlockRun {α : Type} (blocks : List (List α)) (bi ri : ℕ) : Option α :=
  match blocks[bi]? with
  | some b => b[ri]?
  | none => none

theorem getBlockRun_mem {α : Type} {blocks : List (List α)} {bi ri : ℕ} {u : α}
    (h : getBlockRun blocks bi ri = some u) : u ∈ blocks.flatten := by
  unfold getBlockRun at h
  cases hb : blocks[bi]? with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h
    exact List.mem_flatten.mpr ⟨b, List.mem_of_getElem? hb, List.mem_of_getElem? h⟩

/-! ## Section 2: Concrete Blocked Verifier -/

/-- Check that a list of concrete intervals `(l, r)` is valid (`l ≤ r`) and strictly separated. -/
def checkSortedIntervalsC : List (ℕ × ℕ) → Bool
  | [] => true
  | (l, r) :: rest =>
    l ≤ r && match rest with
      | [] => true
      | (l2, _) :: _ => r < l2 && checkSortedIntervalsC rest

theorem checkSortedIntervalsC_sound : ∀ (bs : List (ℕ × ℕ)),
    checkSortedIntervalsC bs = true →
    bs.Pairwise (fun p q => p.2 < q.1) ∧ ∀ p ∈ bs, p.1 ≤ p.2 := by
  intro bs
  induction bs with
  | nil => intro _; exact ⟨List.Pairwise.nil, by simp⟩
  | cons p rest ih =>
    rcases p with ⟨l, r⟩
    cases rest with
    | nil =>
      intro h
      simp only [checkSortedIntervalsC, Bool.and_true, decide_eq_true_eq] at h
      exact ⟨List.pairwise_singleton _ _, fun q hq => by
        simp only [List.mem_singleton] at hq; rw [hq]; exact h⟩
    | cons p2 rest2 =>
      rcases p2 with ⟨l2, r2⟩
      intro h
      rw [checkSortedIntervalsC] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨hlr, hrl2, hrest⟩
      rcases ih hrest with ⟨hpw, hval⟩
      have hl2r2 : l2 ≤ r2 := hval (l2, r2) (List.mem_cons_self ..)
      refine ⟨List.pairwise_cons.mpr ⟨?_, hpw⟩, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hrl2
        · have hlt := (List.pairwise_cons.mp hpw).1 q hq'
          omega
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hlr
        · exact hval q hq'

/-- Check that a concrete literal bucket tree contains every run of `blocks` in its value bucket. -/
def checkConcreteBucketsContain (buckets : BTree (List (ℕ × ℕ)))
    (blocks : List (List CRun)) : Bool :=
  blocks.all (fun b => b.all (fun u => (buckets.get u.val).contains (u.l, u.r)))

theorem checkConcreteBucketsContain_sound {buckets : BTree (List (ℕ × ℕ))}
    {blocks : List (List CRun)} (h : checkConcreteBucketsContain buckets blocks = true) :
    ∀ u ∈ blocks.flatten, (u.l, u.r) ∈ buckets.get u.val := by
  simp only [checkConcreteBucketsContain, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq] at h
  intro u hu
  rcases List.mem_flatten.mp hu with ⟨b, hb, hub⟩
  exact h b hb u hub

/-- Check one concrete partition block, returning the next cursor on success. -/
def checkConcretePartBlock (cur : ℕ) : List CRun → Option ℕ
  | [] => some cur
  | u :: rest =>
    if u.l == cur && u.l ≤ u.r && u.val < 32 then checkConcretePartBlock (u.r + 1) rest
    else none

/-- Check concrete partition blocks starting at `cur` and ending at `limit`. -/
def checkConcretePartBlocksAux (cur limit : ℕ) : List (List CRun) → Bool
  | [] => cur == limit
  | b :: rest =>
    match checkConcretePartBlock cur b with
    | some nxt => checkConcretePartBlocksAux nxt limit rest
    | none => false

/-- Check concrete blocked partition of `[0, limit)` starting with base run `⟨0, k - 1, 0⟩`. -/
def checkConcretePartBlocks (k limit : ℕ) : List (List CRun) → Bool
  | [] => false
  | [] :: _ => false
  | (u :: b0) :: rest =>
    0 < k && u.l == 0 && u.r == k - 1 && u.val == 0 &&
    checkConcretePartBlocksAux k limit (b0 :: rest)

theorem checkConcretePartBlock_append (cur limit : ℕ) (b rest : List CRun) (nxt : ℕ)
    (hb : checkConcretePartBlock cur b = some nxt)
    (hrest : checkConcretePartAux nxt limit rest = true) :
    checkConcretePartAux cur limit (b ++ rest) = true := by
  induction b generalizing cur with
  | nil =>
    simp only [checkConcretePartBlock, Option.some.injEq] at hb
    subst hb; exact hrest
  | cons u us ih =>
    simp only [checkConcretePartBlock] at hb
    split_ifs at hb with hc
    simp only [List.cons_append, checkConcretePartAux, Bool.and_eq_true]
    simp only [Bool.and_eq_true] at hc
    exact ⟨hc, ih (u.r + 1) hb⟩

theorem checkConcretePartBlocksAux_sound (cur limit : ℕ) (blocks : List (List CRun))
    (h : checkConcretePartBlocksAux cur limit blocks = true) :
    checkConcretePartAux cur limit blocks.flatten = true := by
  induction blocks generalizing cur with
  | nil => exact h
  | cons b rest ih =>
    simp only [checkConcretePartBlocksAux] at h
    cases hb : checkConcretePartBlock cur b with
    | none => rw [hb] at h; cases h
    | some nxt =>
      rw [hb] at h
      exact checkConcretePartBlock_append cur limit b rest.flatten nxt hb (ih nxt h)

theorem checkConcretePartBlocks_sound (k limit : ℕ) (blocks : List (List CRun))
    (h : checkConcretePartBlocks k limit blocks = true) :
    checkConcretePart k limit blocks.flatten = true := by
  cases blocks with
  | nil => cases h
  | cons b0 rest =>
    cases b0 with
    | nil => cases h
    | cons u us =>
      simp only [checkConcretePartBlocks, Bool.and_eq_true] at h
      rcases h with ⟨hbase, haux⟩
      simp only [List.flatten_cons, List.cons_append, checkConcretePart, Bool.and_eq_true]
      exact ⟨hbase, checkConcretePartBlocksAux_sound k limit (us :: rest) haux⟩

/-- Concrete witness chain checker using direct 2-level `(bi, ri)` block/offset indexing. -/
def checkConcreteChainB (blocks : List (List CRun)) (k w cur target : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => false
  | (bi1, ri1, bi2, ri2) :: rest =>
    match getBlockRun blocks bi1 ri1, getBlockRun blocks bi2 ri2 with
    | some u1, some u2 =>
      if xor5 u1.val u2.val == w && u1.l + u2.l + k ≤ cur then
        let hi := u1.r + u2.r + k
        if target ≤ hi then true
        else checkConcreteChainB blocks k w (hi + 1) target rest
      else false
    | _, _ => false

theorem checkConcreteChainB_sound {blocks : List (List CRun)}
    (hval : ∀ u ∈ blocks.flatten, u.val < 32)
    {k w cur target : ℕ} {chain : List (ℕ × ℕ × ℕ × ℕ)}
    (hcheck : checkConcreteChainB blocks k w cur target chain = true) :
    ∀ n, cur ≤ n → n ≤ target →
      ∃ u1 ∈ blocks.flatten, ∃ u2 ∈ blocks.flatten,
        u1.val ^^^ u2.val = w ∧ u1.l + u2.l + k ≤ n ∧ n ≤ u1.r + u2.r + k := by
  induction chain generalizing cur with
  | nil => cases hcheck
  | cons item rest ih =>
    rcases item with ⟨bi1, ri1, bi2, ri2⟩
    simp only [checkConcreteChainB] at hcheck
    cases hp : getBlockRun blocks bi1 ri1 with
    | none => rw [hp] at hcheck; cases hcheck
    | some u1 =>
      cases hq : getBlockRun blocks bi2 ri2 with
      | none => rw [hp, hq] at hcheck; cases hcheck
      | some u2 =>
        rw [hp, hq] at hcheck
        dsimp only at hcheck
        have hu1 : u1 ∈ blocks.flatten := getBlockRun_mem hp
        have hu2 : u2 ∈ blocks.flatten := getBlockRun_mem hq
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

def checkConcreteRunWitsB (blocks : List (List CRun)) (k l r wCur v : ℕ) :
    List (List (ℕ × ℕ × ℕ × ℕ)) → Bool
  | [] => wCur == v
  | chain :: wrest =>
    checkConcreteChainB blocks k wCur l r chain &&
      checkConcreteRunWitsB blocks k l r (wCur + 1) v wrest

theorem checkConcreteRunWitsB_sound {blocks : List (List CRun)}
    (hval : ∀ u ∈ blocks.flatten, u.val < 32)
    {k l r v : ℕ} :
    ∀ (wlist : List (List (ℕ × ℕ × ℕ × ℕ))) (wCur : ℕ),
      checkConcreteRunWitsB blocks k l r wCur v wlist = true →
      ∀ w, wCur ≤ w → w < v → ∀ n, l ≤ n → n ≤ r →
        ∃ u1 ∈ blocks.flatten, ∃ u2 ∈ blocks.flatten,
          u1.val ^^^ u2.val = w ∧ u1.l + u2.l + k ≤ n ∧ n ≤ u1.r + u2.r + k := by
  intro wlist
  induction wlist with
  | nil =>
    intro wCur hcheck w hw1 hw2
    simp only [checkConcreteRunWitsB, beq_iff_eq] at hcheck
    omega
  | cons chain wrest ih =>
    intro wCur hcheck w hw1 hw2 n hn1 hn2
    simp only [checkConcreteRunWitsB, Bool.and_eq_true] at hcheck
    by_cases hww : w = wCur
    · subst hww; exact checkConcreteChainB_sound hval hcheck.1 n hn1 hn2
    · exact ih (wCur + 1) hcheck.2 w (by omega) hw2 n hn1 hn2

def checkConcreteLowerBlockB (blocks : List (List CRun)) (k : ℕ) :
    List CRun → List (List (List (ℕ × ℕ × ℕ × ℕ))) → Bool
  | [], [] => true
  | u :: urest, wlist :: wrest =>
    checkConcreteRunWitsB blocks k u.l u.r 0 u.val wlist &&
      checkConcreteLowerBlockB blocks k urest wrest
  | _, _ => false

theorem checkConcreteLowerBlockB_sound {blocks : List (List CRun)}
    (hval : ∀ u ∈ blocks.flatten, u.val < 32)
    {k : ℕ} (sub : List CRun) (wits : List (List (List (ℕ × ℕ × ℕ × ℕ))))
    (hcheck : checkConcreteLowerBlockB blocks k sub wits = true) :
    ∀ u ∈ sub, ∀ w < u.val, ∀ n, u.l ≤ n → n ≤ u.r →
      ∃ u1 ∈ blocks.flatten, ∃ u2 ∈ blocks.flatten,
        u1.val ^^^ u2.val = w ∧ u1.l + u2.l + k ≤ n ∧ n ≤ u1.r + u2.r + k := by
  induction sub generalizing wits with
  | nil => simp
  | cons u urest ih =>
    cases wits with
    | nil => cases hcheck
    | cons wlist wrest =>
      simp only [checkConcreteLowerBlockB, Bool.and_eq_true] at hcheck
      intro x hx w hw n hn1 hn2
      rcases List.mem_cons.mp hx with hxu | hx'
      · subst x
        exact checkConcreteRunWitsB_sound hval wlist 0 hcheck.1 w (Nat.zero_le w) hw n hn1 hn2
      · exact ih wrest hcheck.2 x hx' w hw n hn1 hn2

def checkConcreteLowerBlocksB (allBlocks : List (List CRun)) (k : ℕ) :
    List (List CRun) → List (List (List (List (ℕ × ℕ × ℕ × ℕ)))) → Bool
  | [], [] => true
  | b :: brest, wb :: wbrest =>
    checkConcreteLowerBlockB allBlocks k b wb &&
      checkConcreteLowerBlocksB allBlocks k brest wbrest
  | _, _ => false

theorem checkConcreteLowerBlocksB_sound {allBlocks : List (List CRun)}
    (hval : ∀ u ∈ allBlocks.flatten, u.val < 32)
    {k : ℕ} (blocks : List (List CRun)) (witBlocks : List (List (List (List (ℕ × ℕ × ℕ × ℕ)))))
    (h : checkConcreteLowerBlocksB allBlocks k blocks witBlocks = true) :
    ∀ u ∈ blocks.flatten, ∀ w < u.val, ∀ n, u.l ≤ n → n ≤ u.r →
      ∃ u1 ∈ allBlocks.flatten, ∃ u2 ∈ allBlocks.flatten,
        u1.val ^^^ u2.val = w ∧ u1.l + u2.l + k ≤ n ∧ n ≤ u1.r + u2.r + k := by
  induction blocks generalizing witBlocks with
  | nil => simp
  | cons b brest ih =>
    cases witBlocks with
    | nil => cases h
    | cons wb wbrest =>
      simp only [checkConcreteLowerBlocksB, Bool.and_eq_true] at h
      intro u hu w hw n h1 h2
      simp only [List.flatten_cons, List.mem_append] at hu
      rcases hu with hub | hurest
      · exact checkConcreteLowerBlockB_sound hval b wb h.1 u hub w hw n h1 h2
      · exact ih wbrest h.2 u hurest w hw n h1 h2

/-- Concrete upper-bound row check with literal bucket soundness (no `hsrc` needed). -/
theorem checkConcreteUpperRow_sound' {limit k : ℕ} {buckets : BTree (List (ℕ × ℕ))}
    {allRuns : List CRun} {u1 : CRun} {ys : List CRun}
    (hall_lr : ∀ u ∈ allRuns, u.l ≤ u.r ∧ u.r < limit)
    (hb_mem : ∀ u ∈ allRuns, (u.l, u.r) ∈ buckets.get u.val)
    (hb_sorted : buckets.allLeaves checkSortedIntervalsC = true)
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
      · subst x; exact Or.inr (by omega)
      · have hle := hu2_le x hx'; exact Or.inr (by omega)
    · simp only [Bool.and_eq_true] at hcheck
      rcases hcheck with ⟨hdisj, hrest⟩
      intro x hx u hu hxor
      rcases List.mem_cons.mp hx with hxu | hx'
      · subst x
        have hwx : xor5 u1.val u2.val = u.val := by rw [xor5_eq_xor hu1_val hu2_val, hxor]
        rcases checkSortedIntervalsC_sound (buckets.get u.val)
          (BTree.allLeaves_get hb_sorted u.val) with ⟨hsort, hv_bs⟩
        rw [hwx] at hdisj
        exact (checkConcreteDisjoint_sound hsort hv_bs hdisj (u.l, u.r) (hb_mem u hu)).symm
      · exact ih hrest_val hrest_inc hrest x hx' u hu hxor

def checkConcreteUpperBlockRow (limit k : ℕ) (buckets : BTree (List (ℕ × ℕ))) (u1 : CRun) :
    List (List CRun) → Bool
  | [] => true
  | [] :: rest => checkConcreteUpperBlockRow limit k buckets u1 rest
  | (u2 :: b2rest) :: rest =>
    if limit ≤ u1.l + u2.l + k then true
    else
      checkConcreteUpperRow limit k buckets u1 (u2 :: b2rest) &&
        checkConcreteUpperBlockRow limit k buckets u1 rest

def checkConcreteUpperBlock (limit k : ℕ) (buckets : BTree (List (ℕ × ℕ)))
    (bRest : List (List CRun)) : List CRun → Bool
  | [] => true
  | u1 :: rest =>
    checkConcreteUpperRow limit k buckets u1 (u1 :: rest) &&
      checkConcreteUpperBlockRow limit k buckets u1 bRest &&
      checkConcreteUpperBlock limit k buckets bRest rest

def checkConcreteUpperBlocks (limit k : ℕ) (buckets : BTree (List (ℕ × ℕ))) :
    List (List CRun) → Bool
  | [] => true
  | b :: rest =>
    checkConcreteUpperBlock limit k buckets rest b &&
      checkConcreteUpperBlocks limit k buckets rest

theorem checkConcreteUpperBlockRow_sound {limit k : ℕ} {buckets : BTree (List (ℕ × ℕ))}
    {allRuns : List CRun} {u1 : CRun} {bRest : List (List CRun)}
    (hall_lr : ∀ u ∈ allRuns, u.l ≤ u.r ∧ u.r < limit)
    (hb_mem : ∀ u ∈ allRuns, (u.l, u.r) ∈ buckets.get u.val)
    (hb_sorted : buckets.allLeaves checkSortedIntervalsC = true)
    (hu1_val : u1.val < 32)
    (hbr_val : ∀ u ∈ bRest.flatten, u.val < 32)
    (hbr_inc : bRest.flatten.Pairwise (fun a b => a.l ≤ b.l))
    (hcheck : checkConcreteUpperBlockRow limit k buckets u1 bRest = true) :
    ∀ u2 ∈ bRest.flatten, ∀ u ∈ allRuns, u1.val ^^^ u2.val = u.val →
      u1.r + u2.r + k < u.l ∨ u.r < u1.l + u2.l + k := by
  induction bRest with
  | nil => simp
  | cons b2 rest ih =>
    cases b2 with
    | nil =>
      simp only [List.flatten_cons, List.nil_append] at hbr_val hbr_inc ⊢
      exact ih hbr_val hbr_inc hcheck
    | cons u2 b2rest =>
      simp only [List.flatten_cons, List.cons_append] at hbr_val hbr_inc ⊢
      rcases List.pairwise_cons.mp hbr_inc with ⟨hu2_le, htail_inc⟩
      have hb2_inc : (u2 :: b2rest).Pairwise (fun a b => a.l ≤ b.l) :=
        List.pairwise_cons.mpr ⟨fun x hx => hu2_le x (List.mem_append_left _ hx),
          (List.pairwise_append.mp htail_inc).1⟩
      have hrest_inc : rest.flatten.Pairwise (fun a b => a.l ≤ b.l) :=
        (List.pairwise_append.mp htail_inc).2.1
      have hb2_val : ∀ x ∈ u2 :: b2rest, x.val < 32 := fun x hx =>
        hbr_val x (by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ hx'))
      have hrest_val : ∀ x ∈ rest.flatten, x.val < 32 := fun x hx =>
        hbr_val x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
      simp only [checkConcreteUpperBlockRow] at hcheck
      split_ifs at hcheck with hlim
      · intro x hx u hu _
        have hu_lt := (hall_lr u hu).2
        rcases List.mem_cons.mp hx with hxu | hx'
        · subst x; exact Or.inr (by omega)
        · have hle := hu2_le x hx'; exact Or.inr (by omega)
      · simp only [Bool.and_eq_true] at hcheck
        have hrow_s := checkConcreteUpperRow_sound' hall_lr hb_mem hb_sorted
          hu1_val hb2_val hb2_inc hcheck.1
        have hih := ih hrest_val hrest_inc hcheck.2
        intro x hx u hu hxor
        rcases List.mem_cons.mp hx with hxu | hx'
        · subst x; exact hrow_s u2 (List.mem_cons_self ..) u hu hxor
        · rcases List.mem_append.mp hx' with hx1 | hx2
          · exact hrow_s x (List.mem_cons_of_mem _ hx1) u hu hxor
          · exact hih x hx2 u hu hxor

theorem checkConcreteUpperBlock_sound {limit k : ℕ} {buckets : BTree (List (ℕ × ℕ))}
    {allRuns : List CRun} {b : List CRun} {bRest : List (List CRun)}
    (hall_lr : ∀ u ∈ allRuns, u.l ≤ u.r ∧ u.r < limit)
    (hb_mem : ∀ u ∈ allRuns, (u.l, u.r) ∈ buckets.get u.val)
    (hb_sorted : buckets.allLeaves checkSortedIntervalsC = true)
    (hb_val : ∀ u ∈ b, u.val < 32)
    (hbr_val : ∀ u ∈ bRest.flatten, u.val < 32)
    (hb_inc : b.Pairwise (fun a b => a.l ≤ b.l))
    (hbr_inc : bRest.flatten.Pairwise (fun a b => a.l ≤ b.l))
    (hcheck : checkConcreteUpperBlock limit k buckets bRest b = true) :
    (∀ u1 ∈ b, ∀ u2 ∈ b, ∀ u ∈ allRuns, u1.val ^^^ u2.val = u.val →
      u1.r + u2.r + k < u.l ∨ u.r < u1.l + u2.l + k) ∧
    (∀ u1 ∈ b, ∀ u2 ∈ bRest.flatten, ∀ u ∈ allRuns, u1.val ^^^ u2.val = u.val →
      u1.r + u2.r + k < u.l ∨ u.r < u1.l + u2.l + k) := by
  induction b with
  | nil => simp
  | cons x rest ih =>
    rcases List.pairwise_cons.mp hb_inc with ⟨hx_le, hrest_inc⟩
    have hx_val : x.val < 32 := hb_val x (List.mem_cons_self ..)
    have hrest_val : ∀ y ∈ rest, y.val < 32 := fun y hy => hb_val y (List.mem_cons_of_mem x hy)
    simp only [checkConcreteUpperBlock, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨⟨hrow, hbr⟩, htail⟩
    have hcons_inc : (x :: rest).Pairwise (fun a b => a.l ≤ b.l) :=
      List.pairwise_cons.mpr ⟨hx_le, hrest_inc⟩
    have hrow_s := checkConcreteUpperRow_sound' hall_lr hb_mem hb_sorted
      hx_val hb_val hcons_inc hrow
    have hbr_s := checkConcreteUpperBlockRow_sound hall_lr hb_mem hb_sorted
      hx_val hbr_val hbr_inc hbr
    rcases ih hrest_val hrest_inc htail with ⟨ht1, ht2⟩
    refine ⟨?_, ?_⟩
    · intro u1 hu1 u2 hu2 u hu hxor
      rcases List.mem_cons.mp hu1 with hu1x | hu1'
      · subst u1; exact hrow_s u2 hu2 u hu hxor
      · rcases List.mem_cons.mp hu2 with hu2x | hu2'
        · subst u2
          have hsym := hrow_s u1 (List.mem_cons_of_mem x hu1') u hu (by rw [Nat.xor_comm, hxor])
          rcases hsym with h1 | h2
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        · exact ht1 u1 hu1' u2 hu2' u hu hxor
    · intro u1 hu1 u2 hu2 u hu hxor
      rcases List.mem_cons.mp hu1 with hu1x | hu1'
      · subst u1; exact hbr_s u2 hu2 u hu hxor
      · exact ht2 u1 hu1' u2 hu2 u hu hxor

theorem checkConcreteUpperBlocks_sound {limit k : ℕ} {buckets : BTree (List (ℕ × ℕ))}
    {allRuns : List CRun} {blocks : List (List CRun)}
    (hall_lr : ∀ u ∈ allRuns, u.l ≤ u.r ∧ u.r < limit)
    (hb_mem : ∀ u ∈ allRuns, (u.l, u.r) ∈ buckets.get u.val)
    (hb_sorted : buckets.allLeaves checkSortedIntervalsC = true)
    (hsub_val : ∀ u ∈ blocks.flatten, u.val < 32)
    (hsub_inc : blocks.flatten.Pairwise (fun a b => a.l ≤ b.l))
    (hcheck : checkConcreteUpperBlocks limit k buckets blocks = true) :
    ∀ u1 ∈ blocks.flatten, ∀ u2 ∈ blocks.flatten, ∀ u ∈ allRuns, u1.val ^^^ u2.val = u.val →
      u1.r + u2.r + k < u.l ∨ u.r < u1.l + u2.l + k := by
  induction blocks with
  | nil => simp
  | cons b rest ih =>
    simp only [List.flatten_cons] at hsub_val hsub_inc ⊢
    have hb_val : ∀ u ∈ b, u.val < 32 := fun u hu => hsub_val u (List.mem_append_left _ hu)
    have hr_val : ∀ u ∈ rest.flatten, u.val < 32 :=
      fun u hu => hsub_val u (List.mem_append_right _ hu)
    have hpw := List.pairwise_append.mp hsub_inc
    simp only [checkConcreteUpperBlocks, Bool.and_eq_true] at hcheck
    rcases checkConcreteUpperBlock_sound hall_lr hb_mem hb_sorted
      hb_val hr_val hpw.1 hpw.2.1 hcheck.1 with ⟨hbb, hbr⟩
    have hrr := ih hr_val hpw.2.1 hcheck.2
    intro u1 hu1 u2 hu2 u hu hxor
    rcases List.mem_append.mp hu1 with hu1b | hu1r <;> rcases List.mem_append.mp hu2 with hu2b | hu2r
    · exact hbb u1 hu1b u2 hu2b u hu hxor
    · exact hbr u1 hu1b u2 hu2r u hu hxor
    · have hsym := hbr u2 hu2b u1 hu1r u hu (by rw [Nat.xor_comm, hxor])
      rcases hsym with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · exact hrr u1 hu1r u2 hu2r u hu hxor

/-- Complete blocked concrete certificate soundness theorem. -/
theorem checkConcreteBlocksB_sound {k limit : ℕ} {blocks : List (List CRun)}
    {buckets : BTree (List (ℕ × ℕ))}
    {witBlocks : List (List (List (List (ℕ × ℕ × ℕ × ℕ))))}
    (hpart : checkConcretePartBlocks k limit blocks = true)
    (hbsort : buckets.allLeaves checkSortedIntervalsC = true)
    (hbmem : checkConcreteBucketsContain buckets blocks = true)
    (hlow : checkConcreteLowerBlocksB blocks k blocks witBlocks = true)
    (hup : checkConcreteUpperBlocks limit k buckets blocks = true) :
    0 < k ∧
    (∀ n < limit, ∃ u ∈ blocks.flatten, u.l ≤ n ∧ n ≤ u.r) ∧
    (∀ n < limit, ∀ u ∈ blocks.flatten, u.l ≤ n → n ≤ u.r → G k n = u.val) := by
  have hpart_flat := checkConcretePartBlocks_sound k limit blocks hpart
  cases hflat : blocks.flatten with
  | nil => rw [hflat] at hpart_flat; cases hpart_flat
  | cons u0 rest =>
    rw [hflat] at hpart_flat
    simp only [checkConcretePart, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpart_flat
    rcases hpart_flat with ⟨⟨⟨⟨hk, hu0l⟩, hu0r⟩, hu0v⟩, hrest⟩
    rcases checkConcretePartAux_props k limit rest hrest with ⟨hkle, hrmem, hrcov, hrpw⟩
    have hall_val : ∀ u ∈ blocks.flatten, u.val < 32 := by
      rw [hflat]
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · omega
      · exact (hrmem u hu').2.2.2
    have hall_lr : ∀ u ∈ blocks.flatten, u.l ≤ u.r ∧ u.r < limit := by
      rw [hflat]
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · omega
      · exact ⟨(hrmem u hu').2.1, (hrmem u hu').2.2.1⟩
    have hpw_all : blocks.flatten.Pairwise (fun a b => a.r < b.l) := by
      rw [hflat]
      refine List.pairwise_cons.mpr ⟨?_, hrpw⟩
      intro x hx
      have := (hrmem x hx).1
      omega
    have hinc_all : blocks.flatten.Pairwise (fun a b => a.l ≤ b.l) := by
      refine hpw_all.imp_of_mem ?_
      intro a b ha _ hlt
      have := (hall_lr a ha).1
      omega
    have hcov_all : ∀ n < limit, ∃ u ∈ blocks.flatten, u.l ≤ n ∧ n ≤ u.r := by
      rw [hflat]
      intro n hn
      by_cases hnk : n < k
      · exact ⟨u0, List.mem_cons_self .., by omega, by omega⟩
      · rcases hrcov n (by omega) hn with ⟨u, hu, hu1, hu2⟩
        exact ⟨u, List.mem_cons_of_mem u0 hu, hu1, hu2⟩
    have hbase : ∀ u ∈ blocks.flatten, ∀ n, u.l ≤ n → n ≤ u.r → n < k → u.val = 0 := by
      rw [hflat]
      intro u hu n hlo _ hnk
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hu0v
      · have := (hrmem u hu').1; omega
    have hlow_s := checkConcreteLowerBlocksB_sound hall_val blocks witBlocks hlow
    have hup_s := checkConcreteUpperBlocks_sound
      hall_lr (checkConcreteBucketsContain_sound hbmem) hbsort hall_val hinc_all hup
    rw [← hflat]
    refine ⟨hk, hcov_all, runs_sound hk blocks.flatten
      (fun u hu => (hall_lr u hu).1) hcov_all hbase
      (fun u hu w hw n h1 h2 _ => hlow_s u hu w hw n h1 h2) hup_s⟩

/-- Blocked concrete zero-set check. -/
def checkConcreteZerosBlocks (k bound : ℕ) (blocks : List (List CRun)) (zeros : List ℕ) : Bool :=
  blocks.all (fun b => b.all (fun u =>
    u.val != 0 || u.r < k || bound < u.l || (u.l == u.r && zeros.contains u.l))) &&
  zeros.all (fun z =>
    k ≤ z && z ≤ bound &&
      blocks.any (fun b => b.any (fun u => u.l ≤ z && z ≤ u.r && u.val == 0)))

theorem concreteBlocks_zero_iff {k limit bound : ℕ} {blocks : List (List CRun)}
    (hcov : ∀ n < limit, ∃ u ∈ blocks.flatten, u.l ≤ n ∧ n ≤ u.r)
    (hG : ∀ n < limit, ∀ u ∈ blocks.flatten, u.l ≤ n → n ≤ u.r → G k n = u.val)
    {zeros : List ℕ} (hbnd : bound < limit)
    (hzero : checkConcreteZerosBlocks k bound blocks zeros = true) :
    ∀ n, k ≤ n → n ≤ bound → (G k n = 0 ↔ n ∈ zeros) := by
  simp only [checkConcreteZerosBlocks, Bool.and_eq_true, List.all_eq_true] at hzero
  rcases hzero with ⟨hruns, hzs⟩
  intro n hlo hhi
  constructor
  · intro hg0
    rcases hcov n (by omega) with ⟨u, hu, hu1, hu2⟩
    have huv : u.val = 0 := by rw [← hG n (by omega) u hu hu1 hu2, hg0]
    rcases List.mem_flatten.mp hu with ⟨b, hb, hub⟩
    have hru := hruns b hb u hub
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
    rcases hz with ⟨⟨_, _⟩, ⟨b, hb, ⟨u, hub, ⟨⟨hu1, hu2⟩, huv⟩⟩⟩⟩
    rw [hG n (by omega) u (List.mem_flatten.mpr ⟨b, hb, hub⟩) hu1 hu2, huv]

/-- Blocked concrete first-occurrence check. -/
def checkConcreteFirstValBlocks (blocks : List (List CRun)) (target v : ℕ) : Bool :=
  blocks.any (fun b => b.any (fun u => u.l ≤ target && target ≤ u.r && u.val == v)) &&
  blocks.all (fun b => b.all (fun u => u.val != v || target ≤ u.l))

theorem concreteBlocks_first_val {k limit target v : ℕ} {blocks : List (List CRun)}
    (hcov : ∀ n < limit, ∃ u ∈ blocks.flatten, u.l ≤ n ∧ n ≤ u.r)
    (hG : ∀ n < limit, ∀ u ∈ blocks.flatten, u.l ≤ n → n ≤ u.r → G k n = u.val)
    (htgt : target < limit)
    (hfirst : checkConcreteFirstValBlocks blocks target v = true) :
    G k target = v ∧ ∀ n < target, G k n ≠ v := by
  simp only [checkConcreteFirstValBlocks, Bool.and_eq_true, List.any_eq_true,
    List.all_eq_true] at hfirst
  rcases hfirst with ⟨⟨b, hb, ⟨u, hub, hut⟩⟩, hall⟩
  simp only [decide_eq_true_eq, beq_iff_eq] at hut
  refine ⟨by rw [hG target htgt u (List.mem_flatten.mpr ⟨b, hb, hub⟩) hut.1.1 hut.1.2, hut.2],
    fun n hn => ?_⟩
  rcases hcov n (by omega) with ⟨u', hu', h1, h2⟩
  rw [hG n (by omega) u' hu' h1 h2]
  rcases List.mem_flatten.mp hu' with ⟨b', hb', hu'b⟩
  have hru := hall b' hb' u' hu'b
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hru
  rcases hru with hne | hge
  · exact hne
  · omega

/-- Blocked concrete point evaluation check. -/
def checkConcreteEvalBlocks (blocks : List (List CRun)) (n v : ℕ) : Bool :=
  blocks.any (fun b => b.any (fun u => u.l ≤ n && n ≤ u.r && u.val == v))

theorem concreteBlocks_eval_eq {k limit n v : ℕ} {blocks : List (List CRun)}
    (hG : ∀ n < limit, ∀ u ∈ blocks.flatten, u.l ≤ n → n ≤ u.r → G k n = u.val)
    (hn : n < limit)
    (heval : checkConcreteEvalBlocks blocks n v = true) :
    G k n = v := by
  simp only [checkConcreteEvalBlocks, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at heval
  rcases heval with ⟨b, hb, ⟨u, hub, ⟨⟨h1, h2⟩, hv⟩⟩⟩
  rw [hG n hn u (List.mem_flatten.mpr ⟨b, hb, hub⟩) h1 h2, hv]

/-! ## Section 3: Symbolic Blocked Verifier -/

/-- Check that a list of symbolic intervals `(l, r)` is well-formed (`wf k0`), valid (`l ≤ r`),
and strictly separated (`r_i < l_{i+1}` for all `k ≥ k0`). -/
def checkSortedIntervalsS (k0 : ℕ) : List (Form × Form) → Bool
  | [] => true
  | (l, r) :: rest =>
    l.wf k0 && r.wf k0 && Form.le k0 l r && match rest with
      | [] => true
      | (l2, _) :: _ => Form.lt k0 r l2 && checkSortedIntervalsS k0 rest

theorem checkSortedIntervalsS_sound (k0 : ℕ) : ∀ (bs : List (Form × Form)),
    checkSortedIntervalsS k0 bs = true →
    bs.Pairwise (fun p q => Form.lt k0 p.2 q.1 = true) ∧
    ∀ p ∈ bs, p.1.wf k0 = true ∧ p.2.wf k0 = true ∧ Form.le k0 p.1 p.2 = true := by
  intro bs
  induction bs with
  | nil => intro _; exact ⟨List.Pairwise.nil, by simp⟩
  | cons p rest ih =>
    rcases p with ⟨l, r⟩
    cases rest with
    | nil =>
      intro h
      simp only [checkSortedIntervalsS, Bool.and_true, Bool.and_eq_true] at h
      exact ⟨List.pairwise_singleton _ _, fun q hq => by
        simp only [List.mem_singleton] at hq; rw [hq]; exact ⟨h.1.1, h.1.2, h.2⟩⟩
    | cons p2 rest2 =>
      rcases p2 with ⟨l2, r2⟩
      intro h
      rw [checkSortedIntervalsS] at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨hlwf, hrwf⟩, hlr⟩, hrl2, hrest⟩
      rcases ih hrest with ⟨hpw, hval⟩
      have hl2r2 := (hval (l2, r2) (List.mem_cons_self ..)).2.2
      refine ⟨List.pairwise_cons.mpr ⟨?_, hpw⟩, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hrl2
        · have hlt := (List.pairwise_cons.mp hpw).1 q hq'
          simp only [Form.le, Form.lt, Bool.and_eq_true, decide_eq_true_eq] at hrl2 hl2r2 hlt ⊢
          omega
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨hlwf, hrwf, hlr⟩
        · exact hval q hq'

/-- Check that a symbolic literal bucket tree contains every run of `blocks` in its value bucket. -/
def checkSymBucketsContain (buckets : BTree (List (Form × Form)))
    (blocks : List (List SymRun)) : Bool :=
  blocks.all (fun b => b.all (fun u => (buckets.get u.val).contains (u.l, u.r)))

theorem checkSymBucketsContain_sound {buckets : BTree (List (Form × Form))}
    {blocks : List (List SymRun)} (h : checkSymBucketsContain buckets blocks = true) :
    ∀ u ∈ blocks.flatten, (u.l, u.r) ∈ buckets.get u.val := by
  simp only [checkSymBucketsContain, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq] at h
  intro u hu
  rcases List.mem_flatten.mp hu with ⟨b, hb, hub⟩
  exact h b hb u hub

def checkSymPartBlock (k0 : ℕ) (cur : Form) : List SymRun → Option Form
  | [] => some cur
  | u :: rest =>
    if u.l == cur && u.l.wf k0 && u.r.wf k0 && 1 ≤ u.r.c &&
        Form.le k0 u.l u.r && u.val < 32 then
      checkSymPartBlock k0 (Form.succ u.r) rest
    else none

def checkSymPartBlocksAux (k0 M : ℕ) (cur : Form) : List (List SymRun) → Bool
  | [] => cur == ⟨M, 0⟩
  | b :: rest =>
    match checkSymPartBlock k0 cur b with
    | some nxt => checkSymPartBlocksAux k0 M nxt rest
    | none => false

def checkSymPartBlocks (k0 M : ℕ) : List (List SymRun) → Bool
  | [] => false
  | [] :: _ => false
  | (u :: b0) :: rest =>
    1 ≤ k0 && u.l == ⟨0, 0⟩ && u.r == ⟨1, 1⟩ && u.val == 0 &&
    checkSymPartBlocksAux k0 M ⟨1, 0⟩ (b0 :: rest)

theorem checkSymPartBlock_append (k0 M : ℕ) (cur : Form) (b rest : List SymRun) (nxt : Form)
    (hb : checkSymPartBlock k0 cur b = some nxt)
    (hrest : checkSymPartAux k0 M nxt rest = true) :
    checkSymPartAux k0 M cur (b ++ rest) = true := by
  induction b generalizing cur with
  | nil =>
    simp only [checkSymPartBlock, Option.some.injEq] at hb
    subst hb; exact hrest
  | cons u us ih =>
    simp only [checkSymPartBlock] at hb
    split_ifs at hb with hc
    simp only [List.cons_append, checkSymPartAux, Bool.and_eq_true]
    simp only [Bool.and_eq_true] at hc
    exact ⟨hc, ih (Form.succ u.r) hb⟩

theorem checkSymPartBlocksAux_sound (k0 M : ℕ) (cur : Form) (blocks : List (List SymRun))
    (h : checkSymPartBlocksAux k0 M cur blocks = true) :
    checkSymPartAux k0 M cur blocks.flatten = true := by
  induction blocks generalizing cur with
  | nil => exact h
  | cons b rest ih =>
    simp only [checkSymPartBlocksAux] at h
    cases hb : checkSymPartBlock k0 cur b with
    | none => rw [hb] at h; cases h
    | some nxt =>
      rw [hb] at h
      exact checkSymPartBlock_append k0 M cur b rest.flatten nxt hb (ih nxt h)

theorem checkSymPartBlocks_sound (k0 M : ℕ) (blocks : List (List SymRun))
    (h : checkSymPartBlocks k0 M blocks = true) :
    checkSymPart k0 M blocks.flatten = true := by
  cases blocks with
  | nil => cases h
  | cons b0 rest =>
    cases b0 with
    | nil => cases h
    | cons u us =>
      simp only [checkSymPartBlocks, Bool.and_eq_true] at h
      rcases h with ⟨hbase, haux⟩
      simp only [List.flatten_cons, List.cons_append, checkSymPart, Bool.and_eq_true]
      exact ⟨hbase, checkSymPartBlocksAux_sound k0 M ⟨1, 0⟩ (us :: rest) haux⟩

/-- Symbolic witness chain checker using direct 2-level `(bi, ri)` block/offset indexing. -/
def checkSymChainB (blocks : List (List SymRun)) (k0 w : ℕ) (cur target : Form) :
    List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => false
  | (bi1, ri1, bi2, ri2) :: rest =>
    match getBlockRun blocks bi1 ri1, getBlockRun blocks bi2 ri2 with
    | some u1, some u2 =>
      let low := Form.addK u1.l u2.l
      if xor5 u1.val u2.val == w && Form.le k0 low cur then
        let hi := Form.addK u1.r u2.r
        if Form.le k0 target hi then true
        else if 1 ≤ hi.c then checkSymChainB blocks k0 w (Form.succ hi) target rest
        else false
      else false
    | _, _ => false

theorem checkSymChainB_sound {k0 : ℕ} {blocks : List (List SymRun)}
    (hwf : ∀ u ∈ blocks.flatten, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧ u.val < 32)
    {w : ℕ} {cur target : Form} (hcur_wf : cur.wf k0 = true) (htgt_wf : target.wf k0 = true)
    {chain : List (ℕ × ℕ × ℕ × ℕ)}
    (hcheck : checkSymChainB blocks k0 w cur target chain = true) :
    ∀ k, k0 ≤ k → ∀ n, cur.eval k ≤ n → n ≤ target.eval k →
      ∃ u1 ∈ blocks.flatten, ∃ u2 ∈ blocks.flatten,
        u1.val ^^^ u2.val = w ∧
        u1.l.eval k + u2.l.eval k + k ≤ n ∧ n ≤ u1.r.eval k + u2.r.eval k + k := by
  induction chain generalizing cur with
  | nil => cases hcheck
  | cons item rest ih =>
    rcases item with ⟨bi1, ri1, bi2, ri2⟩
    simp only [checkSymChainB] at hcheck
    cases hp : getBlockRun blocks bi1 ri1 with
    | none => rw [hp] at hcheck; cases hcheck
    | some u1 =>
      cases hq : getBlockRun blocks bi2 ri2 with
      | none => rw [hp, hq] at hcheck; cases hcheck
      | some u2 =>
        rw [hp, hq] at hcheck
        dsimp only at hcheck
        have hu1 : u1 ∈ blocks.flatten := getBlockRun_mem hp
        have hu2 : u2 ∈ blocks.flatten := getBlockRun_mem hq
        have h1 := hwf u1 hu1
        have h2 := hwf u2 hu2
        have hlow_wf := Form.addK_wf h1.1 h2.1
        have hhi_wf := Form.addK_wf h1.2.1 h2.2.1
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

def checkSymRunWitsB (blocks : List (List SymRun)) (k0 : ℕ) (l r : Form) (wCur v : ℕ) :
    List (List (ℕ × ℕ × ℕ × ℕ)) → Bool
  | [] => wCur == v
  | chain :: wrest =>
    checkSymChainB blocks k0 wCur l r chain &&
      checkSymRunWitsB blocks k0 l r (wCur + 1) v wrest

theorem checkSymRunWitsB_sound {k0 : ℕ} {blocks : List (List SymRun)}
    (hwf : ∀ u ∈ blocks.flatten, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧ u.val < 32)
    {l r : Form} (hl : l.wf k0 = true) (hr : r.wf k0 = true) {v : ℕ} :
    ∀ (wlist : List (List (ℕ × ℕ × ℕ × ℕ))) (wCur : ℕ),
      checkSymRunWitsB blocks k0 l r wCur v wlist = true →
      ∀ k, k0 ≤ k → ∀ w, wCur ≤ w → w < v → ∀ n, l.eval k ≤ n → n ≤ r.eval k →
        ∃ u1 ∈ blocks.flatten, ∃ u2 ∈ blocks.flatten,
          u1.val ^^^ u2.val = w ∧
          u1.l.eval k + u2.l.eval k + k ≤ n ∧ n ≤ u1.r.eval k + u2.r.eval k + k := by
  intro wlist
  induction wlist with
  | nil =>
    intro wCur hcheck k _ w hw1 hw2
    simp only [checkSymRunWitsB, beq_iff_eq] at hcheck
    omega
  | cons chain wrest ih =>
    intro wCur hcheck k hk w hw1 hw2 n hn1 hn2
    simp only [checkSymRunWitsB, Bool.and_eq_true] at hcheck
    by_cases hww : w = wCur
    · subst hww; exact checkSymChainB_sound hwf hl hr hcheck.1 k hk n hn1 hn2
    · exact ih (wCur + 1) hcheck.2 k hk w (by omega) hw2 n hn1 hn2

def checkSymLowerBlockB (blocks : List (List SymRun)) (k0 : ℕ) :
    List SymRun → List (List (List (ℕ × ℕ × ℕ × ℕ))) → Bool
  | [], [] => true
  | u :: urest, wlist :: wrest =>
    checkSymRunWitsB blocks k0 u.l u.r 0 u.val wlist &&
      checkSymLowerBlockB blocks k0 urest wrest
  | _, _ => false

theorem checkSymLowerBlockB_sound {k0 : ℕ} {blocks : List (List SymRun)}
    (hwf : ∀ u ∈ blocks.flatten, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧ u.val < 32)
    (sub : List SymRun) (hsub : ∀ u ∈ sub, u.l.wf k0 = true ∧ u.r.wf k0 = true)
    (wits : List (List (List (ℕ × ℕ × ℕ × ℕ))))
    (hcheck : checkSymLowerBlockB blocks k0 sub wits = true) :
    ∀ k, k0 ≤ k → ∀ u ∈ sub, ∀ w < u.val, ∀ n, u.l.eval k ≤ n → n ≤ u.r.eval k →
      ∃ u1 ∈ blocks.flatten, ∃ u2 ∈ blocks.flatten,
        u1.val ^^^ u2.val = w ∧
        u1.l.eval k + u2.l.eval k + k ≤ n ∧ n ≤ u1.r.eval k + u2.r.eval k + k := by
  induction sub generalizing wits with
  | nil => simp
  | cons u urest ih =>
    cases wits with
    | nil => cases hcheck
    | cons wlist wrest =>
      simp only [checkSymLowerBlockB, Bool.and_eq_true] at hcheck
      have hu_wf := hsub u (List.mem_cons_self ..)
      have hrest_wf : ∀ x ∈ urest, x.l.wf k0 = true ∧ x.r.wf k0 = true :=
        fun x hx => hsub x (List.mem_cons_of_mem u hx)
      intro k hk x hx w hw n hn1 hn2
      rcases List.mem_cons.mp hx with hxu | hx'
      · subst x
        exact checkSymRunWitsB_sound hwf hu_wf.1 hu_wf.2 wlist 0 hcheck.1 k hk
          w (Nat.zero_le w) hw n hn1 hn2
      · exact ih hrest_wf wrest hcheck.2 k hk x hx' w hw n hn1 hn2

def checkSymLowerBlocksB (allBlocks : List (List SymRun)) (k0 : ℕ) :
    List (List SymRun) → List (List (List (List (ℕ × ℕ × ℕ × ℕ)))) → Bool
  | [], [] => true
  | b :: brest, wb :: wbrest =>
    checkSymLowerBlockB allBlocks k0 b wb &&
      checkSymLowerBlocksB allBlocks k0 brest wbrest
  | _, _ => false

theorem checkSymLowerBlocksB_sound {k0 : ℕ} {allBlocks : List (List SymRun)}
    (hwf : ∀ u ∈ allBlocks.flatten, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧ u.val < 32)
    (blocks : List (List SymRun))
    (hb_wf : ∀ u ∈ blocks.flatten, u.l.wf k0 = true ∧ u.r.wf k0 = true)
    (witBlocks : List (List (List (List (ℕ × ℕ × ℕ × ℕ)))))
    (h : checkSymLowerBlocksB allBlocks k0 blocks witBlocks = true) :
    ∀ k, k0 ≤ k → ∀ u ∈ blocks.flatten, ∀ w < u.val, ∀ n, u.l.eval k ≤ n → n ≤ u.r.eval k →
      ∃ u1 ∈ allBlocks.flatten, ∃ u2 ∈ allBlocks.flatten,
        u1.val ^^^ u2.val = w ∧
        u1.l.eval k + u2.l.eval k + k ≤ n ∧ n ≤ u1.r.eval k + u2.r.eval k + k := by
  induction blocks generalizing witBlocks with
  | nil => simp
  | cons b brest ih =>
    cases witBlocks with
    | nil => cases h
    | cons wb wbrest =>
      simp only [checkSymLowerBlocksB, Bool.and_eq_true] at h
      simp only [List.flatten_cons] at hb_wf
      have h1 : ∀ u ∈ b, u.l.wf k0 = true ∧ u.r.wf k0 = true :=
        fun u hu => hb_wf u (List.mem_append_left _ hu)
      have h2 : ∀ u ∈ brest.flatten, u.l.wf k0 = true ∧ u.r.wf k0 = true :=
        fun u hu => hb_wf u (List.mem_append_right _ hu)
      intro k hk u hu w hw n hn1 hn2
      simp only [List.flatten_cons, List.mem_append] at hu
      rcases hu with hub | hurest
      · exact checkSymLowerBlockB_sound hwf b h1 wb h.1 k hk u hub w hw n hn1 hn2
      · exact ih h2 wbrest h.2 k hk u hurest w hw n hn1 hn2

/-- Symbolic upper-bound row check with literal bucket soundness. -/
theorem checkSymUpperRow_sound' {k0 M : ℕ} {buckets : BTree (List (Form × Form))}
    {allRuns : List SymRun} {u1 : SymRun} {ys : List SymRun}
    (hall_wf : ∀ u ∈ allRuns, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧
      Form.le k0 u.l u.r = true ∧ Form.lt k0 u.r ⟨M, 0⟩ = true ∧ u.val < 32)
    (hb_mem : ∀ u ∈ allRuns, (u.l, u.r) ∈ buckets.get u.val)
    (hb_sorted : buckets.allLeaves (checkSortedIntervalsS k0) = true)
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
      have hlow_wf := Form.addK_wf hu1_wf.1 hu2_wf.1
      have hM_le := Form.le_sound hMwf hlow_wf hlim hk
      rw [Form.addK_eval hu1_wf.1 hu2_wf.1 hk] at hM_le
      have hu_lt := Form.lt_sound (hall_wf u hu).2.1 hMwf (hall_wf u hu).2.2.2.1 hk
      rcases List.mem_cons.mp hx with hxu | hx'
      · subst x; exact Or.inr (by omega)
      · have hle := Form.le_sound hu2_wf.1 (hrest_wf x hx').1 (hu2_le x hx') hk
        exact Or.inr (by omega)
    · simp only [Bool.and_eq_true] at hcheck
      rcases hcheck with ⟨hdisj, hrest⟩
      intro k hk x hx u hu hxor
      rcases List.mem_cons.mp hx with hxu | hx'
      · subst x
        have hwx : xor5 u1.val u2.val = u.val := by rw [xor5_eq_xor hu1_wf.2.2 hu2_wf.2.2, hxor]
        rcases checkSortedIntervalsS_sound k0 (buckets.get u.val)
          (BTree.allLeaves_get hb_sorted u.val) with ⟨hsort, hv_bs⟩
        rw [hwx] at hdisj
        have hlow_wf := Form.addK_wf hu1_wf.1 hu2_wf.1
        have hhigh_wf := Form.addK_wf hu1_wf.2.1 hu2_wf.2.1
        have hres := checkSymDisjoint_sound hlow_wf hhigh_wf hsort hv_bs hdisj k hk
          (u.l, u.r) (hb_mem u hu)
        rw [Form.addK_eval hu1_wf.1 hu2_wf.1 hk, Form.addK_eval hu1_wf.2.1 hu2_wf.2.1 hk] at hres
        exact hres.symm
      · exact ih hrest_wf hrest_inc hrest k hk x hx' u hu hxor

def checkSymUpperBlockRow (k0 M : ℕ) (buckets : BTree (List (Form × Form))) (u1 : SymRun) :
    List (List SymRun) → Bool
  | [] => true
  | [] :: rest => checkSymUpperBlockRow k0 M buckets u1 rest
  | (u2 :: b2rest) :: rest =>
    if Form.le k0 ⟨M, 0⟩ (Form.addK u1.l u2.l) then true
    else
      checkSymUpperRow k0 M buckets u1 (u2 :: b2rest) &&
        checkSymUpperBlockRow k0 M buckets u1 rest

def checkSymUpperBlock (k0 M : ℕ) (buckets : BTree (List (Form × Form)))
    (bRest : List (List SymRun)) : List SymRun → Bool
  | [] => true
  | u1 :: rest =>
    checkSymUpperRow k0 M buckets u1 (u1 :: rest) &&
      checkSymUpperBlockRow k0 M buckets u1 bRest &&
      checkSymUpperBlock k0 M buckets bRest rest

def checkSymUpperBlocks (k0 M : ℕ) (buckets : BTree (List (Form × Form))) :
    List (List SymRun) → Bool
  | [] => true
  | b :: rest =>
    checkSymUpperBlock k0 M buckets rest b &&
      checkSymUpperBlocks k0 M buckets rest

theorem checkSymUpperBlockRow_sound {k0 M : ℕ} {buckets : BTree (List (Form × Form))}
    {allRuns : List SymRun} {u1 : SymRun} {bRest : List (List SymRun)}
    (hall_wf : ∀ u ∈ allRuns, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧
      Form.le k0 u.l u.r = true ∧ Form.lt k0 u.r ⟨M, 0⟩ = true ∧ u.val < 32)
    (hb_mem : ∀ u ∈ allRuns, (u.l, u.r) ∈ buckets.get u.val)
    (hb_sorted : buckets.allLeaves (checkSortedIntervalsS k0) = true)
    (hu1_wf : u1.l.wf k0 = true ∧ u1.r.wf k0 = true ∧ u1.val < 32)
    (hbr_wf : ∀ u ∈ bRest.flatten, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧ u.val < 32)
    (hbr_inc : bRest.flatten.Pairwise (fun a b => Form.le k0 a.l b.l = true))
    (hcheck : checkSymUpperBlockRow k0 M buckets u1 bRest = true) :
    ∀ k, k0 ≤ k → ∀ u2 ∈ bRest.flatten, ∀ u ∈ allRuns, u1.val ^^^ u2.val = u.val →
      u1.r.eval k + u2.r.eval k + k < u.l.eval k ∨ u.r.eval k < u1.l.eval k + u2.l.eval k + k := by
  induction bRest with
  | nil => simp
  | cons b2 rest ih =>
    cases b2 with
    | nil =>
      simp only [List.flatten_cons, List.nil_append] at hbr_wf hbr_inc ⊢
      exact ih hbr_wf hbr_inc hcheck
    | cons u2 b2rest =>
      simp only [List.flatten_cons, List.cons_append] at hbr_wf hbr_inc ⊢
      rcases List.pairwise_cons.mp hbr_inc with ⟨hu2_le, htail_inc⟩
      have hu2_wf := hbr_wf u2 (List.mem_cons_self ..)
      have hb2_inc : (u2 :: b2rest).Pairwise (fun a b => Form.le k0 a.l b.l = true) :=
        List.pairwise_cons.mpr ⟨fun x hx => hu2_le x (List.mem_append_left _ hx),
          (List.pairwise_append.mp htail_inc).1⟩
      have hrest_inc : rest.flatten.Pairwise (fun a b => Form.le k0 a.l b.l = true) :=
        (List.pairwise_append.mp htail_inc).2.1
      have hb2_wf : ∀ x ∈ u2 :: b2rest, x.l.wf k0 = true ∧ x.r.wf k0 = true ∧ x.val < 32 :=
        fun x hx => hbr_wf x (by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ hx'))
      have hrest_wf : ∀ x ∈ rest.flatten, x.l.wf k0 = true ∧ x.r.wf k0 = true ∧ x.val < 32 :=
        fun x hx => hbr_wf x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
      simp only [checkSymUpperBlockRow] at hcheck
      split_ifs at hcheck with hlim
      · intro k hk x hx u hu _
        have hMwf : (Form.mk M 0).wf k0 = true := by simp [Form.wf]
        have hlow_wf := Form.addK_wf hu1_wf.1 hu2_wf.1
        have hM_le := Form.le_sound hMwf hlow_wf hlim hk
        rw [Form.addK_eval hu1_wf.1 hu2_wf.1 hk] at hM_le
        have hu_lt := Form.lt_sound (hall_wf u hu).2.1 hMwf (hall_wf u hu).2.2.2.1 hk
        rcases List.mem_cons.mp hx with hxu | hx'
        · subst x; exact Or.inr (by omega)
        · have hx_wf := hbr_wf x (List.mem_cons_of_mem _ hx')
          have hle := Form.le_sound hu2_wf.1 hx_wf.1 (hu2_le x hx') hk
          exact Or.inr (by omega)
      · simp only [Bool.and_eq_true] at hcheck
        have hrow_s := checkSymUpperRow_sound' hall_wf hb_mem hb_sorted
          hu1_wf hb2_wf hb2_inc hcheck.1
        have hih := ih hrest_wf hrest_inc hcheck.2
        intro k hk x hx u hu hxor
        rcases List.mem_cons.mp hx with hxu | hx'
        · subst x; exact hrow_s k hk u2 (List.mem_cons_self ..) u hu hxor
        · rcases List.mem_append.mp hx' with hx1 | hx2
          · exact hrow_s k hk x (List.mem_cons_of_mem _ hx1) u hu hxor
          · exact hih k hk x hx2 u hu hxor

theorem checkSymUpperBlock_sound {k0 M : ℕ} {buckets : BTree (List (Form × Form))}
    {allRuns : List SymRun} {b : List SymRun} {bRest : List (List SymRun)}
    (hall_wf : ∀ u ∈ allRuns, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧
      Form.le k0 u.l u.r = true ∧ Form.lt k0 u.r ⟨M, 0⟩ = true ∧ u.val < 32)
    (hb_mem : ∀ u ∈ allRuns, (u.l, u.r) ∈ buckets.get u.val)
    (hb_sorted : buckets.allLeaves (checkSortedIntervalsS k0) = true)
    (hb_wf : ∀ u ∈ b, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧ u.val < 32)
    (hbr_wf : ∀ u ∈ bRest.flatten, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧ u.val < 32)
    (hb_inc : b.Pairwise (fun a b => Form.le k0 a.l b.l = true))
    (hbr_inc : bRest.flatten.Pairwise (fun a b => Form.le k0 a.l b.l = true))
    (hcheck : checkSymUpperBlock k0 M buckets bRest b = true) :
    (∀ k, k0 ≤ k → ∀ u1 ∈ b, ∀ u2 ∈ b, ∀ u ∈ allRuns, u1.val ^^^ u2.val = u.val →
      u1.r.eval k + u2.r.eval k + k < u.l.eval k ∨ u.r.eval k < u1.l.eval k + u2.l.eval k + k) ∧
    (∀ k, k0 ≤ k → ∀ u1 ∈ b, ∀ u2 ∈ bRest.flatten, ∀ u ∈ allRuns, u1.val ^^^ u2.val = u.val →
      u1.r.eval k + u2.r.eval k + k < u.l.eval k ∨ u.r.eval k < u1.l.eval k + u2.l.eval k + k) := by
  induction b with
  | nil => simp
  | cons x rest ih =>
    rcases List.pairwise_cons.mp hb_inc with ⟨hx_le, hrest_inc⟩
    have hx_wf := hb_wf x (List.mem_cons_self ..)
    have hrest_wf : ∀ y ∈ rest, y.l.wf k0 = true ∧ y.r.wf k0 = true ∧ y.val < 32 :=
      fun y hy => hb_wf y (List.mem_cons_of_mem x hy)
    simp only [checkSymUpperBlock, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨⟨hrow, hbr⟩, htail⟩
    have hcons_inc : (x :: rest).Pairwise (fun a b => Form.le k0 a.l b.l = true) :=
      List.pairwise_cons.mpr ⟨hx_le, hrest_inc⟩
    have hrow_s := checkSymUpperRow_sound' hall_wf hb_mem hb_sorted hx_wf hb_wf hcons_inc hrow
    have hbr_s := checkSymUpperBlockRow_sound hall_wf hb_mem hb_sorted hx_wf hbr_wf hbr_inc hbr
    rcases ih hrest_wf hrest_inc htail with ⟨ht1, ht2⟩
    refine ⟨?_, ?_⟩
    · intro k hk u1 hu1 u2 hu2 u hu hxor
      rcases List.mem_cons.mp hu1 with hu1x | hu1'
      · subst u1; exact hrow_s k hk u2 hu2 u hu hxor
      · rcases List.mem_cons.mp hu2 with hu2x | hu2'
        · subst u2
          have hsym := hrow_s k hk u1 (List.mem_cons_of_mem x hu1') u hu (by rw [Nat.xor_comm, hxor])
          rcases hsym with h1 | h2
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        · exact ht1 k hk u1 hu1' u2 hu2' u hu hxor
    · intro k hk u1 hu1 u2 hu2 u hu hxor
      rcases List.mem_cons.mp hu1 with hu1x | hu1'
      · subst u1; exact hbr_s k hk u2 hu2 u hu hxor
      · exact ht2 k hk u1 hu1' u2 hu2 u hu hxor

theorem checkSymUpperBlocks_sound {k0 M : ℕ} {buckets : BTree (List (Form × Form))}
    {allRuns : List SymRun} {blocks : List (List SymRun)}
    (hall_wf : ∀ u ∈ allRuns, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧
      Form.le k0 u.l u.r = true ∧ Form.lt k0 u.r ⟨M, 0⟩ = true ∧ u.val < 32)
    (hb_mem : ∀ u ∈ allRuns, (u.l, u.r) ∈ buckets.get u.val)
    (hb_sorted : buckets.allLeaves (checkSortedIntervalsS k0) = true)
    (hsub_wf : ∀ u ∈ blocks.flatten, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧ u.val < 32)
    (hsub_inc : blocks.flatten.Pairwise (fun a b => Form.le k0 a.l b.l = true))
    (hcheck : checkSymUpperBlocks k0 M buckets blocks = true) :
    ∀ k, k0 ≤ k → ∀ u1 ∈ blocks.flatten, ∀ u2 ∈ blocks.flatten, ∀ u ∈ allRuns,
      u1.val ^^^ u2.val = u.val →
        u1.r.eval k + u2.r.eval k + k < u.l.eval k ∨ u.r.eval k < u1.l.eval k + u2.l.eval k + k := by
  induction blocks with
  | nil => simp
  | cons b rest ih =>
    simp only [List.flatten_cons] at hsub_wf hsub_inc ⊢
    have hb_wf : ∀ u ∈ b, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧ u.val < 32 :=
      fun u hu => hsub_wf u (List.mem_append_left _ hu)
    have hr_wf : ∀ u ∈ rest.flatten, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧ u.val < 32 :=
      fun u hu => hsub_wf u (List.mem_append_right _ hu)
    have hpw := List.pairwise_append.mp hsub_inc
    simp only [checkSymUpperBlocks, Bool.and_eq_true] at hcheck
    rcases checkSymUpperBlock_sound hall_wf hb_mem hb_sorted
      hb_wf hr_wf hpw.1 hpw.2.1 hcheck.1 with ⟨hbb, hbr⟩
    have hrr := ih hr_wf hpw.2.1 hcheck.2
    intro k hk u1 hu1 u2 hu2 u hu hxor
    rcases List.mem_append.mp hu1 with hu1b | hu1r <;> rcases List.mem_append.mp hu2 with hu2b | hu2r
    · exact hbb k hk u1 hu1b u2 hu2b u hu hxor
    · exact hbr k hk u1 hu1b u2 hu2r u hu hxor
    · have hsym := hbr k hk u2 hu2b u1 hu1r u hu (by rw [Nat.xor_comm, hxor])
      rcases hsym with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · exact hrr k hk u1 hu1r u2 hu2r u hu hxor

/-- Complete blocked symbolic certificate soundness theorem. -/
theorem checkSymBlocksB_sound {k0 M : ℕ} {blocks : List (List SymRun)}
    {buckets : BTree (List (Form × Form))}
    {witBlocks : List (List (List (List (ℕ × ℕ × ℕ × ℕ))))}
    (hpart : checkSymPartBlocks k0 M blocks = true)
    (hbsort : buckets.allLeaves (checkSortedIntervalsS k0) = true)
    (hbmem : checkSymBucketsContain buckets blocks = true)
    (hlow : checkSymLowerBlocksB blocks k0 blocks witBlocks = true)
    (hup : checkSymUpperBlocks k0 M buckets blocks = true) :
    1 ≤ k0 ∧
    (∀ k, k0 ≤ k → ∀ n < M * k, ∃ u ∈ blocks.flatten, u.l.eval k ≤ n ∧ n ≤ u.r.eval k) ∧
    (∀ k, k0 ≤ k → ∀ n < M * k, ∀ u ∈ blocks.flatten,
      u.l.eval k ≤ n → n ≤ u.r.eval k → G k n = u.val) := by
  have hpart_flat := checkSymPartBlocks_sound k0 M blocks hpart
  cases hflat : blocks.flatten with
  | nil => rw [hflat] at hpart_flat; cases hpart_flat
  | cons u0 rest =>
    rw [hflat] at hpart_flat
    simp only [checkSymPart, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpart_flat
    rcases hpart_flat with ⟨⟨⟨⟨hk0, hu0l⟩, hu0r⟩, hu0v⟩, hrest⟩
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
    have hall_wf : ∀ u ∈ blocks.flatten, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧
        Form.le k0 u.l u.r = true ∧ Form.lt k0 u.r ⟨M, 0⟩ = true ∧ u.val < 32 := by
      rw [hflat]
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hu0_wf
      · rcases hrmem u hu' with ⟨h1, h2, _, _, h5, h6, h7⟩
        exact ⟨h1, h2, h5, h6, h7⟩
    have hall_wf3 : ∀ u ∈ blocks.flatten, u.l.wf k0 = true ∧ u.r.wf k0 = true ∧ u.val < 32 :=
      fun u hu => ⟨(hall_wf u hu).1, (hall_wf u hu).2.1, (hall_wf u hu).2.2.2.2⟩
    have hpw_all : blocks.flatten.Pairwise (fun a b => Form.lt k0 a.r b.l = true) := by
      rw [hflat]
      refine List.pairwise_cons.mpr ⟨?_, hrpw⟩
      intro x hx
      have hx1 := (hrmem x hx).2.2.2.1
      rw [hu0r]
      simp only [Form.le, Form.lt, Bool.and_eq_true, decide_eq_true_eq] at hx1 ⊢
      omega
    have hinc_all : blocks.flatten.Pairwise (fun a b => Form.le k0 a.l b.l = true) := by
      refine hpw_all.imp_of_mem ?_
      intro a b ha _ hlt
      have hlr := (hall_wf a ha).2.2.1
      simp only [Form.le, Form.lt, Bool.and_eq_true, decide_eq_true_eq] at hlr hlt ⊢
      omega
    have hlow_s := checkSymLowerBlocksB_sound hall_wf3 blocks
      (fun u hu => ⟨(hall_wf u hu).1, (hall_wf u hu).2.1⟩) witBlocks hlow
    have hup_s := checkSymUpperBlocks_sound
      hall_wf (checkSymBucketsContain_sound hbmem) hbsort hall_wf3 hinc_all hup
    have hcov_k : ∀ k, k0 ≤ k → ∀ n < M * k,
        ∃ u ∈ blocks.flatten, u.l.eval k ≤ n ∧ n ≤ u.r.eval k := by
      rw [hflat]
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
    rw [← hflat]
    refine ⟨hk0, hcov_k, fun k hk => ?_⟩
    have hpart_k := hrconc k hk
    simp only [Form.eval, one_mul, Nat.sub_zero] at hpart_k
    rcases checkConcretePartAux_props k (M * k) (rest.map (·.eval k)) hpart_k with
      ⟨_, hrmem_k, _, _⟩
    let cruns := blocks.flatten.map (·.eval k)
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
        rw [hflat] at hu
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

/-- Blocked symbolic zero-set check. -/
def checkSymZerosBlocks (blocks : List (List SymRun)) (zeroForms : List Form) : Bool :=
  blocks.all (fun b => b.all (fun u =>
    u.val != 0 || (u.l == ⟨0, 0⟩ && u.r == ⟨1, 1⟩) ||
      (u.l == u.r && zeroForms.contains u.l))) &&
  zeroForms.all (fun f =>
    blocks.any (fun b => b.any (fun u => u.l == f && u.r == f && u.val == 0)))

theorem symBlocks_zero_iff {k0 M : ℕ} {blocks : List (List SymRun)}
    (hk0 : 1 ≤ k0)
    (hcov : ∀ k, k0 ≤ k → ∀ n < M * k, ∃ u ∈ blocks.flatten, u.l.eval k ≤ n ∧ n ≤ u.r.eval k)
    (hG : ∀ k, k0 ≤ k → ∀ n < M * k, ∀ u ∈ blocks.flatten,
      u.l.eval k ≤ n → n ≤ u.r.eval k → G k n = u.val)
    {zeroForms : List Form}
    (hzero : checkSymZerosBlocks blocks zeroForms = true)
    (hbounds : ∀ f ∈ zeroForms, ∀ k, k0 ≤ k → f.eval k < M * k) :
    ∀ k, k0 ≤ k → ∀ n, k ≤ n → n < M * k →
      (G k n = 0 ↔ n ∈ zeroForms.map (·.eval k)) := by
  simp only [checkSymZerosBlocks, Bool.and_eq_true, List.all_eq_true] at hzero
  rcases hzero with ⟨hruns, hzs⟩
  intro k hk n hkn hnM
  constructor
  · intro hg0
    rcases hcov k hk n hnM with ⟨u, hu, h1, h2⟩
    have huv : u.val = 0 := by rw [← hG k hk n hnM u hu h1 h2, hg0]
    rcases List.mem_flatten.mp hu with ⟨b, hb, hub⟩
    have hru := hruns b hb u hub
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
    rcases hzf with ⟨b, hb, ⟨u, hub, ⟨⟨hl, hr⟩, hv⟩⟩⟩
    rw [hG k hk (f.eval k) (hbounds f hf k hk) u (List.mem_flatten.mpr ⟨b, hb, hub⟩)
      (by rw [hl]) (by rw [hr]), hv]

/-- Blocked symbolic first-occurrence check. -/
def checkSymFirstValBlocks (k0 : ℕ) (blocks : List (List SymRun)) (target : Form) (v : ℕ) : Bool :=
  target.wf k0 &&
  blocks.any (fun b => b.any (fun u =>
    u.l == target && u.r.wf k0 && Form.le k0 target u.r && u.val == v)) &&
  blocks.all (fun b => b.all (fun u => u.val != v || (u.l.wf k0 && Form.le k0 target u.l)))

theorem symBlocks_first_val {k0 M v : ℕ} {blocks : List (List SymRun)}
    (hcov : ∀ k, k0 ≤ k → ∀ n < M * k, ∃ u ∈ blocks.flatten, u.l.eval k ≤ n ∧ n ≤ u.r.eval k)
    (hG : ∀ k, k0 ≤ k → ∀ n < M * k, ∀ u ∈ blocks.flatten,
      u.l.eval k ≤ n → n ≤ u.r.eval k → G k n = u.val)
    {target : Form}
    (hfirst : checkSymFirstValBlocks k0 blocks target v = true)
    (htgt : ∀ k, k0 ≤ k → target.eval k < M * k) :
    ∀ k, k0 ≤ k → G k (target.eval k) = v ∧ ∀ n < target.eval k, G k n ≠ v := by
  simp only [checkSymFirstValBlocks, Bool.and_eq_true, List.any_eq_true,
    List.all_eq_true] at hfirst
  rcases hfirst with ⟨⟨htwf, ⟨b, hb, ⟨u, hub, huf⟩⟩⟩, hall⟩
  simp only [beq_iff_eq] at huf
  rcases huf with ⟨⟨⟨hl, hrwf⟩, htr⟩, hv⟩
  intro k hk
  have htlt := htgt k hk
  have hle : target.eval k ≤ u.r.eval k := Form.le_sound htwf hrwf htr hk
  refine ⟨by rw [hG k hk (target.eval k) htlt u (List.mem_flatten.mpr ⟨b, hb, hub⟩)
      (by rw [hl]) hle, hv], fun n hn => ?_⟩
  rcases hcov k hk n (by omega) with ⟨u', hu', h1, h2⟩
  rw [hG k hk n (by omega) u' hu' h1 h2]
  rcases List.mem_flatten.mp hu' with ⟨b', hb', hu'b⟩
  have hru := hall b' hb' u' hu'b
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true] at hru
  rcases hru with hne | ⟨hu'wf, htle⟩
  · exact hne
  · have hle' := Form.le_sound htwf hu'wf htle hk
    omega

end OctalGameTwelve
