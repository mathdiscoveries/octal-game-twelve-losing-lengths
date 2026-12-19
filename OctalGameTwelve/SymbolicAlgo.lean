/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OctalGameTwelve.Defs

import Mathlib.Tactic

/-!
# Candidate Parity, General Symbolic-Interval Soundness, and Half-Range Threshold Bound

Pure-kernel Lean 4 formalization of the three general theoretical results for `.0^(k-1)7`
(plus the structural consequences of a losing form past block `69`):

1. **Candidate Parity Lemma (`lem_candidate_parity`, `lem_candidate_parity_isLosing`)**:
   Every nontrivial losing length `n ≥ k` (`k ≥ 2`) has odd remainder `m = n - k` with
   `G k ((m - 1) / 2) ≠ G k ((m + 1) / 2)`, equivalently `n = 2 * e - 1 + k` for a run
   breakpoint `e ≥ 1` where `G k e ≠ G k (e - 1)`.
2. **Soundness of General Block-by-Block Symbolic-Interval Evaluation (`lem_symbolic_soundness`)**:
   Defines the exact block-by-block symbolic-interval Sprague–Grundy algorithm `symRunAlgo M`
   over affine forms `(a, b) ∈ ℤ × ℤ` (`E_k(a, b) = a * k + b`), order thresholds `orderThresh`,
   Minkowski pair clipping, event sorting, mex evaluation, shifting by `(1, 0)`, and adjacent-run
   merging for arbitrary horizon `M ≥ 1`, and proves that for every `k > T(M)`, the evaluated
   breakpoints run strictly upward from `0` to `M * k`, every run matches `G k n` on its
   interval, and the runs cover `[0, M * k)`.
3. **Breakpoint Invariant and Half-Range Bound (`thm_threshold_bound`)**:
   Using `phi (a, b) = a + 2 * b`, proves:
   - every non-origin breakpoint `(a, b) ≠ (0, 0)` of the final run list
     `runBreakpoints (symRunAlgo M).1` satisfies `b ≤ 0` and `a + 2 * b ≥ 1`;
   - `T(M) ≤ M / 2` for every `M ≥ 1`, so `symRunAlgo M` equals `G k` on `[0, M * k)` for every
     `k > M / 2`;
   - for every `k ≥ 2`, taking `M = 2 * k - 1` yields exact agreement on `[0, (2 * k - 1) * k)`,
     which strictly contains `[0, k^2)`.
4. **Structural Consequences Past Block 69 (`prop_beyond_block69_consequences`)**:
   Conditional on the hypothesis that `8255 * k - 2441` is losing for all `k ≥ 265` (observed
   in companion archived sweeps over finite tested `k`, not proved inside Lean; nor does this
   theorem exclude intervening losing lengths to certify rank 13), proves that the naive gap
   claim between `69 * k - 19` and `k^2` fails for every `k ≥ 8255` (first at
   `8255^2 - 2441 = 68142584 < 68145025 = 8255^2`) and every "simple" game having no losing
   length outside the 12 forms satisfies `k < 265`.
-/

@[expose] public section

namespace OctalGameTwelve

/-! ## Section 1: Candidate Parity Lemma (Lemma 3) -/

/-- **Candidate Parity Lemma (Sprague–Grundy form)**: for `k ≥ 2`, every nontrivial losing length
`n ≥ k` with `G k n = 0` has odd `m = n - k`, `G k ((m - 1) / 2) ≠ G k ((m + 1) / 2)`, and
equivalently `n = 2 * e - 1 + k` for a run breakpoint `e ≥ 1` where `G k e ≠ G k (e - 1)`. -/
theorem lem_candidate_parity {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (h0 : G k n = 0) :
    (n - k) % 2 = 1 ∧
    G k ((n - k - 1) / 2) ≠ G k ((n - k + 1) / 2) ∧
    ∃ e : ℕ, 1 ≤ e ∧ n = 2 * e - 1 + k ∧ G k e ≠ G k (e - 1) := by
  have hall : ∀ a ≤ n - k, G k a ≠ G k (n - k - a) :=
    (G_eq_zero_iff (by omega) hn).mp h0
  have hodd : (n - k) % 2 = 1 := by
    by_contra hne
    have hev : (n - k) % 2 = 0 := by omega
    have hself := hall ((n - k) / 2) (by omega)
    have heq : n - k - (n - k) / 2 = (n - k) / 2 := by omega
    rw [heq] at hself
    exact hself rfl
  have hdiff : G k ((n - k - 1) / 2) ≠ G k ((n - k + 1) / 2) := by
    have h := hall ((n - k - 1) / 2) (by omega)
    have heq : n - k - (n - k - 1) / 2 = (n - k + 1) / 2 := by omega
    rwa [heq] at h
  refine ⟨hodd, hdiff, (n - k + 1) / 2, by omega, by omega, ?_⟩
  have hsub : (n - k + 1) / 2 - 1 = (n - k - 1) / 2 := by omega
  rw [hsub]
  exact Ne.symm hdiff

/-- **Candidate Parity Lemma (Normal-Play `IsLosing` form)**: identical statement phrased directly
in terms of normal-play P-positions `IsLosing k n`. -/
theorem lem_candidate_parity_isLosing {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (hlose : IsLosing k n) :
    (n - k) % 2 = 1 ∧
    G k ((n - k - 1) / 2) ≠ G k ((n - k + 1) / 2) ∧
    ∃ e : ℕ, 1 ≤ e ∧ n = 2 * e - 1 + k ∧ G k e ≠ G k (e - 1) :=
  lem_candidate_parity hk hn ((isLosing_iff_G_eq_zero (by omega)).mp hlose)

/-! ## Section 2: Affine Forms, Lexicographic Order, and Order Threshold `τ(p, q)` -/

/-- Affine breakpoint `(a, b) ∈ ℤ × ℤ` representing `E_k(a, b) = a * k + b`. -/
structure AffForm where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

/-- Evaluation `E_k(a, b) = a * k + b`. -/
def AffForm.eval (p : AffForm) (k : ℤ) : ℤ := p.a * k + p.b

/-- Coordinatewise sum `(a₁ + a₂, b₁ + b₂)`. -/
def AffForm.add (p q : AffForm) : AffForm := ⟨p.a + q.a, p.b + q.b⟩

/-- Decrement the constant offset: `(a, b) - (0, 1) = (a, b - 1)`. -/
def AffForm.subOne (p : AffForm) : AffForm := ⟨p.a, p.b - 1⟩

/-- Block shift `(a, b) + (1, 0) = (a + 1, b)`. -/
def AffForm.shift (p : AffForm) : AffForm := ⟨p.a + 1, p.b⟩

/-- Additive invariant functional `φ(a, b) = a + 2 * b`. -/
def AffForm.phi (p : AffForm) : ℤ := p.a + 2 * p.b

/-- Strict lexicographic order `p ≺ q`. -/
def AffForm.lt (p q : AffForm) : Prop :=
  p.a < q.a ∨ (p.a = q.a ∧ p.b < q.b)

/-- Weak lexicographic order `p ⪯ q`. -/
def AffForm.le (p q : AffForm) : Prop :=
  p.a < q.a ∨ (p.a = q.a ∧ p.b ≤ q.b)

instance (p q : AffForm) : Decidable (p.lt q) :=
  inferInstanceAs (Decidable (p.a < q.a ∨ (p.a = q.a ∧ p.b < q.b)))

instance (p q : AffForm) : Decidable (p.le q) :=
  inferInstanceAs (Decidable (p.a < q.a ∨ (p.a = q.a ∧ p.b ≤ q.b)))

/-- Order threshold `τ(p, q)` for `p ≺ q`:
`0` if `p.a = q.a` or `p.b < q.b`, and `⌊(p.b - q.b) / (q.a - p.a)⌋` if `p.a < q.a ∧ q.b ≤ p.b`. -/
def orderThresh (p q : AffForm) : ℕ :=
  if p.a < q.a ∧ q.b ≤ p.b then
    Int.toNat ((p.b - q.b) / (q.a - p.a))
  else 0

/-- Symmetric comparison threshold recorded whenever two affine forms `p, q` are compared. -/
def cmpThresh (p q : AffForm) : ℕ :=
  if p.lt q then orderThresh p q
  else if q.lt p then orderThresh q p
  else 0

@[simp] theorem AffForm.eval_add (p q : AffForm) (k : ℤ) :
    (p.add q).eval k = p.eval k + q.eval k := by
  simp only [AffForm.eval, AffForm.add]; ring

@[simp] theorem AffForm.eval_subOne (p : AffForm) (k : ℤ) :
    p.subOne.eval k = p.eval k - 1 := by
  simp only [AffForm.eval, AffForm.subOne]; ring

@[simp] theorem AffForm.eval_shift (p : AffForm) (k : ℤ) :
    p.shift.eval k = p.eval k + k := by
  simp only [AffForm.eval, AffForm.shift]; ring

@[simp] theorem AffForm.phi_add (p q : AffForm) :
    (p.add q).phi = p.phi + q.phi := by
  simp only [AffForm.phi, AffForm.add]; ring

@[simp] theorem AffForm.phi_subOne (p : AffForm) :
    p.subOne.phi = p.phi - 2 := by
  simp only [AffForm.phi, AffForm.subOne]; ring

@[simp] theorem AffForm.phi_shift (p : AffForm) :
    p.shift.phi = p.phi + 1 := by
  simp only [AffForm.phi, AffForm.shift]; ring

private theorem aff_lt_irrefl (p : AffForm) : ¬ p.lt p := by
  unfold AffForm.lt; omega

private theorem aff_lt_trans {p q r : AffForm} (h1 : p.lt q) (h2 : q.lt r) : p.lt r := by
  unfold AffForm.lt at *; omega

private theorem aff_le_refl (p : AffForm) : p.le p := by
  unfold AffForm.le; right; exact ⟨rfl, le_rfl⟩

private theorem aff_le_trans {p q r : AffForm} (h1 : p.le q) (h2 : q.le r) : p.le r := by
  unfold AffForm.le at *; omega

private theorem aff_le_of_lt {p q : AffForm} (h : p.lt q) : p.le q := by
  unfold AffForm.lt AffForm.le at *; omega

private theorem aff_lt_of_le_of_lt {p q r : AffForm} (h1 : p.le q) (h2 : q.lt r) : p.lt r := by
  unfold AffForm.lt AffForm.le at *; omega

private theorem aff_lt_of_lt_of_le {p q r : AffForm} (h1 : p.lt q) (h2 : q.le r) : p.lt r := by
  unfold AffForm.lt AffForm.le at *; omega

private theorem aff_le_antisymm {p q : AffForm} (h1 : p.le q) (h2 : q.le p) : p = q := by
  cases p; cases q; simp only [AffForm.le, AffForm.mk.injEq] at *; omega

private theorem aff_lt_or_le (p q : AffForm) : p.lt q ∨ q.le p := by
  unfold AffForm.lt AffForm.le; omega

private theorem aff_not_lt_iff_le (p q : AffForm) : ¬ p.lt q ↔ q.le p := by
  unfold AffForm.lt AffForm.le; omega

private theorem aff_not_le_iff_lt (p q : AffForm) : ¬ p.le q ↔ q.lt p := by
  unfold AffForm.lt AffForm.le; omega

private theorem aff_shift_lt {p q : AffForm} (h : p.lt q) : p.shift.lt q.shift := by
  simp only [AffForm.lt, AffForm.shift] at *; omega

private theorem aff_shift_le {p q : AffForm} (h : p.le q) : p.shift.le q.shift := by
  simp only [AffForm.le, AffForm.shift] at *; omega

/-- For `p ≺ q` and integer `k ≥ 1` strictly above `orderThresh p q`, `E_k(p) < E_k(q)`. -/
theorem eval_lt_of_gt_orderThresh {p q : AffForm} {k : ℤ}
    (hlt : p.lt q) (hk1 : 1 ≤ k) (hgt : (orderThresh p q : ℤ) < k) :
    p.eval k < q.eval k := by
  unfold AffForm.eval
  rcases hlt with ha | ⟨ha, hb⟩
  · by_cases hqb : q.b ≤ p.b
    · have hcond : p.a < q.a ∧ q.b ≤ p.b := ⟨ha, hqb⟩
      simp only [orderThresh, hcond, and_self, ↓reduceIte] at hgt
      have hdiv_nn : 0 ≤ (p.b - q.b) / (q.a - p.a) := Int.ediv_nonneg (by omega) (by omega)
      have htoNat : ((Int.toNat ((p.b - q.b) / (q.a - p.a)) : ℕ) : ℤ) =
          (p.b - q.b) / (q.a - p.a) := Int.toNat_of_nonneg hdiv_nn
      rw [htoNat] at hgt
      have hd : 0 < q.a - p.a := by omega
      have hrem : (p.b - q.b) % (q.a - p.a) < q.a - p.a := Int.emod_lt_of_pos _ hd
      have hdecomp : (q.a - p.a) * ((p.b - q.b) / (q.a - p.a)) +
          (p.b - q.b) % (q.a - p.a) = p.b - q.b := Int.mul_ediv_add_emod _ _
      have hmul : (q.a - p.a) * (((p.b - q.b) / (q.a - p.a)) + 1) ≤ (q.a - p.a) * k :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      nlinarith
    · have hmul : (q.a - p.a) * 1 ≤ (q.a - p.a) * k :=
        Int.mul_le_mul_of_nonneg_left hk1 (by omega)
      nlinarith
  · rw [ha]; omega

/-- For `p ⪯ q` and integer `k ≥ 1` strictly above `orderThresh p q`, `E_k(p) ≤ E_k(q)`. -/
theorem eval_le_of_gt_orderThresh {p q : AffForm} {k : ℤ}
    (hle : p.le q) (hk1 : 1 ≤ k) (hgt : (orderThresh p q : ℤ) < k) :
    p.eval k ≤ q.eval k := by
  by_cases heq : p = q
  · rw [heq]
  · have hlt : p.lt q := by
      rcases aff_lt_or_le p q with h | h
      · exact h
      · exact absurd (aff_le_antisymm hle h) heq
    exact le_of_lt (eval_lt_of_gt_orderThresh hlt hk1 hgt)

/-- Symmetric evaluation order preservation for `cmpThresh`. -/
theorem eval_lt_of_gt_cmpThresh {p q : AffForm} {k : ℤ}
    (hlt : p.lt q) (hk1 : 1 ≤ k) (hgt : (cmpThresh p q : ℤ) < k) :
    p.eval k < q.eval k := by
  have hc : cmpThresh p q = orderThresh p q := by simp [cmpThresh, hlt]
  rw [hc] at hgt
  exact eval_lt_of_gt_orderThresh hlt hk1 hgt

theorem eval_lt_of_gt_cmpThresh_symm {p q : AffForm} {k : ℤ}
    (hlt : q.lt p) (hk1 : 1 ≤ k) (hgt : (cmpThresh p q : ℤ) < k) :
    q.eval k < p.eval k := by
  have hnot : ¬ p.lt q := fun h => aff_lt_irrefl p (aff_lt_trans h hlt)
  have hc : cmpThresh p q = orderThresh q p := by simp [cmpThresh, hnot, hlt]
  rw [hc] at hgt
  exact eval_lt_of_gt_orderThresh hlt hk1 hgt

theorem eval_le_of_gt_cmpThresh {p q : AffForm} {k : ℤ}
    (hle : p.le q) (hk1 : 1 ≤ k) (hgt : (cmpThresh p q : ℤ) < k) :
    p.eval k ≤ q.eval k := by
  by_cases heq : p = q
  · rw [heq]
  · have hlt : p.lt q := by
      rcases aff_lt_or_le p q with h | h
      · exact h
      · exact absurd (aff_le_antisymm hle h) heq
    exact le_of_lt (eval_lt_of_gt_cmpThresh hlt hk1 hgt)

theorem eval_le_of_gt_cmpThresh_symm {p q : AffForm} {k : ℤ}
    (hle : q.le p) (hk1 : 1 ≤ k) (hgt : (cmpThresh p q : ℤ) < k) :
    q.eval k ≤ p.eval k := by
  by_cases heq : p = q
  · rw [heq]
  · have hlt : q.lt p := by
      rcases aff_lt_or_le q p with h | h
      · exact h
      · exact absurd (aff_le_antisymm h hle) heq
    exact le_of_lt (eval_lt_of_gt_cmpThresh_symm hlt hk1 hgt)

/-! ## Section 3: General Block-by-Block Symbolic-Interval Algorithm -/

/-- A symbolic half-open run `[lo, hi)` of constant Sprague–Grundy value `val`. -/
structure AlgRun where
  lo : AffForm
  hi : AffForm
  val : ℕ
  deriving DecidableEq, Repr

/-- A clipped Minkowski segment `[s, t)` contributing nim-value `val` inside block `B_c`. -/
structure SymSeg where
  s : AffForm
  t : AffForm
  val : ℕ
  deriving DecidableEq, Repr

/-- Unordered pairs `(i, j)` with `i ≤ j` drawn from `runs` (Step 1). -/
def runPairs : List AlgRun → List (AlgRun × AlgRun)
  | [] => []
  | r :: rs => (r, r) :: rs.map (fun r' => (r, r')) ++ runPairs rs

/-- Step 2 for one pair `(r₁, r₂)`: compute Minkowski interval `[p_in, p_out)`, clip against
`B_c = [loB, hiB)`, and record the maximum order threshold across all comparisons performed. -/
def clipPair (loB hiB : AffForm) (r1 r2 : AlgRun) : Option SymSeg × ℕ :=
  let pIn := r1.lo.add r2.lo
  let pOut := (r1.hi.add r2.hi).subOne
  let t1 := max (cmpThresh pOut loB) (cmpThresh pIn hiB)
  if pOut.le loB ∨ hiB.le pIn then
    (none, t1)
  else
    let t2 := max t1 (max (cmpThresh pIn loB) (cmpThresh pOut hiB))
    let s := if pIn.lt loB then loB else pIn
    let t := if pOut.lt hiB then pOut else hiB
    (some ⟨s, t, r1.val ^^^ r2.val⟩, t2)

/-- Apply `clipPair` to every unordered pair, collecting kept segments and max threshold. -/
def clipPairs (loB hiB : AffForm) : List (AlgRun × AlgRun) → List SymSeg × ℕ
  | [] => ([], 0)
  | (r1, r2) :: rest =>
    let (seg?, tPair) := clipPair loB hiB r1 r2
    let (segs, tRest) := clipPairs loB hiB rest
    match seg? with
    | none => (segs, max tPair tRest)
    | some seg => (seg :: segs, max tPair tRest)

/-- Insert `p` into a strictly `AffForm.lt`-sorted deduplicated list. -/
def insertAff (p : AffForm) : List AffForm → List AffForm
  | [] => [p]
  | q :: qs =>
    if p.lt q then p :: q :: qs
    else if p = q then q :: qs
    else q :: insertAff p qs

/-- Sort and deduplicate affine event positions by `AffForm.lt` (Step 3). -/
def sortDedupAff : List AffForm → List AffForm
  | [] => []
  | p :: ps => insertAff p (sortDedupAff ps)

/-- Maximum `orderThresh` between consecutive positions in a list. -/
def chainThresh : List AffForm → ℕ
  | q1 :: q2 :: qs => max (orderThresh q1 q2) (chainThresh (q2 :: qs))
  | _ => 0

/-- Maximum `cmpThresh` of every event position against block boundaries `loB`, `hiB`. -/
def boundaryEventThresh (loB hiB : AffForm) : List AffForm → ℕ
  | [] => 0
  | q :: qs => max (max (cmpThresh q loB) (cmpThresh q hiB)) (boundaryEventThresh loB hiB qs)

/-- Nim-values active at event position `q` (equivalently `{v : count[v] > 0}` during sweep). -/
def activeVals (segs : List SymSeg) (q : AffForm) : List ℕ :=
  (segs.filter fun seg => decide (seg.s.le q ∧ q.lt seg.t)).map SymSeg.val

/-- Convert consecutive sorted event positions into shifted runs `[q_r + (1,0), q_{r+1} + (1,0))`
with `mex` of the active nim-values (Step 3). -/
def buildPieces (segs : List SymSeg) : List AffForm → List AlgRun
  | q1 :: q2 :: qs =>
    ⟨q1.shift, q2.shift, mex (activeVals segs q1)⟩ :: buildPieces segs (q2 :: qs)
  | _ => []

/-- Prepend a run, merging with the next run if their values agree (Step 4). -/
def pushMerge (r : AlgRun) : List AlgRun → List AlgRun
  | [] => [r]
  | r' :: rest =>
    if r.val = r'.val then ⟨r.lo, r'.hi, r.val⟩ :: rest
    else r :: r' :: rest

/-- Merge all adjacent runs of equal value (Step 4). -/
def mergeRuns : List AlgRun → List AlgRun
  | [] => []
  | r :: rs => pushMerge r (mergeRuns rs)

/-- Maximum `orderThresh` across all run intervals `[r.lo, r.hi)` (including against the end). -/
def runsThresh : List AlgRun → ℕ
  | [] => 0
  | r :: rs => max (orderThresh r.lo r.hi) (runsThresh rs)

/-- One block step `c ≥ 1` of the symbolic-interval algorithm, extending coverage from `[0, c*k)`
to `[0, (c + 1)*k)` and updating the recorded comparison threshold `T`. -/
def symBlockStep (c : ℕ) (runs : List AlgRun) (T : ℕ) : List AlgRun × ℕ :=
  let loB : AffForm := ⟨(c : ℤ) - 1, 0⟩
  let hiB : AffForm := ⟨(c : ℤ), 0⟩
  let (segs, tClip) := clipPairs loB hiB (runPairs runs)
  let rawPts := loB :: hiB :: segs.flatMap (fun seg => [seg.s, seg.t])
  let events := sortDedupAff rawPts
  let tEv := max (chainThresh events) (boundaryEventThresh loB hiB events)
  let pieces := buildPieces segs events
  let merged := mergeRuns (runs ++ pieces)
  let tMerged := runsThresh merged
  (merged, max T (max tClip (max tEv tMerged)))

/-- General block-by-block symbolic-interval Sprague–Grundy algorithm through horizon `M ≥ 1`,
returning `(runs, T(M))` covering `[0, M * k)`. -/
def symRunAlgo : ℕ → List AlgRun × ℕ
  | 0 => ([], 0)
  | 1 => ([⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩], 0)
  | m + 2 =>
    let (prevRuns, prevT) := symRunAlgo (m + 1)
    symBlockStep (m + 1) prevRuns prevT

/-- Breakpoint list `[e_0, e_1, ..., e_r]` of a contiguous run list (`e_0 = (0,0)`, `e_r = (M,0)`). -/
def runBreakpoints : List AlgRun → List AffForm
  | [] => []
  | [r] => [r.lo, r.hi]
  | r :: rs => r.lo :: runBreakpoints rs

/-! ## Section 4: Structural Helpers for Pairs, Sorting, Sweeping, and Merging -/

private theorem runPairs_mem_left {runs : List AlgRun} {r1 r2 : AlgRun}
    (h : (r1, r2) ∈ runPairs runs) : r1 ∈ runs ∧ r2 ∈ runs := by
  induction runs with
  | nil => simp [runPairs] at h
  | cons r rs ih =>
    simp only [runPairs, List.mem_cons, List.mem_append, List.mem_map] at h
    rcases h with (h1 | ⟨r', hr', h2⟩) | h3
    · cases h1; exact ⟨List.mem_cons_self .., List.mem_cons_self ..⟩
    · cases h2; exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hr'⟩
    · rcases ih h3 with ⟨ha, hb⟩
      exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩

private theorem runPairs_complete {runs : List AlgRun} {r1 r2 : AlgRun}
    (h1 : r1 ∈ runs) (h2 : r2 ∈ runs) :
    (r1, r2) ∈ runPairs runs ∨ (r2, r1) ∈ runPairs runs := by
  induction runs with
  | nil => cases h1
  | cons r rs ih =>
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · left; simp [runPairs]
    · left; simp only [runPairs, List.mem_append, List.mem_cons, List.mem_map]
      exact Or.inl (Or.inr ⟨r2, h2', rfl⟩)
    · right; simp only [runPairs, List.mem_append, List.mem_cons, List.mem_map]
      exact Or.inl (Or.inr ⟨r1, h1', rfl⟩)
    · rcases ih h1' h2' with h | h
      · left; simp only [runPairs, List.mem_append]; exact Or.inr h
      · right; simp only [runPairs, List.mem_append]; exact Or.inr h

/-- Strict sortedness of affine breakpoints under `AffForm.lt`. -/
def IsStrictSorted : List AffForm → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => p.lt q ∧ IsStrictSorted (q :: rest)

private theorem isStrictSorted_head_lt {p : AffForm} {qs : List AffForm}
    (hs : IsStrictSorted (p :: qs)) : ∀ x ∈ qs, p.lt x := by
  induction qs generalizing p with
  | nil => intro x hx; cases hx
  | cons q rest ih =>
    rcases hs with ⟨hpq, hrest⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hpq
    · exact aff_lt_trans hpq (ih hrest x hx')

private theorem mem_insertAff (p x : AffForm) (qs : List AffForm) :
    x ∈ insertAff p qs ↔ x = p ∨ x ∈ qs := by
  induction qs with
  | nil => simp [insertAff]
  | cons q rest ih =>
    unfold insertAff
    split_ifs with h1 h2
    · simp [List.mem_cons]
    · subst h2; simp [List.mem_cons]
    · simp only [List.mem_cons, ih]; tauto

private theorem insertAff_strictSorted (p : AffForm) {qs : List AffForm}
    (hs : IsStrictSorted qs) : IsStrictSorted (insertAff p qs) := by
  induction qs with
  | nil => trivial
  | cons q rest ih =>
    unfold insertAff
    split_ifs with h1 h2
    · exact ⟨h1, hs⟩
    · exact hs
    · have hqp : q.lt p := by
        rcases aff_lt_or_le p q with h | h
        · exact absurd h h1
        · rcases aff_lt_or_le q p with hlt | hle
          · exact hlt
          · exact absurd (aff_le_antisymm hle h) h2
      cases rest with
      | nil => exact ⟨hqp, trivial⟩
      | cons r rs =>
        rcases hs with ⟨hqr, hrrs⟩
        have hrec := ih hrrs
        unfold insertAff at hrec ⊢
        split_ifs at hrec ⊢ with hr1 hr2
        · exact ⟨hqp, hrec⟩
        · exact ⟨hqr, hrec⟩
        · exact ⟨hqr, hrec⟩

private theorem mem_sortDedupAff (x : AffForm) (pts : List AffForm) :
    x ∈ sortDedupAff pts ↔ x ∈ pts := by
  induction pts with
  | nil => simp [sortDedupAff]
  | cons p ps ih => simp [sortDedupAff, mem_insertAff, ih]

private theorem sortDedupAff_strictSorted (pts : List AffForm) :
    IsStrictSorted (sortDedupAff pts) := by
  induction pts with
  | nil => trivial
  | cons p ps ih => exact insertAff_strictSorted p ih

/-- Strictly sorted list with a minimum element `loB` and maximum element `hiB` starts with `loB`
and ends with `hiB`. -/
private theorem strictSorted_head_eq {loB : AffForm} {qs : List AffForm}
    (hs : IsStrictSorted qs) (hmem : loB ∈ qs) (hmin : ∀ x ∈ qs, loB.le x) :
    ∃ rest, qs = loB :: rest := by
  cases qs with
  | nil => cases hmem
  | cons q rest =>
    refine ⟨rest, ?_⟩
    have h1 : loB.le q := hmin q (List.mem_cons_self ..)
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · rfl
    · have h2 : q.lt loB := isStrictSorted_head_lt hs loB hrest
      exact absurd (aff_lt_of_le_of_lt h1 h2) (aff_lt_irrefl loB)

private theorem strictSorted_getLast_eq {hiB : AffForm} {qs : List AffForm}
    (hs : IsStrictSorted qs) (hmem : hiB ∈ qs) (hmax : ∀ x ∈ qs, x.le hiB)
    (hne : qs ≠ []) : qs.getLast hne = hiB := by
  induction qs with
  | nil => exact absurd rfl hne
  | cons q rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hmem
      simp [hmem]
    | cons r rs =>
      have hne' : r :: rs ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast_cons hne']
      rcases hs with ⟨hqr, hrrs⟩
      have hmem' : hiB ∈ r :: rs := by
        rcases List.mem_cons.mp hmem with heq | h
        · subst heq
          have hle : r.le hiB := hmax r (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          exact absurd (aff_lt_of_lt_of_le hqr hle) (aff_lt_irrefl hiB)
        · exact h
      exact ih hrrs hmem' (fun x hx => hmax x (List.mem_cons_of_mem _ hx)) hne'

/-- Consecutive evaluation monotonicity from `chainThresh`. -/
private theorem eval_strictSorted_of_chainThresh {qs : List AffForm} {k : ℤ}
    (hs : IsStrictSorted qs) (hk1 : 1 ≤ k) (hT : (chainThresh qs : ℤ) < k) :
    ∀ p q, p ∈ qs → q ∈ qs → p.lt q → p.eval k < q.eval k := by
  induction qs with
  | nil => intro p q hp; cases hp
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro p q hp hq hlt
      simp only [List.mem_singleton] at hp hq
      rw [hp, hq] at hlt; exact absurd hlt (aff_lt_irrefl a)
    | cons b rs =>
      rcases hs with ⟨hab, hbrs⟩
      simp only [chainThresh] at hT
      have hmax1 : (orderThresh a b : ℤ) ≤ (max (orderThresh a b) (chainThresh (b :: rs)) : ℕ) :=
        Int.ofNat_le.mpr (Nat.le_max_left _ _)
      have hmax2 : (chainThresh (b :: rs) : ℤ) ≤ (max (orderThresh a b) (chainThresh (b :: rs)) : ℕ) :=
        Int.ofNat_le.mpr (Nat.le_max_right _ _)
      have hab_eval : a.eval k < b.eval k :=
        eval_lt_of_gt_orderThresh hab hk1 (lt_of_le_of_lt hmax1 hT)
      have ih' := ih hbrs (lt_of_le_of_lt hmax2 hT)
      intro p q hp hq hlt
      rcases List.mem_cons.mp hp with hp_eq | hp' <;> rcases List.mem_cons.mp hq with hq_eq | hq'
      · rw [hp_eq, hq_eq] at hlt; exact absurd hlt (aff_lt_irrefl a)
      · rw [hp_eq]
        rcases List.mem_cons.mp hq' with hq_eq | hq''
        · rw [hq_eq]; exact hab_eval
        · exact lt_trans hab_eval (ih' b q (List.mem_cons_self ..) (List.mem_cons_of_mem _ hq'')
            (isStrictSorted_head_lt hbrs q hq''))
      · rw [hq_eq] at hlt
        exfalso
        have ha_lt_p : a.lt p := isStrictSorted_head_lt (p := a) (qs := b :: rs) ⟨hab, hbrs⟩ p hp'
        exact aff_lt_irrefl a (aff_lt_trans ha_lt_p hlt)
      · exact ih' p q hp' hq' hlt

private theorem eval_le_of_chainThresh {qs : List AffForm} {k : ℤ}
    (hs : IsStrictSorted qs) (hk1 : 1 ≤ k) (hT : (chainThresh qs : ℤ) < k)
    {p q : AffForm} (hp : p ∈ qs) (hq : q ∈ qs) (hle : p.le q) :
    p.eval k ≤ q.eval k := by
  by_cases heq : p = q
  · rw [heq]
  · have hlt : p.lt q := by
      rcases aff_lt_or_le p q with h | h
      · exact h
      · exact absurd (aff_le_antisymm hle h) heq
    exact le_of_lt (eval_strictSorted_of_chainThresh hs hk1 hT p q hp hq hlt)

/-- No element of a strictly sorted list lies strictly between consecutive elements `q₁, q₂`. -/
private theorem no_mem_between_consec {qs : List AffForm} (hs : IsStrictSorted qs)
    {q1 q2 x : AffForm} (hconsec : ∃ pre suf, qs = pre ++ q1 :: q2 :: suf)
    (hx : x ∈ qs) : x.le q1 ∨ q2.le x := by
  rcases hconsec with ⟨pre, suf, rfl⟩
  induction pre with
  | nil =>
    simp only [List.nil_append, List.mem_cons] at hx hs ⊢
    rcases hs with ⟨_, h2⟩
    rcases hx with rfl | rfl | hx'
    · exact Or.inl (aff_le_refl _)
    · exact Or.inr (aff_le_refl _)
    · exact Or.inr (aff_le_of_lt (isStrictSorted_head_lt h2 x hx'))
  | cons a rest ih =>
    simp only [List.cons_append] at hs hx
    cases hrest : rest ++ q1 :: q2 :: suf with
    | nil => exact absurd (congrArg List.length hrest) (by simp)
    | cons b bs =>
      rw [hrest] at hs
      rcases hs with ⟨hab, hbbs⟩
      have hbbs' : IsStrictSorted (rest ++ q1 :: q2 :: suf) := by rwa [hrest]
      rcases List.mem_cons.mp hx with hx_eq | hx'
      · rw [hx_eq]
        have hmem1 : q1 ∈ b :: bs := by rw [← hrest]; simp
        have haq1 : a.lt q1 := isStrictSorted_head_lt (p := a) (qs := b :: bs) ⟨hab, hbbs⟩ q1 hmem1
        exact Or.inl (aff_le_of_lt haq1)
      · exact ih hbbs' hx'

/-- Contiguous well-formedness predicate for a run list covering `[lo, hi)`. -/
def RunsContig : List AlgRun → AffForm → AffForm → Prop
  | [], _, _ => False
  | [r], lo, hi => r.lo = lo ∧ r.hi = hi ∧ r.lo.lt r.hi
  | r :: r' :: rs, lo, hi => r.lo = lo ∧ r.hi = r'.lo ∧ r.lo.lt r.hi ∧ RunsContig (r' :: rs) r'.lo hi

private theorem runsContig_append {rs1 rs2 : List AlgRun} {a b c : AffForm}
    (h1 : RunsContig rs1 a b) (h2 : RunsContig rs2 b c) :
    RunsContig (rs1 ++ rs2) a c := by
  induction rs1 generalizing a with
  | nil => cases h1
  | cons r rest ih =>
    cases rest with
    | nil =>
      rcases h1 with ⟨rfl, rfl, hlt⟩
      cases rs2 with
      | nil => cases h2
      | cons r2 rest2 =>
        have hlo2 : r2.lo = r.hi := by
          cases rest2 with
          | nil => exact h2.1
          | cons _ _ => exact h2.1
        exact ⟨rfl, hlo2.symm, hlt, by rw [← hlo2] at h2; exact h2⟩
    | cons r' rs =>
      rcases h1 with ⟨rfl, hhi, hlt, hrest⟩
      exact ⟨rfl, hhi, hlt, ih hrest⟩

private theorem runsContig_pushMerge {r : AlgRun} {rs : List AlgRun} {b c : AffForm}
    (hlt : r.lo.lt r.hi) (hhi : r.hi = b) (hrs : RunsContig rs b c) :
    RunsContig (pushMerge r rs) r.lo c := by
  cases rs with
  | nil => cases hrs
  | cons r' rest =>
    simp only [pushMerge]
    split_ifs with hv
    · cases rest with
      | nil =>
        rcases hrs with ⟨hlo', hhi', hlt'⟩
        exact ⟨rfl, hhi', aff_lt_trans hlt (by rw [hhi, ← hlo']; exact hlt')⟩
      | cons r'' rs'' =>
        rcases hrs with ⟨hlo', hhi', hlt', hrest⟩
        exact ⟨rfl, hhi', aff_lt_trans hlt (by rw [hhi, ← hlo']; exact hlt'), hrest⟩
    · have hlo' : r'.lo = b := by
        cases rest with
        | nil => exact hrs.1
        | cons _ _ => exact hrs.1
      exact ⟨rfl, hhi.trans hlo'.symm, hlt, by rw [← hlo'] at hrs; exact hrs⟩

private theorem runsContig_mergeRuns {rs : List AlgRun} {a c : AffForm}
    (h : RunsContig rs a c) : RunsContig (mergeRuns rs) a c := by
  induction rs generalizing a with
  | nil => cases h
  | cons r rest ih =>
    cases rest with
    | nil => exact h
    | cons r' rs' =>
      rcases h with ⟨rfl, hhi, hlt, hrest⟩
      exact runsContig_pushMerge hlt hhi (ih hrest)

private theorem runsContig_lo_lt_hi {rs : List AlgRun} {a c : AffForm}
    (h : RunsContig rs a c) : ∀ r ∈ rs, r.lo.lt r.hi := by
  induction rs generalizing a with
  | nil => cases h
  | cons r rest ih =>
    cases rest with
    | nil =>
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact h.2.2
    | cons r' rs' =>
      rcases h with ⟨_, _, hlt, hrest⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hlt
      · exact ih hrest x hx'

private theorem runsContig_bounds {rs : List AlgRun} {a c : AffForm}
    (h : RunsContig rs a c) : ∀ r ∈ rs, a.le r.lo ∧ r.hi.le c := by
  induction rs generalizing a with
  | nil => cases h
  | cons r rest ih =>
    cases rest with
    | nil =>
      rcases h with ⟨rfl, rfl, _⟩
      intro x hx; simp only [List.mem_singleton] at hx; subst hx
      exact ⟨aff_le_refl _, aff_le_refl _⟩
    | cons r' rs' =>
      rcases h with ⟨rfl, hhi, hlt, hrest⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hnext := ih hrest r' (List.mem_cons_self ..)
        exact ⟨aff_le_refl _, by rw [hhi]; exact aff_le_trans (aff_le_of_lt (runsContig_lo_lt_hi hrest r' (List.mem_cons_self ..))) hnext.2⟩
      · have hnext := ih hrest x hx'
        exact ⟨aff_le_trans (aff_le_of_lt (by rw [← hhi]; exact hlt)) hnext.1, hnext.2⟩

private theorem runsContig_buildPieces {segs : List SymSeg} {qs : List AffForm} {lo hi : AffForm}
    (hs : IsStrictSorted qs) (hhead : ∃ rest, qs = lo :: rest)
    (hne : qs ≠ []) (hlast : qs.getLast hne = hi) (hlen : 2 ≤ qs.length) :
    RunsContig (buildPieces segs qs) lo.shift hi.shift := by
  induction qs generalizing lo with
  | nil => exact absurd rfl hne
  | cons q1 rest ih =>
    rcases hhead with ⟨_, hq1⟩
    cases hq1
    cases rest with
    | nil => simp at hlen
    | cons q2 rs =>
      cases rs with
      | nil =>
        simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton] at hlast
        subst hlast
        exact ⟨rfl, rfl, aff_shift_lt hs.1⟩
      | cons q3 rs' =>
        rcases hs with ⟨hq12, hrest⟩
        have hne' : q2 :: q3 :: rs' ≠ [] := List.cons_ne_nil _ _
        rw [List.getLast_cons hne'] at hlast
        exact ⟨rfl, rfl, aff_shift_lt hq12,
          ih hrest ⟨q3 :: rs', rfl⟩ hne' hlast (by simp)⟩

private theorem runsContig_eval_cover {rs : List AlgRun} {a c : AffForm} {k : ℤ}
    (h : RunsContig rs a c) (hk1 : 1 ≤ k) (hT : (runsThresh rs : ℤ) < k) :
    (∀ r ∈ rs, r.lo.eval k < r.hi.eval k) ∧
    (∀ z : ℤ, a.eval k ≤ z → z < c.eval k →
      ∃ r ∈ rs, r.lo.eval k ≤ z ∧ z < r.hi.eval k) := by
  induction rs generalizing a with
  | nil => cases h
  | cons r rest ih =>
    cases rest with
    | nil =>
      rcases h with ⟨rfl, rfl, hlt⟩
      simp only [runsThresh] at hT
      have hT' : (orderThresh r.lo r.hi : ℤ) < k :=
        lt_of_le_of_lt (Int.ofNat_le.mpr (Nat.le_max_left _ _)) hT
      have hev : r.lo.eval k < r.hi.eval k := eval_lt_of_gt_orderThresh hlt hk1 hT'
      refine ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hev,
        fun z hlo hhi => ⟨r, List.mem_cons_self .., hlo, hhi⟩⟩
    | cons r' rs' =>
      rcases h with ⟨rfl, hhi_eq, hlt, hrest⟩
      simp only [runsThresh] at hT
      have hm1 : (orderThresh r.lo r.hi : ℤ) ≤ (max (orderThresh r.lo r.hi) (runsThresh (r' :: rs')) : ℕ) :=
        Int.ofNat_le.mpr (Nat.le_max_left _ _)
      have hm2 : (runsThresh (r' :: rs') : ℤ) ≤ (max (orderThresh r.lo r.hi) (runsThresh (r' :: rs')) : ℕ) :=
        Int.ofNat_le.mpr (Nat.le_max_right _ _)
      have hev : r.lo.eval k < r.hi.eval k :=
        eval_lt_of_gt_orderThresh hlt hk1 (lt_of_le_of_lt hm1 hT)
      rcases ih hrest (lt_of_le_of_lt hm2 hT) with ⟨ihlt, ihcov⟩
      refine ⟨fun x hx => ?_, fun z hlo hhi => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hev
        · exact ihlt x hx'
      · by_cases hz : z < r.hi.eval k
        · exact ⟨r, List.mem_cons_self .., hlo, hz⟩
        · have hge : r'.lo.eval k ≤ z := by rw [← hhi_eq]; omega
          rcases ihcov z hge hhi with ⟨rx, hrx, h1, h2⟩
          exact ⟨rx, List.mem_cons_of_mem _ hrx, h1, h2⟩

/-- Pointwise agreement of a run list with `G k`. -/
def RunsAgree (k : ℕ) (rs : List AlgRun) : Prop :=
  ∀ r ∈ rs, ∀ n : ℕ, r.lo.eval (k : ℤ) ≤ (n : ℤ) → (n : ℤ) < r.hi.eval (k : ℤ) → G k n = r.val

private theorem runsAgree_append {k : ℕ} {rs1 rs2 : List AlgRun}
    (h1 : RunsAgree k rs1) (h2 : RunsAgree k rs2) : RunsAgree k (rs1 ++ rs2) := by
  intro r hr
  rcases List.mem_append.mp hr with hr1 | hr2
  · exact h1 r hr1
  · exact h2 r hr2

private theorem runsAgree_pushMerge {k : ℕ} {r : AlgRun} {rs : List AlgRun} {b c : AffForm}
    (hhi : r.hi = b) (hrs : RunsContig rs b c)
    (hr : ∀ n : ℕ, r.lo.eval (k : ℤ) ≤ (n : ℤ) → (n : ℤ) < r.hi.eval (k : ℤ) → G k n = r.val)
    (hagree : RunsAgree k rs) : RunsAgree k (pushMerge r rs) := by
  cases rs with
  | nil => cases hrs
  | cons r' rest =>
    simp only [pushMerge]
    split_ifs with hv
    · intro x hx n hlo hhi_n
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · by_cases hsplit : (n : ℤ) < r.hi.eval (k : ℤ)
        · exact hr n hlo hsplit
        · have hlo' : r'.lo = b := by
            cases rest with
            | nil => exact hrs.1
            | cons _ _ => exact hrs.1
          have hge : r'.lo.eval (k : ℤ) ≤ (n : ℤ) := by rw [hlo', ← hhi]; omega
          rw [hv]
          exact hagree r' (List.mem_cons_self ..) n hge hhi_n
      · exact hagree x (List.mem_cons_of_mem _ hx') n hlo hhi_n
    · intro x hx n hlo hhi_n
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hr n hlo hhi_n
      · exact hagree x hx' n hlo hhi_n

private theorem runsAgree_mergeRuns {k : ℕ} {rs : List AlgRun} {a c : AffForm}
    (hc : RunsContig rs a c) (ha : RunsAgree k rs) : RunsAgree k (mergeRuns rs) := by
  induction rs generalizing a with
  | nil => cases hc
  | cons r rest ih =>
    cases rest with
    | nil => exact ha
    | cons r' rs' =>
      rcases hc with ⟨_, hhi, _, hrest⟩
      exact runsAgree_pushMerge hhi (runsContig_mergeRuns hrest) (ha r (List.mem_cons_self ..))
        (ih hrest (fun x hx => ha x (List.mem_cons_of_mem _ hx)))

/-- Breakpoint strict evaluation order from `RunsContig` and `runsThresh`. -/
private theorem breakpoints_strict_of_contig {rs : List AlgRun} {a c : AffForm} {k : ℤ}
    (hc : RunsContig rs a c) (hk1 : 1 ≤ k) (hT : (runsThresh rs : ℤ) < k) :
    (runBreakpoints rs).head? = some a ∧
    (runBreakpoints rs).getLast? = some c ∧
    ∀ i (hi : i + 1 < (runBreakpoints rs).length),
      ((runBreakpoints rs)[i]'(by omega)).eval k < ((runBreakpoints rs)[i + 1]'hi).eval k := by
  induction rs generalizing a with
  | nil => cases hc
  | cons r rest ih =>
    cases rest with
    | nil =>
      rcases hc with ⟨rfl, rfl, hlt⟩
      simp only [runsThresh] at hT
      have hT' : (orderThresh r.lo r.hi : ℤ) < k :=
        lt_of_le_of_lt (Int.ofNat_le.mpr (Nat.le_max_left _ _)) hT
      have hev := eval_lt_of_gt_orderThresh hlt hk1 hT'
      refine ⟨rfl, rfl, fun i hi => ?_⟩
      simp only [runBreakpoints, List.length_cons, List.length_nil] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      exact hev
    | cons r' rs' =>
      rcases hc with ⟨rfl, hhi, hlt, hrest⟩
      simp only [runsThresh] at hT
      have hm1 : (orderThresh r.lo r.hi : ℤ) ≤ (max (orderThresh r.lo r.hi) (runsThresh (r' :: rs')) : ℕ) :=
        Int.ofNat_le.mpr (Nat.le_max_left _ _)
      have hm2 : (runsThresh (r' :: rs') : ℤ) ≤ (max (orderThresh r.lo r.hi) (runsThresh (r' :: rs')) : ℕ) :=
        Int.ofNat_le.mpr (Nat.le_max_right _ _)
      have hev := eval_lt_of_gt_orderThresh hlt hk1 (lt_of_le_of_lt hm1 hT)
      rcases ih hrest (lt_of_le_of_lt hm2 hT) with ⟨ihHead, ihLast, ihStrict⟩
      have hne : runBreakpoints (r' :: rs') ≠ [] := by
        cases rs' <;> simp [runBreakpoints]
      have hheadVal : (runBreakpoints (r' :: rs'))[0]'(List.length_pos_of_ne_nil hne) = r'.lo := by
        cases rs' <;> simp [runBreakpoints]
      refine ⟨rfl, ?_, fun i hi => ?_⟩
      · simp only [runBreakpoints]
        rw [List.getLast?_cons, ihLast]
        rfl
      · simp only [runBreakpoints] at hi ⊢
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, hheadVal, ← hhi]
          exact hev
        | succ j =>
          simp only [List.getElem_cons_succ]
          exact ihStrict j (by simpa using hi)

/-! ## Section 5: Soundness of Symbolic-Interval Evaluation (Lemma 4) -/

private theorem clipPairs_thresh_mem {loB hiB : AffForm} {ps : List (AlgRun × AlgRun)}
    {r1 r2 : AlgRun} (hmem : (r1, r2) ∈ ps) :
    (clipPair loB hiB r1 r2).2 ≤ (clipPairs loB hiB ps).2 := by
  induction ps with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [List.mem_cons] at hmem
    unfold clipPairs
    dsimp only
    rcases hmem with heq | hrest
    · cases heq
      cases hcp : (clipPair loB hiB r1 r2).1 <;> dsimp only <;> omega
    · have := ih hrest
      cases hcp : (clipPair loB hiB a b).1 <;> dsimp only <;> omega

private theorem clipPairs_mem_iff {loB hiB : AffForm} {ps : List (AlgRun × AlgRun)} {seg : SymSeg} :
    seg ∈ (clipPairs loB hiB ps).1 ↔
      ∃ r1 r2, (r1, r2) ∈ ps ∧ (clipPair loB hiB r1 r2).1 = some seg := by
  induction ps with
  | nil => simp [clipPairs]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    unfold clipPairs
    dsimp only
    cases hcp : (clipPair loB hiB a b).1 with
    | none =>
      simp only [ih, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ⟨r1, r2, hm, hs⟩; exact ⟨r1, r2, Or.inr hm, hs⟩
      · rintro ⟨r1, r2, (⟨rfl, rfl⟩ | hm), hs⟩
        · rw [hcp] at hs; cases hs
        · exact ⟨r1, r2, hm, hs⟩
    | some s0 =>
      simp only [List.mem_cons, ih, Prod.mk.injEq]
      constructor
      · rintro (rfl | ⟨r1, r2, hm, hs⟩)
        · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, hcp⟩
        · exact ⟨r1, r2, Or.inr hm, hs⟩
      · rintro ⟨r1, r2, (⟨rfl, rfl⟩ | hm), hs⟩
        · rw [hcp] at hs; exact Or.inl (Option.some.inj hs).symm
        · exact Or.inr ⟨r1, r2, hm, hs⟩

private theorem clipPair_bounds {loB hiB : AffForm} (hB : loB.lt hiB) {r1 r2 : AlgRun}
    {seg : SymSeg} (h : (clipPair loB hiB r1 r2).1 = some seg) :
    loB.le seg.s ∧ seg.s.le hiB ∧ loB.le seg.t ∧ seg.t.le hiB := by
  unfold clipPair at h
  dsimp only at h
  by_cases hdisc : ((r1.hi.add r2.hi).subOne).le loB ∨ hiB.le (r1.lo.add r2.lo)
  · simp [hdisc] at h
  · simp only [hdisc, ↓reduceIte, Option.some.injEq] at h
    push Not at hdisc
    rcases hdisc with ⟨h1, h2⟩
    have hlo_lt_out : loB.lt ((r1.hi.add r2.hi).subOne) := (aff_not_le_iff_lt _ _).mp h1
    have hin_lt_hi : (r1.lo.add r2.lo).lt hiB := (aff_not_le_iff_lt _ _).mp h2
    subst h
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · split_ifs with hs
      · exact aff_le_refl _
      · exact (aff_not_lt_iff_le _ _).mp hs
    · split_ifs with hs
      · exact aff_le_of_lt hB
      · exact aff_le_of_lt hin_lt_hi
    · split_ifs with ht
      · exact aff_le_of_lt hlo_lt_out
      · exact aff_le_of_lt hB
    · split_ifs with ht
      · exact aff_le_of_lt ht
      · exact aff_le_refl _

/-- Exact Minkowski-interval equivalence for one clipped pair at any `k > T`. -/
private theorem clipPair_eval_iff {loB hiB : AffForm} {r1 r2 : AlgRun} {k m : ℤ}
    (hk1 : 1 ≤ k) (hT : ((clipPair loB hiB r1 r2).2 : ℤ) < k)
    (hm_lo : loB.eval k ≤ m) (hm_hi : m < hiB.eval k) :
    ((r1.lo.add r2.lo).eval k ≤ m ∧ m < ((r1.hi.add r2.hi).subOne).eval k) ↔
      ∃ seg, (clipPair loB hiB r1 r2).1 = some seg ∧
        seg.s.eval k ≤ m ∧ m < seg.t.eval k ∧ seg.val = r1.val ^^^ r2.val := by
  set pIn := r1.lo.add r2.lo
  set pOut := (r1.hi.add r2.hi).subOne
  unfold clipPair at hT ⊢
  dsimp only at hT ⊢
  by_cases hdisc : ((r1.hi.add r2.hi).subOne).le loB ∨ hiB.le (r1.lo.add r2.lo)
  · simp only [hdisc, ↓reduceIte] at hT ⊢
    simp only [reduceCtorEq, false_and, exists_false, iff_false, not_and, not_lt]
    intro hle
    have hT_out : (cmpThresh pOut loB : ℤ) < k :=
      lt_of_le_of_lt (Int.ofNat_le.mpr (Nat.le_max_left _ _)) hT
    have hT_in : (cmpThresh pIn hiB : ℤ) < k :=
      lt_of_le_of_lt (Int.ofNat_le.mpr (Nat.le_max_right _ _)) hT
    rcases hdisc with hout | hin
    · have hev : pOut.eval k ≤ loB.eval k := eval_le_of_gt_cmpThresh hout hk1 hT_out
      omega
    · have hev : hiB.eval k ≤ pIn.eval k := eval_le_of_gt_cmpThresh_symm hin hk1 hT_in
      omega
  · simp only [hdisc, ↓reduceIte, Option.some.injEq, exists_eq_left'] at hT ⊢
    have hT_in_lo : (cmpThresh pIn loB : ℤ) < k :=
      lt_of_le_of_lt (Int.ofNat_le.mpr (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))) hT
    have hT_out_hi : (cmpThresh pOut hiB : ℤ) < k :=
      lt_of_le_of_lt (Int.ofNat_le.mpr (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hT
    have hs_eq : (if pIn.lt loB then loB else pIn).eval k = max (loB.eval k) (pIn.eval k) := by
      split_ifs with hlt
      · have hev := eval_lt_of_gt_cmpThresh hlt hk1 hT_in_lo
        omega
      · have hle := (aff_not_lt_iff_le _ _).mp hlt
        have hev := eval_le_of_gt_cmpThresh_symm hle hk1 hT_in_lo
        omega
    have ht_eq : (if pOut.lt hiB then pOut else hiB).eval k = min (hiB.eval k) (pOut.eval k) := by
      split_ifs with hlt
      · have hev := eval_lt_of_gt_cmpThresh hlt hk1 hT_out_hi
        omega
      · have hle := (aff_not_lt_iff_le _ _).mp hlt
        have hev := eval_le_of_gt_cmpThresh_symm hle hk1 hT_out_hi
        omega
    rw [hs_eq, ht_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega, trivial⟩
    · rintro ⟨h1, h2, _⟩; exact ⟨by omega, by omega⟩

/-- One block step `symBlockStep c` preserves contiguity and agreement with `G k` for every
integer `k > T'`. -/
private theorem symBlockStep_sound {c : ℕ} (hc : 1 ≤ c) {runs : List AlgRun} {T : ℕ}
    (hcontig : RunsContig runs ⟨0, 0⟩ ⟨(c : ℤ), 0⟩)
    (hrunsT : runsThresh runs ≤ T)
    (hprev : ∀ k : ℕ, T < k → RunsAgree k runs) :
    let res := symBlockStep c runs T
    RunsContig res.1 ⟨0, 0⟩ ⟨(c : ℤ) + 1, 0⟩ ∧
    runsThresh res.1 ≤ res.2 ∧
    T ≤ res.2 ∧
    ∀ k : ℕ, res.2 < k → RunsAgree k res.1 := by
  dsimp only [symBlockStep]
  set loB : AffForm := ⟨(c : ℤ) - 1, 0⟩
  set hiB : AffForm := ⟨(c : ℤ), 0⟩
  have hB_lt : loB.lt hiB := Or.inl (by simp [loB, hiB])
  set cp := clipPairs loB hiB (runPairs runs)
  set segs := cp.1
  set tClip := cp.2
  set rawPts := loB :: hiB :: segs.flatMap (fun seg => [seg.s, seg.t])
  set events := sortDedupAff rawPts
  set tEv := max (chainThresh events) (boundaryEventThresh loB hiB events)
  set pieces := buildPieces segs events
  set merged := mergeRuns (runs ++ pieces)
  set tMerged := runsThresh merged
  set T' := max T (max tClip (max tEv tMerged))
  have hs_ev : IsStrictSorted events := sortDedupAff_strictSorted rawPts
  have hlo_mem : loB ∈ events := (mem_sortDedupAff _ _).mpr (by simp [rawPts])
  have hhi_mem : hiB ∈ events := (mem_sortDedupAff _ _).mpr (by simp [rawPts])
  have hev_bounds : ∀ x ∈ events, loB.le x ∧ x.le hiB := by
    intro x hx
    have hx' := (mem_sortDedupAff _ _).mp hx
    simp only [rawPts, List.mem_cons, List.mem_flatMap] at hx'
    rcases hx' with rfl | rfl | ⟨seg, hseg, hst⟩
    · exact ⟨aff_le_refl _, aff_le_of_lt hB_lt⟩
    · exact ⟨aff_le_of_lt hB_lt, aff_le_refl _⟩
    · rcases (clipPairs_mem_iff.mp hseg) with ⟨r1, r2, _, hcp⟩
      rcases clipPair_bounds hB_lt hcp with ⟨h1, h2, h3, h4⟩
      simp only [List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl
      · exact ⟨h1, h2⟩
      · exact ⟨h3, h4⟩
  have hhead_ev : ∃ rest, events = loB :: rest :=
    strictSorted_head_eq hs_ev hlo_mem (fun x hx => (hev_bounds x hx).1)
  have hne_ev : events ≠ [] := by rcases hhead_ev with ⟨rest, h⟩; rw [h]; exact List.cons_ne_nil _ _
  have hlast_ev : events.getLast hne_ev = hiB :=
    strictSorted_getLast_eq hs_ev hhi_mem (fun x hx => (hev_bounds x hx).2) hne_ev
  have hlen_ev : 2 ≤ events.length := by
    rcases hhead_ev with ⟨rest, h⟩
    cases rest with
    | nil =>
      rw [h] at hhi_mem
      simp only [List.mem_singleton] at hhi_mem
      exact absurd hhi_mem (fun heq => aff_lt_irrefl loB (heq ▸ hB_lt))
    | cons _ _ => rw [h]; simp
  have hp_contig : RunsContig pieces loB.shift hiB.shift :=
    runsContig_buildPieces hs_ev hhead_ev hne_ev hlast_ev hlen_ev
  have hloB_shift : loB.shift = ⟨(c : ℤ), 0⟩ := by
    change AffForm.mk ((c : ℤ) - 1 + 1) 0 = AffForm.mk (c : ℤ) 0
    congr 1; omega
  have hhiB_shift : hiB.shift = ⟨(c : ℤ) + 1, 0⟩ := by
    simp only [hiB, AffForm.shift]
  rw [hloB_shift, hhiB_shift] at hp_contig
  have hall_contig : RunsContig (runs ++ pieces) ⟨0, 0⟩ ⟨(c : ℤ) + 1, 0⟩ :=
    runsContig_append hcontig hp_contig
  have hm_contig : RunsContig merged ⟨0, 0⟩ ⟨(c : ℤ) + 1, 0⟩ :=
    runsContig_mergeRuns hall_contig
  refine ⟨hm_contig, by omega, by omega, fun k hk => ?_⟩
  have hk1 : 1 ≤ (k : ℤ) := by omega
  have hprev_k : RunsAgree k runs := hprev k (by omega)
  have hruns_cov := runsContig_eval_cover hcontig hk1 (by omega)
  -- Prove RunsAgree k pieces
  have hp_agree : RunsAgree k pieces := by
    -- Helper: every piece comes from consecutive events q1, q2 in events
    have hpieces_spec : ∀ qs : List AffForm, ∀ r ∈ buildPieces segs qs,
        ∃ q1 q2, (∃ pre suf, qs = pre ++ q1 :: q2 :: suf) ∧
          r = ⟨q1.shift, q2.shift, mex (activeVals segs q1)⟩ := by
      intro qs
      induction qs with
      | nil => intro r hr; simp [buildPieces] at hr
      | cons a rest ih =>
        cases rest with
        | nil => intro r hr; simp [buildPieces] at hr
        | cons b rs =>
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact ⟨a, b, ⟨[], rs, rfl⟩, rfl⟩
          · rcases ih r hr' with ⟨q1, q2, ⟨pre, suf, heq⟩, rfl⟩
            exact ⟨q1, q2, ⟨a :: pre, suf, by simp [heq]⟩, rfl⟩
    intro r hr n hlo_n hhi_n
    rcases hpieces_spec events r hr with ⟨q1, q2, hconsec, rfl⟩
    simp only [AffForm.eval_shift] at hlo_n hhi_n
    have hq1_mem : q1 ∈ events := by rcases hconsec with ⟨pre, suf, h⟩; rw [h]; simp
    have hq2_mem : q2 ∈ events := by rcases hconsec with ⟨pre, suf, h⟩; rw [h]; simp
    have hchainT : (chainThresh events : ℤ) < (k : ℤ) := by omega
    have hq1_ge_loB : loB.eval (k : ℤ) ≤ q1.eval (k : ℤ) :=
      eval_le_of_chainThresh hs_ev hk1 hchainT hlo_mem hq1_mem (hev_bounds q1 hq1_mem).1
    have hq2_le_hiB : q2.eval (k : ℤ) ≤ hiB.eval (k : ℤ) :=
      eval_le_of_chainThresh hs_ev hk1 hchainT hq2_mem hhi_mem (hev_bounds q2 hq2_mem).2
    have hloB_eval : loB.eval (k : ℤ) = ((c : ℤ) - 1) * (k : ℤ) := by simp [loB, AffForm.eval]
    have hhiB_eval : hiB.eval (k : ℤ) = (c : ℤ) * (k : ℤ) := by simp [hiB, AffForm.eval]
    have hkn : k ≤ n := by
      have : 0 ≤ ((c : ℤ) - 1) * (k : ℤ) := by nlinarith
      omega
    -- Set m = n - k; then m ∈ [q1.eval k, q2.eval k) ⊆ [(c-1)*k, c*k)
    set m : ℕ := n - k
    have hm_int : (m : ℤ) = (n : ℤ) - (k : ℤ) := by omega
    have hm_lo : q1.eval (k : ℤ) ≤ (m : ℤ) := by omega
    have hm_hi : (m : ℤ) < q2.eval (k : ℤ) := by omega
    have hm_loB : loB.eval (k : ℤ) ≤ (m : ℤ) := le_trans hq1_ge_loB hm_lo
    have hm_hiB : (m : ℤ) < hiB.eval (k : ℤ) := lt_of_lt_of_le hm_hi hq2_le_hiB
    -- Active value equivalence: w ∈ activeVals segs q1 ↔ ∃ a ≤ m, G k a ^^^ G k (m - a) = w
    have hactive_iff : ∀ w : ℕ,
        w ∈ activeVals segs q1 ↔ ∃ a ≤ m, G k a ^^^ G k (m - a) = w := by
      intro w
      constructor
      · intro hw
        simp only [activeVals, List.mem_map, List.mem_filter, decide_eq_true_eq] at hw
        rcases hw with ⟨seg, ⟨hseg_mem, hs_le, hq_lt⟩, rfl⟩
        have hs_ev_mem : seg.s ∈ events :=
          (mem_sortDedupAff _ _).mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_flatMap.mpr ⟨seg, hseg_mem, by simp⟩)))
        have ht_ev_mem : seg.t ∈ events :=
          (mem_sortDedupAff _ _).mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_flatMap.mpr ⟨seg, hseg_mem, by simp⟩)))
        have hs_eval : seg.s.eval (k : ℤ) ≤ (m : ℤ) :=
          le_trans (eval_le_of_chainThresh hs_ev hk1 hchainT hs_ev_mem hq1_mem hs_le) hm_lo
        have hq2_le_t : q2.le seg.t := by
          rcases no_mem_between_consec hs_ev hconsec ht_ev_mem with hle1 | hge2
          · exact absurd (aff_lt_of_lt_of_le hq_lt hle1) (aff_lt_irrefl q1)
          · exact hge2
        have ht_eval : (m : ℤ) < seg.t.eval (k : ℤ) :=
          lt_of_lt_of_le hm_hi (eval_le_of_chainThresh hs_ev hk1 hchainT hq2_mem ht_ev_mem hq2_le_t)
        rcases clipPairs_mem_iff.mp hseg_mem with ⟨r1, r2, hpair_mem, hcp⟩
        have hpair_le_tClip : (clipPair loB hiB r1 r2).2 ≤ tClip :=
          clipPairs_thresh_mem (loB := loB) (hiB := hiB) hpair_mem
        have hpairT : ((clipPair loB hiB r1 r2).2 : ℤ) < (k : ℤ) := by omega
        have hseg_val_eq : seg.val = r1.val ^^^ r2.val := by
          unfold clipPair at hcp; dsimp only at hcp
          by_cases hd : ((r1.hi.add r2.hi).subOne).le loB ∨ hiB.le (r1.lo.add r2.lo)
          · simp [hd] at hcp
          · simp only [hd, ↓reduceIte, Option.some.injEq] at hcp
            subst hcp; rfl
        have hmink := (clipPair_eval_iff hk1 hpairT hm_loB hm_hiB).mpr
          ⟨seg, hcp, hs_eval, ht_eval, hseg_val_eq⟩
        rcases runPairs_mem_left hpair_mem with ⟨hr1, hr2⟩
        have h1_nonempty := hruns_cov.1 r1 hr1
        have h2_nonempty := hruns_cov.1 r2 hr2
        have heval_ge_a : ∀ (rs : List AlgRun) (a b : AffForm), RunsContig rs a b →
            (runsThresh rs : ℤ) < (k : ℤ) → ∀ rx ∈ rs, a.eval (k : ℤ) ≤ rx.lo.eval (k : ℤ) := by
          intro rs
          induction rs with
          | nil => intro _ _ hc'; cases hc'
          | cons x xs ihx =>
            intro a' b' hc' htx rx hrx
            cases xs with
            | nil =>
              rcases hc' with ⟨rfl, rfl, _⟩
              simp only [List.mem_singleton] at hrx; subst hrx; exact le_rfl
            | cons y ys =>
              rcases hc' with ⟨rfl, hxhi, hxlt, hxs⟩
              simp only [runsThresh] at htx
              have hm1 : (orderThresh x.lo x.hi : ℤ) ≤ (max (orderThresh x.lo x.hi) (runsThresh (y :: ys)) : ℕ) :=
                Int.ofNat_le.mpr (Nat.le_max_left _ _)
              have hm2 : (runsThresh (y :: ys) : ℤ) ≤ (max (orderThresh x.lo x.hi) (runsThresh (y :: ys)) : ℕ) :=
                Int.ofNat_le.mpr (Nat.le_max_right _ _)
              have hxev := eval_lt_of_gt_orderThresh hxlt hk1 (lt_of_le_of_lt hm1 htx)
              rcases List.mem_cons.mp hrx with rfl | hrx'
              · exact le_rfl
              · have hnext := ihx y.lo b' hxs (lt_of_le_of_lt hm2 htx) rx hrx'
                rw [← hxhi] at hnext
                exact le_trans (le_of_lt hxev) hnext
        have h1_lo_nn : 0 ≤ r1.lo.eval (k : ℤ) := by
          have h0 := heval_ge_a runs ⟨0, 0⟩ ⟨(c : ℤ), 0⟩ hcontig (by omega) r1 hr1
          simpa [AffForm.eval] using h0
        have h2_lo_nn : 0 ≤ r2.lo.eval (k : ℤ) := by
          have h0 := heval_ge_a runs ⟨0, 0⟩ ⟨(c : ℤ), 0⟩ hcontig (by omega) r2 hr2
          simpa [AffForm.eval] using h0
        rw [AffForm.eval_add, AffForm.eval_subOne, AffForm.eval_add] at hmink
        -- Minkowski sum of nonempty integer intervals [L1, R1) + [L2, R2) = [L1+L2, R1+R2-1)
        set aZ : ℤ := min (r1.hi.eval (k : ℤ) - 1) ((m : ℤ) - r2.lo.eval (k : ℤ))
        have haZ_lo : r1.lo.eval (k : ℤ) ≤ aZ := by omega
        have haZ_hi : aZ < r1.hi.eval (k : ℤ) := by omega
        have hbZ_lo : r2.lo.eval (k : ℤ) ≤ (m : ℤ) - aZ := by omega
        have hbZ_hi : (m : ℤ) - aZ < r2.hi.eval (k : ℤ) := by omega
        have haZ_nn : 0 ≤ aZ := le_trans h1_lo_nn haZ_lo
        have haZ_le_m : aZ ≤ (m : ℤ) := by omega
        set aNat : ℕ := Int.toNat aZ
        have haNat_eq : (aNat : ℤ) = aZ := Int.toNat_of_nonneg haZ_nn
        have hmaNat_eq : ((m - aNat : ℕ) : ℤ) = (m : ℤ) - aZ := by omega
        have hga : G k aNat = r1.val := hprev_k r1 hr1 aNat (by omega) (by omega)
        have hgb : G k (m - aNat) = r2.val := hprev_k r2 hr2 (m - aNat) (by omega) (by omega)
        exact ⟨aNat, by omega, by rw [hga, hgb, hseg_val_eq]⟩
      · rintro ⟨a, ha_le, hxor⟩
        have ha_lt_ck : (a : ℤ) < (⟨(c : ℤ), 0⟩ : AffForm).eval (k : ℤ) := by
          simp only [AffForm.eval]; omega
        have hb_lt_ck : ((m - a : ℕ) : ℤ) < (⟨(c : ℤ), 0⟩ : AffForm).eval (k : ℤ) := by
          simp only [AffForm.eval]; omega
        rcases hruns_cov.2 (a : ℤ) (by simp [AffForm.eval]) ha_lt_ck with ⟨r1, hr1, hr1_lo, hr1_hi⟩
        rcases hruns_cov.2 ((m - a : ℕ) : ℤ) (by simp [AffForm.eval]) hb_lt_ck with ⟨r2, hr2, hr2_lo, hr2_hi⟩
        have hga : G k a = r1.val := hprev_k r1 hr1 a hr1_lo hr1_hi
        have hgb : G k (m - a) = r2.val := hprev_k r2 hr2 (m - a) hr2_lo hr2_hi
        -- Pick the ordered pair in runPairs runs
        have hpair_ord : ∃ p1 p2, (p1, p2) ∈ runPairs runs ∧
            p1.val ^^^ p2.val = w ∧
            (p1.lo.add p2.lo).eval (k : ℤ) ≤ (m : ℤ) ∧
            (m : ℤ) < ((p1.hi.add p2.hi).subOne).eval (k : ℤ) := by
          rcases runPairs_complete hr1 hr2 with h12 | h21
          · refine ⟨r1, r2, h12, by rw [← hga, ← hgb, hxor], ?_, ?_⟩
            · rw [AffForm.eval_add]; omega
            · rw [AffForm.eval_subOne, AffForm.eval_add]; omega
          · refine ⟨r2, r1, h21, by rw [Nat.xor_comm, ← hga, ← hgb, hxor], ?_, ?_⟩
            · rw [AffForm.eval_add]; omega
            · rw [AffForm.eval_subOne, AffForm.eval_add]; omega
        rcases hpair_ord with ⟨p1, p2, hpair_mem, hval_eq, hmink_lo, hmink_hi⟩
        have hpair_le_tClip : (clipPair loB hiB p1 p2).2 ≤ tClip :=
          clipPairs_thresh_mem (loB := loB) (hiB := hiB) hpair_mem
        have hpairT : ((clipPair loB hiB p1 p2).2 : ℤ) < (k : ℤ) := by omega
        rcases (clipPair_eval_iff hk1 hpairT hm_loB hm_hiB).mp ⟨hmink_lo, hmink_hi⟩ with
          ⟨seg, hcp, hs_eval, ht_eval, hseg_val⟩
        have hseg_mem : seg ∈ segs := clipPairs_mem_iff.mpr ⟨p1, p2, hpair_mem, hcp⟩
        have hs_ev_mem : seg.s ∈ events :=
          (mem_sortDedupAff _ _).mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_flatMap.mpr ⟨seg, hseg_mem, by simp⟩)))
        have ht_ev_mem : seg.t ∈ events :=
          (mem_sortDedupAff _ _).mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_flatMap.mpr ⟨seg, hseg_mem, by simp⟩)))
        have hs_le_q1 : seg.s.le q1 := by
          rcases no_mem_between_consec hs_ev hconsec hs_ev_mem with hle1 | hge2
          · exact hle1
          · have hge_eval := eval_le_of_chainThresh hs_ev hk1 hchainT hq2_mem hs_ev_mem hge2
            omega
        have hq1_lt_t : q1.lt seg.t := by
          rcases no_mem_between_consec hs_ev hconsec ht_ev_mem with hle1 | hge2
          · have hle_eval := eval_le_of_chainThresh hs_ev hk1 hchainT ht_ev_mem hq1_mem hle1
            omega
          · have hq1_lt_q2 : q1.lt q2 := by
              rcases hconsec with ⟨pre, suf, heq⟩
              have hsp : IsStrictSorted (pre ++ q1 :: q2 :: suf) := heq ▸ hs_ev
              clear heq hs_ev hcp hseg_mem hs_ev_mem ht_ev_mem hs_le_q1 hge2
              induction pre with
              | nil => exact hsp.1
              | cons a rest ih =>
                simp only [List.cons_append] at hsp
                cases h : rest ++ q1 :: q2 :: suf with
                | nil => exact absurd (congrArg List.length h) (by simp)
                | cons b bs =>
                  rw [h] at hsp
                  exact ih (by rw [h]; exact hsp.2)
            exact aff_lt_of_lt_of_le hq1_lt_q2 hge2
        simp only [activeVals, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨seg, ⟨hseg_mem, hs_le_q1, hq1_lt_t⟩, hseg_val.trans hval_eq⟩
    -- Conclude G k n = mex (activeVals segs q1)
    rw [G_eq_iff (by omega) hkn]
    constructor
    · intro w hw
      exact (hactive_iff w).mp (lt_mex_mem (activeVals segs q1) hw)
    · intro a ha heq
      exact mex_not_mem (activeVals segs q1) ((hactive_iff _).mpr ⟨a, ha, heq⟩)
  exact runsAgree_mergeRuns hall_contig (runsAgree_append hprev_k hp_agree)

/-- Core inductive invariant of `symRunAlgo M` for all `M ≥ 1`. -/
private theorem symRunAlgo_core (M : ℕ) (hM : 1 ≤ M) :
    let res := symRunAlgo M
    RunsContig res.1 ⟨0, 0⟩ ⟨(M : ℤ), 0⟩ ∧
    runsThresh res.1 ≤ res.2 ∧
    ∀ k : ℕ, res.2 < k → RunsAgree k res.1 := by
  induction M with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [symRunAlgo]
      refine ⟨⟨rfl, rfl, Or.inl (by decide)⟩, by simp [runsThresh, orderThresh], fun k hk => ?_⟩
      intro r hr n hlo hhi
      simp only [List.mem_singleton] at hr
      subst hr
      simp only [AffForm.eval, zero_mul, add_zero, one_mul] at hlo hhi
      exact G_of_lt (by omega)
    | succ m' =>
      rcases ih (by omega) with ⟨hc, ht, ha⟩
      have hstep := symBlockStep_sound (c := m' + 1) (by omega) hc ht ha
      have hcast : ((m' + 1 : ℕ) : ℤ) + 1 = ((m' + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast] at hstep
      exact ⟨hstep.1, hstep.2.1, hstep.2.2.2⟩

/-- **Lemma 4 (Soundness of Symbolic-Interval Evaluation)**:
For every horizon `M ≥ 1`, let `(runs, T) = symRunAlgo M` and `bps = runBreakpoints runs`.
Then for every integer `k > T`:
1. The evaluated breakpoints run strictly upward from `0` to `M * k`: `bps.head? = some (0, 0)`,
   `bps.getLast? = some (M, 0)`, and `E_k(bps[i]) < E_k(bps[i+1])` for every consecutive pair.
   (That each nonfinal run ends where the next begins is proved by the private
   `symRunAlgo_core` and is not part of this statement.)
2. Every run `r ∈ runs` agrees identically with `G k n` for all `n ∈ [E_k(r.lo), E_k(r.hi))`.
3. Every `n < M * k` is covered by a run `r ∈ runs` with `G k n = r.val`. -/
theorem lem_symbolic_soundness (M : ℕ) (hM : 1 ≤ M) :
    let (runs, T) := symRunAlgo M
    ∀ k : ℕ, T < k →
      ((runBreakpoints runs).head? = some ⟨0, 0⟩ ∧
       (runBreakpoints runs).getLast? = some ⟨(M : ℤ), 0⟩ ∧
       ∀ i (hi : i + 1 < (runBreakpoints runs).length),
         ((runBreakpoints runs)[i]'(by omega)).eval (k : ℤ) <
           ((runBreakpoints runs)[i + 1]'hi).eval (k : ℤ)) ∧
      (∀ r ∈ runs, ∀ n : ℕ,
        r.lo.eval (k : ℤ) ≤ (n : ℤ) → (n : ℤ) < r.hi.eval (k : ℤ) → G k n = r.val) ∧
      (∀ n < M * k, ∃ r ∈ runs,
        r.lo.eval (k : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) < r.hi.eval (k : ℤ) ∧ G k n = r.val) := by
  rcases symRunAlgo_core M hM with ⟨hcontig, hrunsT, hagree⟩
  intro k hk
  have hk1 : 1 ≤ (k : ℤ) := by omega
  have hT_runs : (runsThresh (symRunAlgo M).1 : ℤ) < (k : ℤ) := by omega
  have hbps := breakpoints_strict_of_contig hcontig hk1 hT_runs
  have hcov := runsContig_eval_cover hcontig hk1 hT_runs
  have hagr := hagree k hk
  refine ⟨hbps, hagr, fun n hn => ?_⟩
  have hlo : (⟨0, 0⟩ : AffForm).eval (k : ℤ) ≤ (n : ℤ) := by simp [AffForm.eval]
  have hhi : (n : ℤ) < (⟨(M : ℤ), 0⟩ : AffForm).eval (k : ℤ) := by
    simp only [AffForm.eval, add_zero]
    exact_mod_cast hn
  rcases hcov.2 (n : ℤ) hlo hhi with ⟨r, hr, h1, h2⟩
  exact ⟨r, hr, h1, h2, hagr r hr n h1 h2⟩

/-! ## Section 6: Breakpoint Invariant and Half-Range Bound (Theorem 5) -/

/-- Breakpoint invariant predicate: `b ≤ 0` and `φ(a, b) = a + 2 * b ≥ 1` for every non-origin
breakpoint (and `b ≤ 0`, `φ ≥ 0` everywhere). -/
def BpInv (p : AffForm) : Prop :=
  p.b ≤ 0 ∧ (p = ⟨0, 0⟩ ∨ 1 ≤ p.phi)

private theorem bpInv_zero : BpInv ⟨0, 0⟩ := ⟨le_rfl, Or.inl rfl⟩

private theorem bpInv_phi_nonneg {p : AffForm} (h : BpInv p) : 0 ≤ p.phi := by
  rcases h.2 with rfl | h1
  · simp [AffForm.phi]
  · omega

private theorem bpInv_nonorigin_phi {p : AffForm} (h : BpInv p) (hne : p ≠ ⟨0, 0⟩) :
    1 ≤ p.phi := by
  rcases h.2 with rfl | h1
  · exact absurd rfl hne
  · exact h1

/-- Key arithmetic inequality for Theorem 5(2), Case 1:
for any event `p` with `p.b ≤ 0` and `0 ≤ p.phi` and boundary `(c', 0)` with `0 ≤ c'`,
`cmpThresh p ⟨c', 0⟩ ≤ (c' + 1) / 2`. -/
private theorem cmpThresh_event_boundary {p : AffForm} {c' : ℕ}
    (hb : p.b ≤ 0) (hphi : 0 ≤ p.phi) :
    cmpThresh p ⟨(c' : ℤ), 0⟩ ≤ (c' + 1) / 2 := by
  unfold cmpThresh
  split_ifs with h1 h2
  · -- p ≺ (c', 0): since p.b ≤ 0, orderThresh = 0
    unfold orderThresh
    split_ifs with hc
    · have hpb0 : p.b = 0 := by dsimp only at hc; omega
      simp [hpb0]
    · exact Nat.zero_le _
  · -- (c', 0) ≺ p: p.a ≥ c' + 1 and (-p.b) / (p.a - c') ≤ (c' + 1) / 2
    unfold orderThresh
    split_ifs with hc
    · set d : ℤ := p.a - (c' : ℤ)
      have hd : 1 ≤ d := by dsimp only at hc; omega
      have hnb_nn : 0 ≤ -p.b := by omega
      have hphi' : 2 * (-p.b) ≤ p.a := by unfold AffForm.phi at hphi; omega
      set m : ℕ := (c' + 1) / 2
      have hcm : (c' : ℤ) ≤ 2 * (m : ℤ) := by omega
      have hlt_mul : -p.b < ((m : ℤ) + 1) * d := by
        by_cases hd1 : d = 1
        · have : 2 * (-p.b) ≤ (c' : ℤ) + 1 := by omega
          have : -p.b ≤ (m : ℤ) := by omega
          nlinarith
        · have hd2 : 2 ≤ d := by omega
          have : 2 * (-p.b) ≤ 2 * (m : ℤ) + d := by omega
          nlinarith
      have hdiv_lt : (0 - p.b) / d < (m : ℤ) + 1 := by
        rw [zero_sub]
        exact Int.ediv_lt_of_lt_mul (by omega) (by linarith)
      have hdiv_le : (0 - p.b) / d ≤ (m : ℤ) := by omega
      exact Int.toNat_le.mpr hdiv_le
    · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- Key arithmetic inequality for Theorem 5(2), Case 2:
for two events `q1 ≺ q2` inside `B_c = [(c-1, 0), (c, 0)]` with `b ≤ 0` and `0 ≤ phi`,
`orderThresh q1 q2 ≤ c / 2`. -/
private theorem orderThresh_in_block {q1 q2 : AffForm} {c : ℕ} (_hc : 1 ≤ c)
    (h1b : q1.b ≤ 0) (_h2b : q2.b ≤ 0) (h2phi : 0 ≤ q2.phi)
    (h1lo : (⟨(c : ℤ) - 1, 0⟩ : AffForm).le q1) (h2hi : q2.le ⟨(c : ℤ), 0⟩)
    (_hlt : q1.lt q2) : orderThresh q1 q2 ≤ c / 2 := by
  unfold orderThresh
  split_ifs with hcond
  · have hq1a : (c : ℤ) - 1 ≤ q1.a := by simp only [AffForm.le] at h1lo; omega
    have hq2a : q2.a ≤ (c : ℤ) := by simp only [AffForm.le] at h2hi; omega
    have ha1 : q1.a = (c : ℤ) - 1 := by omega
    have ha2 : q2.a = (c : ℤ) := by omega
    have hq1b0 : q1.b = 0 := by simp only [AffForm.le] at h1lo; omega
    have hphi2 : 2 * (-q2.b) ≤ (c : ℤ) := by unfold AffForm.phi at h2phi; omega
    have hdiv : (q1.b - q2.b) / (q2.a - q1.a) = -q2.b := by
      rw [ha1, ha2, hq1b0]; simp
    rw [hdiv]
    exact Int.toNat_le.mpr (by omega)
  · exact Nat.zero_le _

/-- Breakpoint-invariant preservation across `pushMerge` and `mergeRuns`. -/
private theorem bpInv_pushMerge {r : AlgRun} {rs : List AlgRun}
    (hr : BpInv r.lo ∧ BpInv r.hi) (hrs : ∀ x ∈ rs, BpInv x.lo ∧ BpInv x.hi) :
    ∀ x ∈ pushMerge r rs, BpInv x.lo ∧ BpInv x.hi := by
  cases rs with
  | nil =>
    intro x hx; simp only [pushMerge, List.mem_singleton] at hx; subst hx; exact hr
  | cons r' rest =>
    simp only [pushMerge]
    split_ifs with hv
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ⟨hr.1, (hrs r' (List.mem_cons_self ..)).2⟩
      · exact hrs x (List.mem_cons_of_mem _ hx')
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hr
      · exact hrs x hx'

private theorem bpInv_mergeRuns {rs : List AlgRun}
    (hrs : ∀ x ∈ rs, BpInv x.lo ∧ BpInv x.hi) :
    ∀ x ∈ mergeRuns rs, BpInv x.lo ∧ BpInv x.hi := by
  induction rs with
  | nil => intro x hx; cases hx
  | cons r rest ih =>
    exact bpInv_pushMerge (hrs r (List.mem_cons_self ..))
      (ih fun x hx => hrs x (List.mem_cons_of_mem _ hx))

/-- Universal breakpoint-pair threshold bound: for any `p, q` with `p.b ≤ 0`, `q.b ≤ 0`,
`1 ≤ q.phi`, and `q.a ≤ M`, we have `orderThresh p q ≤ M / 2` (in fact `≤ (M - 1) / 2`). -/
private theorem orderThresh_bp_le {p q : AffForm} {M : ℕ}
    (hpb : p.b ≤ 0) (_hqb : q.b ≤ 0) (hqphi : 1 ≤ q.phi) (hqa : q.a ≤ (M : ℤ)) :
    orderThresh p q ≤ M / 2 := by
  unfold orderThresh
  split_ifs with hcond
  · have hqneg : 2 * (-q.b) ≤ q.a - 1 := by unfold AffForm.phi at hqphi; omega
    have hnum : p.b - q.b ≤ (M / 2 : ℕ) := by omega
    have hd : 1 ≤ q.a - p.a := by omega
    have hdiv : (p.b - q.b) / (q.a - p.a) ≤ p.b - q.b :=
      Int.ediv_le_self (q.a - p.a) (by omega)
    exact Int.toNat_le.mpr (le_trans hdiv hnum)
  · exact Nat.zero_le _

/-- `runsThresh` bound directly from breakpoint invariant and `r.hi.a ≤ M`. -/
private theorem runsThresh_le_of_bpInv {rs : List AlgRun} {M : ℕ}
    (h : ∀ r ∈ rs, r.lo.b ≤ 0 ∧ r.hi.b ≤ 0 ∧ 1 ≤ r.hi.phi ∧ r.hi.a ≤ (M : ℤ)) :
    runsThresh rs ≤ M / 2 := by
  induction rs with
  | nil => simp [runsThresh]
  | cons r rest ih =>
    simp only [runsThresh]
    rcases h r (List.mem_cons_self ..) with ⟨h1, h2, h3, h4⟩
    exact Nat.max_le.mpr ⟨orderThresh_bp_le h1 h2 h3 h4,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- Breakpoint-invariant + `hi.a ≤ M` preservation across `pushMerge` and `mergeRuns`. -/
private theorem bpInv_a_pushMerge {r : AlgRun} {rs : List AlgRun} {M : ℤ}
    (hr : BpInv r.lo ∧ BpInv r.hi ∧ r.hi.a ≤ M)
    (hrs : ∀ x ∈ rs, BpInv x.lo ∧ BpInv x.hi ∧ x.hi.a ≤ M) :
    ∀ x ∈ pushMerge r rs, BpInv x.lo ∧ BpInv x.hi ∧ x.hi.a ≤ M := by
  cases rs with
  | nil =>
    intro x hx; simp only [pushMerge, List.mem_singleton] at hx; subst hx; exact hr
  | cons r' rest =>
    simp only [pushMerge]
    split_ifs with hv
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ⟨hr.1, (hrs r' (List.mem_cons_self ..)).2⟩
      · exact hrs x (List.mem_cons_of_mem _ hx')
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hr
      · exact hrs x hx'

private theorem bpInv_a_mergeRuns {rs : List AlgRun} {M : ℤ}
    (hrs : ∀ x ∈ rs, BpInv x.lo ∧ BpInv x.hi ∧ x.hi.a ≤ M) :
    ∀ x ∈ mergeRuns rs, BpInv x.lo ∧ BpInv x.hi ∧ x.hi.a ≤ M := by
  induction rs with
  | nil => intro x hx; cases hx
  | cons r rest ih =>
    exact bpInv_a_pushMerge (hrs r (List.mem_cons_self ..))
      (ih fun x hx => hrs x (List.mem_cons_of_mem _ hx))

private theorem bpInv_nonorigin_of_lt {p q : AffForm} (_hp : BpInv p) (hlt : p.lt q)
    (hp_ge : (⟨0, 0⟩ : AffForm).le p) : q ≠ ⟨0, 0⟩ := by
  intro hq
  subst hq
  exact aff_lt_irrefl ⟨0, 0⟩ (aff_lt_of_le_of_lt hp_ge hlt)

/-- One block step `symBlockStep c` preserves the breakpoint invariant (`b ≤ 0`, `a + 2b ≥ 1`
for non-origin breakpoints, `hi.a ≤ c + 1`) and keeps `T' ≤ (c + 1) / 2`. -/
private theorem symBlockStep_bpInv_and_thresh {c : ℕ} (hc : 1 ≤ c) {runs : List AlgRun} {T : ℕ}
    (hcontig : RunsContig runs ⟨0, 0⟩ ⟨(c : ℤ), 0⟩)
    (hbp : ∀ r ∈ runs, BpInv r.lo ∧ BpInv r.hi ∧ r.hi.a ≤ (c : ℤ))
    (hT : T ≤ c / 2) :
    let res := symBlockStep c runs T
    (∀ r ∈ res.1, BpInv r.lo ∧ BpInv r.hi ∧ r.hi.a ≤ (c : ℤ) + 1) ∧
    res.2 ≤ (c + 1) / 2 := by
  dsimp only [symBlockStep]
  set loB : AffForm := ⟨(c : ℤ) - 1, 0⟩
  set hiB : AffForm := ⟨(c : ℤ), 0⟩
  have hB_lt : loB.lt hiB := Or.inl (by simp [loB, hiB])
  set cp := clipPairs loB hiB (runPairs runs)
  set segs := cp.1
  set tClip := cp.2
  set rawPts := loB :: hiB :: segs.flatMap (fun seg => [seg.s, seg.t])
  set events := sortDedupAff rawPts
  set tEv := max (chainThresh events) (boundaryEventThresh loB hiB events)
  set pieces := buildPieces segs events
  set merged := mergeRuns (runs ++ pieces)
  set tMerged := runsThresh merged
  -- Every event point generated from a pair (r1, r2) satisfies b ≤ 0 and 0 ≤ phi
  have hpair_ev_inv : ∀ r1 r2, (r1, r2) ∈ runPairs runs →
      (r1.lo.add r2.lo).b ≤ 0 ∧ 0 ≤ (r1.lo.add r2.lo).phi ∧
      ((r1.hi.add r2.hi).subOne).b ≤ 0 ∧ 0 ≤ ((r1.hi.add r2.hi).subOne).phi := by
    intro r1 r2 hmem
    rcases runPairs_mem_left hmem with ⟨hr1, hr2⟩
    rcases hbp r1 hr1 with ⟨hlo1, hhi1, _⟩
    rcases hbp r2 hr2 with ⟨hlo2, hhi2, _⟩
    have hhi1_ne : r1.hi ≠ ⟨0, 0⟩ :=
      bpInv_nonorigin_of_lt hlo1 (runsContig_lo_lt_hi hcontig r1 hr1) (runsContig_bounds hcontig r1 hr1).1
    have hhi2_ne : r2.hi ≠ ⟨0, 0⟩ :=
      bpInv_nonorigin_of_lt hlo2 (runsContig_lo_lt_hi hcontig r2 hr2) (runsContig_bounds hcontig r2 hr2).1
    have hp1 : 0 ≤ r1.lo.phi := bpInv_phi_nonneg hlo1
    have hp2 : 0 ≤ r2.lo.phi := bpInv_phi_nonneg hlo2
    have hq1 : 1 ≤ r1.hi.phi := bpInv_nonorigin_phi hhi1 hhi1_ne
    have hq2 : 1 ≤ r2.hi.phi := bpInv_nonorigin_phi hhi2 hhi2_ne
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [AffForm.add]; have := hlo1.1; have := hlo2.1; omega
    · rw [AffForm.phi_add]; omega
    · simp only [AffForm.subOne, AffForm.add]; have := hhi1.1; have := hhi2.1; omega
    · rw [AffForm.phi_subOne, AffForm.phi_add]; omega
  -- 1. Bound tClip ≤ (c + 1) / 2 (Case 1 of Theorem 5(2))
  have htClip_le : tClip ≤ (c + 1) / 2 := by
    have hsub : ∀ ps : List (AlgRun × AlgRun),
        (∀ p ∈ ps, p ∈ runPairs runs) → (clipPairs loB hiB ps).2 ≤ (c + 1) / 2 := by
      intro ps hps
      induction ps with
      | nil => simp [clipPairs]
      | cons p rest ih =>
        rcases p with ⟨r1, r2⟩
        have hmem := hps (r1, r2) (List.mem_cons_self ..)
        rcases hpair_ev_inv r1 r2 hmem with ⟨hin_b, hin_phi, hout_b, hout_phi⟩
        have hc1 : cmpThresh ((r1.hi.add r2.hi).subOne) loB ≤ (c + 1) / 2 := by
          have h := cmpThresh_event_boundary (c' := c - 1) hout_b hout_phi
          have hloB_eq : loB = ⟨((c - 1 : ℕ) : ℤ), 0⟩ := by simp [loB]; omega
          rw [hloB_eq]; omega
        have hc2 : cmpThresh (r1.lo.add r2.lo) hiB ≤ (c + 1) / 2 :=
          cmpThresh_event_boundary (c' := c) hin_b hin_phi
        have hc3 : cmpThresh (r1.lo.add r2.lo) loB ≤ (c + 1) / 2 := by
          have h := cmpThresh_event_boundary (c' := c - 1) hin_b hin_phi
          have hloB_eq : loB = ⟨((c - 1 : ℕ) : ℤ), 0⟩ := by simp [loB]; omega
          rw [hloB_eq]; omega
        have hc4 : cmpThresh ((r1.hi.add r2.hi).subOne) hiB ≤ (c + 1) / 2 :=
          cmpThresh_event_boundary (c' := c) hout_b hout_phi
        have hpair_le : (clipPair loB hiB r1 r2).2 ≤ (c + 1) / 2 := by
          unfold clipPair; dsimp only
          split_ifs <;> omega
        have hrest_le := ih fun q hq => hps q (List.mem_cons_of_mem _ hq)
        unfold clipPairs; dsimp only
        cases (clipPair loB hiB r1 r2).1 <;> dsimp only <;> omega
    exact hsub (runPairs runs) fun _ h => h
  -- 2. Every event q ∈ events satisfies loB ⪯ q ⪯ hiB, q.b ≤ 0, 0 ≤ q.phi
  have hev_inv : ∀ q ∈ events, loB.le q ∧ q.le hiB ∧ q.b ≤ 0 ∧ 0 ≤ q.phi := by
    intro q hq
    have hq' := (mem_sortDedupAff _ _).mp hq
    simp only [rawPts, List.mem_cons, List.mem_flatMap] at hq'
    rcases hq' with rfl | rfl | ⟨seg, hseg, hst⟩
    · exact ⟨aff_le_refl _, aff_le_of_lt hB_lt, le_rfl, by simp [loB, AffForm.phi]; omega⟩
    · exact ⟨aff_le_of_lt hB_lt, aff_le_refl _, le_rfl, by simp [hiB, AffForm.phi]⟩
    · rcases clipPairs_mem_iff.mp hseg with ⟨r1, r2, hpair_mem, hcp⟩
      rcases clipPair_bounds hB_lt hcp with ⟨hs1, hs2, ht1, ht2⟩
      rcases hpair_ev_inv r1 r2 hpair_mem with ⟨hin_b, hin_phi, hout_b, hout_phi⟩
      have hseg_eq : seg.s = (if (r1.lo.add r2.lo).lt loB then loB else r1.lo.add r2.lo) ∧
          seg.t = (if ((r1.hi.add r2.hi).subOne).lt hiB then (r1.hi.add r2.hi).subOne else hiB) := by
        unfold clipPair at hcp; dsimp only at hcp
        by_cases hdisc : ((r1.hi.add r2.hi).subOne).le loB ∨ hiB.le (r1.lo.add r2.lo)
        · simp [hdisc] at hcp
        · simp only [hdisc, ↓reduceIte, Option.some.injEq] at hcp
          subst hcp; exact ⟨rfl, rfl⟩
      simp only [List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl
      · refine ⟨hs1, hs2, ?_, ?_⟩
        · rw [hseg_eq.1]; split_ifs <;> [exact le_rfl; exact hin_b]
        · rw [hseg_eq.1]
          split_ifs
          · simp [loB, AffForm.phi]; omega
          · exact hin_phi
      · refine ⟨ht1, ht2, ?_, ?_⟩
        · rw [hseg_eq.2]; split_ifs <;> [exact hout_b; exact le_rfl]
        · rw [hseg_eq.2]; split_ifs <;> [exact hout_phi; simp [hiB, AffForm.phi]]
  -- 3. Bound tEv ≤ (c + 1) / 2 (Case 2 of Theorem 5(2))
  have hchain_le : chainThresh events ≤ (c + 1) / 2 := by
    have hsub : ∀ qs : List AffForm, IsStrictSorted qs →
        (∀ q ∈ qs, loB.le q ∧ q.le hiB ∧ q.b ≤ 0 ∧ 0 ≤ q.phi) →
        chainThresh qs ≤ (c + 1) / 2 := by
      intro qs hs hq
      induction qs with
      | nil => simp [chainThresh]
      | cons q1 rest ih =>
        cases rest with
        | nil => simp [chainThresh]
        | cons q2 rs =>
          rcases hs with ⟨hq12, hrest⟩
          rcases hq q1 (List.mem_cons_self ..) with ⟨h1lo, _, h1b, _⟩
          rcases hq q2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨_, h2hi, h2b, h2phi⟩
          have h12 : orderThresh q1 q2 ≤ c / 2 :=
            orderThresh_in_block hc h1b h2b h2phi h1lo h2hi hq12
          have hrest_le := ih hrest fun x hx => hq x (List.mem_cons_of_mem _ hx)
          simp only [chainThresh]; omega
    exact hsub events (sortDedupAff_strictSorted rawPts) hev_inv
  have hbd_le : boundaryEventThresh loB hiB events ≤ (c + 1) / 2 := by
    have hsub : ∀ qs : List AffForm,
        (∀ q ∈ qs, q.b ≤ 0 ∧ 0 ≤ q.phi) →
        boundaryEventThresh loB hiB qs ≤ (c + 1) / 2 := by
      intro qs hq
      induction qs with
      | nil => simp [boundaryEventThresh]
      | cons q rest ih =>
        rcases hq q (List.mem_cons_self ..) with ⟨hqb, hqphi⟩
        have hc1 : cmpThresh q loB ≤ (c + 1) / 2 := by
          have h := cmpThresh_event_boundary (c' := c - 1) hqb hqphi
          have hloB_eq : loB = ⟨((c - 1 : ℕ) : ℤ), 0⟩ := by simp [loB]; omega
          rw [hloB_eq]; omega
        have hc2 : cmpThresh q hiB ≤ (c + 1) / 2 :=
          cmpThresh_event_boundary (c' := c) hqb hqphi
        have hrest_le := ih fun x hx => hq x (List.mem_cons_of_mem _ hx)
        simp only [boundaryEventThresh]; omega
    exact hsub events fun q hq => ⟨(hev_inv q hq).2.2.1, (hev_inv q hq).2.2.2⟩
  -- 4. Breakpoint invariant for pieces and merged runs
  have hp_bp : ∀ r ∈ pieces, BpInv r.lo ∧ BpInv r.hi ∧ r.hi.a ≤ (c : ℤ) + 1 := by
    have hsub : ∀ qs : List AffForm,
        (∀ q ∈ qs, q.le hiB ∧ q.b ≤ 0 ∧ 0 ≤ q.phi) →
        ∀ r ∈ buildPieces segs qs, BpInv r.lo ∧ BpInv r.hi ∧ r.hi.a ≤ (c : ℤ) + 1 := by
      intro qs hq
      induction qs with
      | nil => intro r hr; cases hr
      | cons q1 rest ih =>
        cases rest with
        | nil => intro r hr; cases hr
        | cons q2 rs =>
          intro r hr
          simp only [buildPieces, List.mem_cons] at hr
          rcases hr with rfl | hr'
          · rcases hq q1 (List.mem_cons_self ..) with ⟨_, h1b, h1phi⟩
            rcases hq q2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨h2hi, h2b, h2phi⟩
            have h2a : q2.a ≤ (c : ℤ) := by unfold AffForm.le at h2hi; simp [hiB] at h2hi; omega
            refine ⟨⟨h1b, Or.inr (by rw [AffForm.phi_shift]; omega)⟩,
              ⟨h2b, Or.inr (by rw [AffForm.phi_shift]; omega)⟩,
              by simp only [AffForm.shift]; omega⟩
          · exact ih (fun x hx => hq x (List.mem_cons_of_mem _ hx)) r hr'
    exact hsub events fun q hq => ⟨(hev_inv q hq).2.1, (hev_inv q hq).2.2.1, (hev_inv q hq).2.2.2⟩
  have hall_bp : ∀ r ∈ runs ++ pieces, BpInv r.lo ∧ BpInv r.hi ∧ r.hi.a ≤ (c : ℤ) + 1 := by
    intro r hr
    rcases List.mem_append.mp hr with hr1 | hr2
    · rcases hbp r hr1 with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by omega⟩
    · exact hp_bp r hr2
  have hm_bp : ∀ r ∈ merged, BpInv r.lo ∧ BpInv r.hi ∧ r.hi.a ≤ (c : ℤ) + 1 :=
    bpInv_a_mergeRuns hall_bp
  -- 5. Bound tMerged ≤ (c + 1) / 2 via the universal breakpoint-pair bound
  have hm_contig : RunsContig merged ⟨0, 0⟩ ⟨(c : ℤ) + 1, 0⟩ := by
    have hlo_mem : loB ∈ events := (mem_sortDedupAff _ _).mpr (by simp [rawPts])
    have hhi_mem : hiB ∈ events := (mem_sortDedupAff _ _).mpr (by simp [rawPts])
    have hs_ev : IsStrictSorted events := sortDedupAff_strictSorted rawPts
    have hhead_ev := strictSorted_head_eq hs_ev hlo_mem (fun x hx => (hev_inv x hx).1)
    have hne_ev : events ≠ [] := by rcases hhead_ev with ⟨rest, h⟩; rw [h]; exact List.cons_ne_nil _ _
    have hlast_ev := strictSorted_getLast_eq hs_ev hhi_mem (fun x hx => (hev_inv x hx).2.1) hne_ev
    have hlen_ev : 2 ≤ events.length := by
      rcases hhead_ev with ⟨rest, h⟩
      cases rest with
      | nil =>
        rw [h] at hhi_mem; simp only [List.mem_singleton] at hhi_mem
        exact absurd hhi_mem (fun heq => aff_lt_irrefl loB (heq ▸ hB_lt))
      | cons _ _ => rw [h]; simp
    have hpc := runsContig_buildPieces (segs := segs) hs_ev hhead_ev hne_ev hlast_ev hlen_ev
    have hloS : loB.shift = ⟨(c : ℤ), 0⟩ := by simp [loB, AffForm.shift]
    have hhiS : hiB.shift = ⟨(c : ℤ) + 1, 0⟩ := by simp [hiB, AffForm.shift]
    rw [hloS, hhiS] at hpc
    exact runsContig_mergeRuns (runsContig_append hcontig hpc)
  have htMerged_le : tMerged ≤ (c + 1) / 2 := by
    apply runsThresh_le_of_bpInv (M := c + 1)
    intro r hr
    rcases hm_bp r hr with ⟨hlo, hhi, ha⟩
    have hne : r.hi ≠ ⟨0, 0⟩ :=
      bpInv_nonorigin_of_lt hlo (runsContig_lo_lt_hi hm_contig r hr)
        (runsContig_bounds hm_contig r hr).1
    exact ⟨hlo.1, hhi.1, bpInv_nonorigin_phi hhi hne, by exact_mod_cast ha⟩
  exact ⟨hm_bp, by omega⟩

/-- Inductive proof of the breakpoint invariant and `T(M) ≤ M / 2` for all `M ≥ 1`. -/
private theorem symRunAlgo_bpInv_and_thresh (M : ℕ) (hM : 1 ≤ M) :
    let res := symRunAlgo M
    (∀ r ∈ res.1, BpInv r.lo ∧ BpInv r.hi ∧ r.hi.a ≤ (M : ℤ)) ∧
    res.2 ≤ M / 2 := by
  induction M with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [symRunAlgo]
      refine ⟨fun r hr => ?_, by omega⟩
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨bpInv_zero, ⟨le_rfl, Or.inr (by simp [AffForm.phi])⟩, le_rfl⟩
    | succ m' =>
      rcases ih (by omega) with ⟨hbp, hT⟩
      have hcontig := (symRunAlgo_core (m' + 1) (by omega)).1
      have hstep := symBlockStep_bpInv_and_thresh (c := m' + 1) (by omega) hcontig hbp hT
      simpa only [symRunAlgo, Nat.cast_succ] using hstep

private theorem runBreakpoints_mem_run {rs : List AlgRun} {p : AffForm}
    (hp : p ∈ runBreakpoints rs) : ∃ r ∈ rs, p = r.lo ∨ p = r.hi := by
  induction rs with
  | nil => cases hp
  | cons r rest ih =>
    cases rest with
    | nil =>
      simp only [runBreakpoints, List.mem_cons, List.not_mem_nil, or_false] at hp
      exact ⟨r, List.mem_cons_self .., hp⟩
    | cons r' rs' =>
      simp only [runBreakpoints, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact ⟨r, List.mem_cons_self .., Or.inl rfl⟩
      · rcases ih hp' with ⟨rx, hrx, heq⟩
        exact ⟨rx, List.mem_cons_of_mem _ hrx, heq⟩

/-- **Theorem 5 (Breakpoint Invariant and Half-Range Bound)**:
1. For every horizon `M ≥ 1`, every non-origin breakpoint `p ≠ (0, 0)` of the final run list
   `runBreakpoints (symRunAlgo M).1` satisfies `p.b ≤ 0` and `p.phi = p.a + 2 * p.b ≥ 1`.
2. For every horizon `M ≥ 1`, the recorded comparison threshold satisfies `T(M) ≤ M / 2`;
   consequently, for every integer `k > M / 2` and every `0 ≤ n < M * k`, `symRunAlgo M` agrees
   identically with `G k n`.
3. In particular, for every integer `k ≥ 2`, taking `M = 2 * k - 1` yields exact agreement on
   `[0, (2 * k - 1) * k)`, which strictly contains `[0, k^2)` (`k * k < (2 * k - 1) * k`). -/
theorem thm_threshold_bound :
    (∀ M : ℕ, 1 ≤ M → ∀ p ∈ runBreakpoints (symRunAlgo M).1,
      p ≠ ⟨0, 0⟩ → p.b ≤ 0 ∧ 1 ≤ p.phi) ∧
    (∀ M : ℕ, 1 ≤ M →
      (symRunAlgo M).2 ≤ M / 2 ∧
      ∀ k : ℕ, M / 2 < k → ∀ n < M * k,
        ∃ r ∈ (symRunAlgo M).1,
          r.lo.eval (k : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) < r.hi.eval (k : ℤ) ∧ G k n = r.val) ∧
    (∀ k : ℕ, 2 ≤ k →
      k * k < (2 * k - 1) * k ∧
      ∀ n < (2 * k - 1) * k,
        ∃ r ∈ (symRunAlgo (2 * k - 1)).1,
          r.lo.eval (k : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) < r.hi.eval (k : ℤ) ∧ G k n = r.val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M hM p hp hne
    rcases runBreakpoints_mem_run hp with ⟨r, hr, rfl | rfl⟩
    · have hinv := ((symRunAlgo_bpInv_and_thresh M hM).1 r hr).1
      exact ⟨hinv.1, bpInv_nonorigin_phi hinv hne⟩
    · have hinv := ((symRunAlgo_bpInv_and_thresh M hM).1 r hr).2.1
      exact ⟨hinv.1, bpInv_nonorigin_phi hinv hne⟩
  · intro M hM
    have hT := (symRunAlgo_bpInv_and_thresh M hM).2
    refine ⟨hT, fun k hk n hn => ?_⟩
    exact (lem_symbolic_soundness M hM k (by omega)).2.2 n hn
  · intro k hk
    have hlt : k * k < (2 * k - 1) * k := by
      have h1 : k < 2 * k - 1 := by omega
      exact Nat.mul_lt_mul_of_pos_right h1 (by omega)
    have hM : 1 ≤ 2 * k - 1 := by omega
    have hT := (symRunAlgo_bpInv_and_thresh (2 * k - 1) hM).2
    have hgt : (symRunAlgo (2 * k - 1)).2 < k := by omega
    exact ⟨hlt, fun n hn => (lem_symbolic_soundness (2 * k - 1) hM k hgt).2.2 n hn⟩

/-! ## Section 7: Structural Consequences Beyond Block 69 (Proposition 6(2)) -/

/-- **Proposition 6(2) Structural Consequences (Beyond Block 69)**:
Conditional on the explicit hypothesis `h13 : ∀ k, 265 ≤ k → G k (8255 * k - 2441) = 0`
(an external-sweep hypothesis not proved inside Lean; this theorem neither proves `h13` nor
excludes intervening losing lengths between `69 * k - 19` and `8255 * k - 2441` to establish
that `8255 * k - 2441` has exact rank 13):
1. `8255 * k - 2441` lies strictly above `69 * k - 19` for every `k ≥ 265`.
2. For every `k ≥ 8255`, `8255 * k - 2441` lies strictly between `69 * k - 19` and `k^2`
   (refuting the naive gap claim between `69 * k - 19` and `k^2`, first at
   `8255^2 - 2441 = 68142584 < 68145025 = 8255^2`).
3. Every "simple" game (having no losing length outside `[0, k) ∪ flammenkampTwelve k`)
   necessarily satisfies `k < 265`. -/
theorem prop_beyond_block69_consequences
    (h13 : ∀ k : ℕ, 265 ≤ k → G k (8255 * k - 2441) = 0) :
    (8255 * 8255 - 2441 = 68142584 ∧ 68142584 < 8255 * 8255) ∧
    (∀ k : ℕ, 8255 ≤ k →
      69 * k - 19 < 8255 * k - 2441 ∧
      8255 * k - 2441 < k * k ∧
      G k (8255 * k - 2441) = 0 ∧
      IsLosing k (8255 * k - 2441)) ∧
    (∀ k : ℕ, 265 ≤ k →
      ¬ (∀ n : ℕ, k ≤ n → G k n = 0 → n ∈ flammenkampTwelve k)) := by
  refine ⟨⟨by decide, by decide⟩, ?_, ?_⟩
  · intro k hk
    have h0 : G k (8255 * k - 2441) = 0 := h13 k (by omega)
    have hmul : 8255 * k ≤ k * k := Nat.mul_le_mul_right k hk
    refine ⟨by omega, by omega, h0, (isLosing_iff_G_eq_zero (by omega)).mpr h0⟩
  · intro k hk hall
    have h0 : G k (8255 * k - 2441) = 0 := h13 k hk
    have hmem : 8255 * k - 2441 ∈ flammenkampTwelve k := hall (8255 * k - 2441) (by omega) h0
    simp only [flammenkampTwelve, flammenkampPairs, List.map, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
    omega

end OctalGameTwelve

