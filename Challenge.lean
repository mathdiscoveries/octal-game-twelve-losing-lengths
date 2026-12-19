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
# Challenge: Flammenkamp's Twelve Losing Lengths for the Octal Game `.0^(k-1)7`

Every definition below has the same mathematical content and fields as in the
`OctalGameTwelve` library, whose `Form` and `SymRun` also derive `DecidableEq` and `Repr`. The compared
theorems are stated with `sorry`; `Solution.lean` imports the library, which proves them.
-/

@[expose] public section

namespace OctalGameTwelve

/-! ## Definitions: the game `.0^(k-1)7` and its Sprague–Grundy function -/

/-- Fuelled linear search for the least natural number `≥ m` not belonging to `s`. -/
def mexAux (s : List ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => m
  | fuel + 1 => if m ∈ s then mexAux s (m + 1) fuel else m

/-- Minimum excluded natural number (`mex`) of a finite list `s`. -/
def mex (s : List ℕ) : ℕ := mexAux s 0 (s.length + 1)

/-- Sprague–Grundy (nim) value `G k n` of a single row of `n` pins in the octal game `.0^(k-1)7`
(each move removes `k` adjacent pins, leaving two rows of lengths `a` and `n - k - a`). -/
def G (k n : ℕ) : ℕ :=
  if _h : 0 < k ∧ k ≤ n then
    mex ((List.range (n - k + 1)).attach.map fun ⟨a, _ha⟩ =>
      G k a ^^^ G k (n - k - a))
  else 0
termination_by n
decreasing_by
  · have := List.mem_range.mp _ha; omega
  · have := List.mem_range.mp _ha; omega

/-- One legal move in the remove-`k`-pins game `.0^(k-1)7` on a list of row lengths:
choose a row of length `n ≥ k` and remove `k` adjacent pins leaving `a` pins to the left and
`n - k - a` pins to the right. -/
inductive Move (k : ℕ) : List ℕ → List ℕ → Prop
  | split {pre suf : List ℕ} {n a : ℕ} (hn : k ≤ n) (ha : a ≤ n - k) :
      Move k (pre ++ n :: suf) (pre ++ a :: (n - k - a) :: suf)

/-- A move strictly lowers the total number of pins (used for well-founded recursion). -/
theorem Move.sum_lt {k : ℕ} {P Q : List ℕ} (hk : 0 < k) (h : Move k P Q) :
    Q.sum < P.sum := by
  cases h with
  | split hn ha =>
    simp only [List.sum_append, List.sum_cons]
    omega

/-- Auxiliary well-founded definition of normal-play winning positions (indexed by total pins). -/
def IsWinningPosAux (k : ℕ) : (m : ℕ) → (P : List ℕ) → P.sum = m → Prop
  | _, P, _hm =>
    if _hk : 0 < k then
      ∃ Q, ∃ _hmove : Move k P Q, ¬ IsWinningPosAux k Q.sum Q rfl
    else False
termination_by m => m
decreasing_by
  subst _hm
  exact Move.sum_lt _hk _hmove

/-- Normal-play winning position (N-position): the player to move has a move to a losing position. -/
def IsWinningPos (k : ℕ) (P : List ℕ) : Prop :=
  IsWinningPosAux k P.sum P rfl

/-- Normal-play losing position (P-position): every legal move leads to a winning position. -/
def IsLosingPos (k : ℕ) (P : List ℕ) : Prop :=
  ¬ IsWinningPos k P

/-- Single-row losing length: starting from one row of `n` pins, the player to move loses. -/
def IsLosing (k n : ℕ) : Prop :=
  IsLosingPos k [n]

/-- Nim-sum (bitwise XOR) of the Grundy values of all rows in a position. -/
def xorSum (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | n :: rest => G k n ^^^ xorSum k rest

/-- The twelve `(α, β)` coefficient pairs conjectured by Achim Flammenkamp. -/
def flammenkampPairs : List (ℕ × ℕ) :=
  [(3, 1), (5, 1), (9, 3), (13, 5), (17, 5), (21, 7),
   (29, 9), (33, 11), (41, 11), (49, 13), (65, 19), (69, 19)]

/-- Flammenkamp's twelve losing lengths `α * k - β` for parameter `k`. -/
def flammenkampTwelve (k : ℕ) : List ℕ :=
  flammenkampPairs.map fun p => p.1 * k - p.2

/-! ## Definitions: the 175-run symbolic pattern on `[0, 70 * k)` -/

/-- Affine form `a * k - c` (pure `Nat` representation, valid when `c ≤ a * k`). -/
structure Form where
  a : ℕ
  c : ℕ

/-- Evaluate the form `a * k - c` at `k`. -/
def Form.eval (f : Form) (k : ℕ) : ℕ := f.a * k - f.c

/-- A symbolic inclusive run `[l(k), r(k)]` of constant Sprague–Grundy value `val`. -/
structure SymRun where
  l : Form
  r : Form
  val : ℕ

def symRuns70B0 : List SymRun := [
  ⟨⟨0, 0⟩, ⟨1, 1⟩, 0⟩,
  ⟨⟨1, 0⟩, ⟨2, 1⟩, 1⟩,
  ⟨⟨2, 0⟩, ⟨3, 2⟩, 2⟩,
  ⟨⟨3, 1⟩, ⟨3, 1⟩, 0⟩,
  ⟨⟨3, 0⟩, ⟨4, 2⟩, 3⟩,
  ⟨⟨4, 1⟩, ⟨5, 2⟩, 1⟩,
  ⟨⟨5, 1⟩, ⟨5, 1⟩, 0⟩,
  ⟨⟨5, 0⟩, ⟨6, 3⟩, 4⟩,
  ⟨⟨6, 2⟩, ⟨7, 3⟩, 3⟩,
  ⟨⟨7, 2⟩, ⟨8, 3⟩, 2⟩,
  ⟨⟨8, 2⟩, ⟨9, 4⟩, 4⟩,
  ⟨⟨9, 3⟩, ⟨9, 3⟩, 0⟩,
  ⟨⟨9, 2⟩, ⟨10, 4⟩, 5⟩,
  ⟨⟨10, 3⟩, ⟨11, 4⟩, 2⟩,
  ⟨⟨11, 3⟩, ⟨12, 4⟩, 3⟩,
  ⟨⟨12, 3⟩, ⟨13, 6⟩, 5⟩
]

def symRuns70B1 : List SymRun := [
  ⟨⟨13, 5⟩, ⟨13, 5⟩, 0⟩,
  ⟨⟨13, 4⟩, ⟨14, 5⟩, 1⟩,
  ⟨⟨14, 4⟩, ⟨15, 5⟩, 3⟩,
  ⟨⟨15, 4⟩, ⟨16, 6⟩, 2⟩,
  ⟨⟨16, 5⟩, ⟨17, 7⟩, 4⟩,
  ⟨⟨17, 6⟩, ⟨17, 6⟩, 1⟩,
  ⟨⟨17, 5⟩, ⟨17, 5⟩, 0⟩,
  ⟨⟨17, 4⟩, ⟨18, 6⟩, 5⟩,
  ⟨⟨18, 5⟩, ⟨19, 7⟩, 6⟩,
  ⟨⟨19, 6⟩, ⟨19, 6⟩, 2⟩,
  ⟨⟨19, 5⟩, ⟨20, 8⟩, 3⟩,
  ⟨⟨20, 7⟩, ⟨20, 6⟩, 7⟩,
  ⟨⟨20, 5⟩, ⟨21, 8⟩, 8⟩,
  ⟨⟨21, 7⟩, ⟨21, 7⟩, 0⟩,
  ⟨⟨21, 6⟩, ⟨21, 6⟩, 1⟩,
  ⟨⟨21, 5⟩, ⟨22, 7⟩, 9⟩
]

def symRuns70B2 : List SymRun := [
  ⟨⟨22, 6⟩, ⟨23, 9⟩, 7⟩,
  ⟨⟨23, 8⟩, ⟨23, 8⟩, 2⟩,
  ⟨⟨23, 7⟩, ⟨23, 7⟩, 3⟩,
  ⟨⟨23, 6⟩, ⟨24, 9⟩, 2⟩,
  ⟨⟨24, 8⟩, ⟨24, 8⟩, 3⟩,
  ⟨⟨24, 7⟩, ⟨24, 7⟩, 9⟩,
  ⟨⟨24, 6⟩, ⟨25, 9⟩, 5⟩,
  ⟨⟨25, 8⟩, ⟨25, 8⟩, 1⟩,
  ⟨⟨25, 7⟩, ⟨26, 9⟩, 4⟩,
  ⟨⟨26, 8⟩, ⟨26, 8⟩, 8⟩,
  ⟨⟨26, 7⟩, ⟨27, 10⟩, 6⟩,
  ⟨⟨27, 9⟩, ⟨27, 9⟩, 5⟩,
  ⟨⟨27, 8⟩, ⟨27, 8⟩, 2⟩,
  ⟨⟨27, 7⟩, ⟨28, 10⟩, 3⟩,
  ⟨⟨28, 9⟩, ⟨28, 9⟩, 10⟩,
  ⟨⟨28, 8⟩, ⟨29, 10⟩, 4⟩
]

def symRuns70B3 : List SymRun := [
  ⟨⟨29, 9⟩, ⟨29, 9⟩, 0⟩,
  ⟨⟨29, 8⟩, ⟨30, 10⟩, 5⟩,
  ⟨⟨30, 9⟩, ⟨30, 9⟩, 9⟩,
  ⟨⟨30, 8⟩, ⟨30, 8⟩, 10⟩,
  ⟨⟨30, 7⟩, ⟨31, 11⟩, 9⟩,
  ⟨⟨31, 10⟩, ⟨31, 9⟩, 3⟩,
  ⟨⟨31, 8⟩, ⟨32, 11⟩, 2⟩,
  ⟨⟨32, 10⟩, ⟨32, 10⟩, 8⟩,
  ⟨⟨32, 9⟩, ⟨33, 12⟩, 5⟩,
  ⟨⟨33, 11⟩, ⟨33, 11⟩, 0⟩,
  ⟨⟨33, 10⟩, ⟨33, 10⟩, 1⟩,
  ⟨⟨33, 9⟩, ⟨34, 11⟩, 4⟩,
  ⟨⟨34, 10⟩, ⟨34, 10⟩, 12⟩,
  ⟨⟨34, 9⟩, ⟨35, 14⟩, 15⟩,
  ⟨⟨35, 13⟩, ⟨35, 13⟩, 13⟩,
  ⟨⟨35, 12⟩, ⟨35, 11⟩, 2⟩
]

def symRuns70B4 : List SymRun := [
  ⟨⟨35, 10⟩, ⟨35, 10⟩, 5⟩,
  ⟨⟨35, 9⟩, ⟨36, 12⟩, 3⟩,
  ⟨⟨36, 11⟩, ⟨36, 11⟩, 9⟩,
  ⟨⟨36, 10⟩, ⟨37, 13⟩, 4⟩,
  ⟨⟨37, 12⟩, ⟨37, 12⟩, 1⟩,
  ⟨⟨37, 11⟩, ⟨37, 11⟩, 4⟩,
  ⟨⟨37, 10⟩, ⟨38, 13⟩, 1⟩,
  ⟨⟨38, 12⟩, ⟨38, 12⟩, 5⟩,
  ⟨⟨38, 11⟩, ⟨39, 14⟩, 14⟩,
  ⟨⟨39, 13⟩, ⟨39, 12⟩, 3⟩,
  ⟨⟨39, 11⟩, ⟨40, 13⟩, 2⟩,
  ⟨⟨40, 12⟩, ⟨40, 11⟩, 8⟩,
  ⟨⟨40, 10⟩, ⟨41, 15⟩, 16⟩,
  ⟨⟨41, 14⟩, ⟨41, 14⟩, 14⟩,
  ⟨⟨41, 13⟩, ⟨41, 13⟩, 5⟩,
  ⟨⟨41, 12⟩, ⟨41, 12⟩, 1⟩
]

def symRuns70B5 : List SymRun := [
  ⟨⟨41, 11⟩, ⟨41, 11⟩, 0⟩,
  ⟨⟨41, 10⟩, ⟨42, 16⟩, 14⟩,
  ⟨⟨42, 15⟩, ⟨42, 13⟩, 9⟩,
  ⟨⟨42, 12⟩, ⟨43, 16⟩, 15⟩,
  ⟨⟨43, 15⟩, ⟨43, 15⟩, 16⟩,
  ⟨⟨43, 14⟩, ⟨43, 13⟩, 2⟩,
  ⟨⟨43, 12⟩, ⟨43, 12⟩, 3⟩,
  ⟨⟨43, 11⟩, ⟨44, 15⟩, 6⟩,
  ⟨⟨44, 14⟩, ⟨44, 13⟩, 13⟩,
  ⟨⟨44, 12⟩, ⟨45, 16⟩, 17⟩,
  ⟨⟨45, 15⟩, ⟨45, 14⟩, 15⟩,
  ⟨⟨45, 13⟩, ⟨46, 15⟩, 4⟩,
  ⟨⟨46, 14⟩, ⟨46, 14⟩, 1⟩,
  ⟨⟨46, 13⟩, ⟨46, 13⟩, 14⟩,
  ⟨⟨46, 12⟩, ⟨47, 16⟩, 2⟩,
  ⟨⟨47, 15⟩, ⟨47, 15⟩, 6⟩
]

def symRuns70B6 : List SymRun := [
  ⟨⟨47, 14⟩, ⟨47, 14⟩, 3⟩,
  ⟨⟨47, 13⟩, ⟨47, 13⟩, 7⟩,
  ⟨⟨47, 12⟩, ⟨48, 16⟩, 3⟩,
  ⟨⟨48, 15⟩, ⟨48, 15⟩, 16⟩,
  ⟨⟨48, 14⟩, ⟨48, 14⟩, 12⟩,
  ⟨⟨48, 13⟩, ⟨49, 17⟩, 16⟩,
  ⟨⟨49, 16⟩, ⟨49, 15⟩, 8⟩,
  ⟨⟨49, 14⟩, ⟨49, 14⟩, 5⟩,
  ⟨⟨49, 13⟩, ⟨49, 13⟩, 0⟩,
  ⟨⟨49, 12⟩, ⟨50, 16⟩, 5⟩,
  ⟨⟨50, 15⟩, ⟨50, 15⟩, 9⟩,
  ⟨⟨50, 14⟩, ⟨51, 18⟩, 18⟩,
  ⟨⟨51, 17⟩, ⟨51, 17⟩, 12⟩,
  ⟨⟨51, 16⟩, ⟨51, 16⟩, 7⟩,
  ⟨⟨51, 15⟩, ⟨51, 14⟩, 2⟩,
  ⟨⟨51, 13⟩, ⟨52, 18⟩, 6⟩
]

def symRuns70B7 : List SymRun := [
  ⟨⟨52, 17⟩, ⟨52, 17⟩, 16⟩,
  ⟨⟨52, 16⟩, ⟨52, 16⟩, 8⟩,
  ⟨⟨52, 15⟩, ⟨53, 19⟩, 13⟩,
  ⟨⟨53, 18⟩, ⟨53, 17⟩, 14⟩,
  ⟨⟨53, 16⟩, ⟨53, 16⟩, 5⟩,
  ⟨⟨53, 15⟩, ⟨54, 18⟩, 4⟩,
  ⟨⟨54, 17⟩, ⟨54, 16⟩, 12⟩,
  ⟨⟨54, 15⟩, ⟨55, 18⟩, 2⟩,
  ⟨⟨55, 17⟩, ⟨55, 17⟩, 6⟩,
  ⟨⟨55, 16⟩, ⟨55, 16⟩, 3⟩,
  ⟨⟨55, 15⟩, ⟨55, 15⟩, 7⟩,
  ⟨⟨55, 14⟩, ⟨56, 17⟩, 3⟩,
  ⟨⟨56, 16⟩, ⟨57, 21⟩, 16⟩,
  ⟨⟨57, 20⟩, ⟨57, 20⟩, 17⟩,
  ⟨⟨57, 19⟩, ⟨57, 19⟩, 15⟩,
  ⟨⟨57, 18⟩, ⟨57, 18⟩, 1⟩
]

def symRuns70B8 : List SymRun := [
  ⟨⟨57, 17⟩, ⟨57, 17⟩, 15⟩,
  ⟨⟨57, 16⟩, ⟨58, 19⟩, 5⟩,
  ⟨⟨58, 18⟩, ⟨58, 18⟩, 18⟩,
  ⟨⟨58, 17⟩, ⟨58, 17⟩, 14⟩,
  ⟨⟨58, 16⟩, ⟨59, 19⟩, 3⟩,
  ⟨⟨59, 18⟩, ⟨59, 18⟩, 20⟩,
  ⟨⟨59, 17⟩, ⟨60, 18⟩, 2⟩,
  ⟨⟨60, 17⟩, ⟨60, 17⟩, 9⟩,
  ⟨⟨60, 16⟩, ⟨61, 22⟩, 17⟩,
  ⟨⟨61, 21⟩, ⟨61, 21⟩, 16⟩,
  ⟨⟨61, 20⟩, ⟨61, 20⟩, 1⟩,
  ⟨⟨61, 19⟩, ⟨61, 19⟩, 14⟩,
  ⟨⟨61, 18⟩, ⟨61, 18⟩, 5⟩,
  ⟨⟨61, 17⟩, ⟨62, 20⟩, 4⟩,
  ⟨⟨62, 19⟩, ⟨62, 19⟩, 19⟩,
  ⟨⟨62, 18⟩, ⟨62, 18⟩, 15⟩
]

def symRuns70B9 : List SymRun := [
  ⟨⟨62, 17⟩, ⟨63, 22⟩, 18⟩,
  ⟨⟨63, 21⟩, ⟨63, 21⟩, 19⟩,
  ⟨⟨63, 20⟩, ⟨63, 19⟩, 2⟩,
  ⟨⟨63, 18⟩, ⟨64, 21⟩, 3⟩,
  ⟨⟨64, 20⟩, ⟨64, 19⟩, 13⟩,
  ⟨⟨64, 18⟩, ⟨65, 23⟩, 16⟩,
  ⟨⟨65, 22⟩, ⟨65, 22⟩, 17⟩,
  ⟨⟨65, 21⟩, ⟨65, 21⟩, 15⟩,
  ⟨⟨65, 20⟩, ⟨65, 20⟩, 5⟩,
  ⟨⟨65, 19⟩, ⟨65, 19⟩, 0⟩,
  ⟨⟨65, 18⟩, ⟨65, 18⟩, 15⟩,
  ⟨⟨65, 17⟩, ⟨66, 20⟩, 1⟩,
  ⟨⟨66, 19⟩, ⟨66, 19⟩, 14⟩,
  ⟨⟨66, 18⟩, ⟨67, 24⟩, 19⟩,
  ⟨⟨67, 23⟩, ⟨67, 22⟩, 8⟩,
  ⟨⟨67, 21⟩, ⟨67, 21⟩, 7⟩
]

def symRuns70B10 : List SymRun := [
  ⟨⟨67, 20⟩, ⟨67, 20⟩, 3⟩,
  ⟨⟨67, 19⟩, ⟨68, 23⟩, 2⟩,
  ⟨⟨68, 22⟩, ⟨68, 21⟩, 16⟩,
  ⟨⟨68, 20⟩, ⟨68, 20⟩, 12⟩,
  ⟨⟨68, 19⟩, ⟨69, 24⟩, 9⟩,
  ⟨⟨69, 23⟩, ⟨69, 23⟩, 20⟩,
  ⟨⟨69, 22⟩, ⟨69, 22⟩, 5⟩,
  ⟨⟨69, 21⟩, ⟨69, 21⟩, 17⟩,
  ⟨⟨69, 20⟩, ⟨69, 20⟩, 1⟩,
  ⟨⟨69, 19⟩, ⟨69, 19⟩, 0⟩,
  ⟨⟨69, 18⟩, ⟨70, 25⟩, 25⟩,
  ⟨⟨70, 24⟩, ⟨70, 24⟩, 19⟩,
  ⟨⟨70, 23⟩, ⟨70, 21⟩, 18⟩,
  ⟨⟨70, 20⟩, ⟨70, 20⟩, 15⟩,
  ⟨⟨70, 19⟩, ⟨70, 1⟩, 18⟩
]

def symRuns70Blocks : List (List SymRun) := [symRuns70B0, symRuns70B1, symRuns70B2, symRuns70B3, symRuns70B4, symRuns70B5, symRuns70B6, symRuns70B7, symRuns70B8, symRuns70B9, symRuns70B10]

/-- The exact 175 symbolic runs of `G k n` on `[0, 70 * k)` for all `k ≥ 23`. -/
def symRuns70 : List SymRun := symRuns70Blocks.flatten

/-! ## Definitions: the general block-by-block symbolic-interval algorithm -/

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


/-! ## Theorem 1: Flammenkamp's twelve losing lengths for every `k ≥ 4` -/

/-- For every `k ≥ 4` and `k ≤ n ≤ 69k - 19`, `G k n = 0` iff `n` is one of the twelve lengths. -/
theorem flammenkamp_twelve_losing_lengths {k n : ℕ} (hk : 4 ≤ k)
    (hlo : k ≤ n) (hhi : n ≤ 69 * k - 19) :
    G k n = 0 ↔ n ∈ flammenkampTwelve k := by
  sorry

/-- The same statement for normal-play losing positions of a single row. -/
theorem flammenkamp_twelve_losing_positions {k n : ℕ} (hk : 4 ≤ k)
    (hlo : k ≤ n) (hhi : n ≤ 69 * k - 19) :
    IsLosing k n ↔ n ∈ flammenkampTwelve k := by
  sorry

/-- The ordered list of losing lengths in `[k, 69k - 19]` is exactly `flammenkampTwelve k`. -/
theorem flammenkamp_first_twelve_losing_list {k : ℕ} (hk : 4 ≤ k) :
    (List.range (69 * k - 18)).filter (fun n => decide (k ≤ n) && (G k n == 0)) =
      flammenkampTwelve k := by
  sorry

/-- For every `k ≥ 6`, the twelve lengths are the only losing lengths in `[k, 70k)`. -/
theorem flammenkamp_losing_below_70k_of_ge_6 {k n : ℕ} (hk : 6 ≤ k)
    (hlo : k ≤ n) (hhi : n < 70 * k) :
    G k n = 0 ↔ n ∈ flammenkampTwelve k := by
  sorry

/-- The 175-run pattern holds on `[0, 70k)` for every `k ≥ 23` and fails at `k = 22`. -/
theorem symRuns70_characterization_sharp :
    symRuns70.length = 175 ∧
    (∀ k, 23 ≤ k → ∀ n < 70 * k, ∀ u ∈ symRuns70,
      u.l.eval k ≤ n → n ≤ u.r.eval k → G k n = u.val) ∧
    (∃ u ∈ symRuns70, u.l.eval 22 ≤ 1539 ∧ 1539 ≤ u.r.eval 22 ∧ G 22 1539 ≠ u.val) := by
  sorry

/-- The twelve-length law fails for `k = 2`. -/
theorem flammenkamp_fails_k2 :
    (∀ n, 2 ≤ n → n ≤ 63 →
      (G 2 n = 0 ↔ n ∈ [5, 9, 15, 21, 25, 29, 35, 39, 43, 55, 59, 63])) ∧
    (G 2 25 = 0 ∧ IsLosing 2 25 ∧ 25 ∉ flammenkampTwelve 2) ∧
    ¬ (∀ n, 2 ≤ n → n ≤ 69 * 2 - 19 → (G 2 n = 0 ↔ n ∈ flammenkampTwelve 2)) := by
  sorry

/-- The twelve-length law fails for `k = 3`. -/
theorem flammenkamp_fails_k3 :
    (∀ n, 3 ≤ n → n ≤ 112 →
      (G 3 n = 0 ↔ n ∈ [8, 14, 24, 32, 34, 46, 56, 66, 78, 88, 100, 112])) ∧
    (G 3 32 = 0 ∧ IsLosing 3 32 ∧ 32 ∉ flammenkampTwelve 3) ∧
    ¬ (∀ n, 3 ≤ n → n ≤ 69 * 3 - 19 → (G 3 n = 0 ↔ n ∈ flammenkampTwelve 3)) := by
  sorry

/-- At `k = 4` the thirteenth losing length is `259`. -/
theorem thirteenth_losing_k4 :
    G 4 259 = 0 ∧ IsLosing 4 259 ∧ G 4 258 ≠ 0 ∧
    ∀ n, 4 ≤ n → n < 280 → (G 4 n = 0 ↔ n ∈ flammenkampTwelve 4 ++ [259]) := by
  sorry

/-- At `k = 5` the thirteenth losing length is `328`. -/
theorem thirteenth_losing_k5 :
    G 5 328 = 0 ∧ IsLosing 5 328 ∧ G 5 327 ≠ 0 ∧
    ∀ n, 5 ≤ n → n < 350 → (G 5 n = 0 ↔ n ∈ flammenkampTwelve 5 ++ [328]) := by
  sorry

/-! ## Proposition 2: the first losing length `3k - 1` -/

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

/-! ## The Sprague–Grundy theorem for `.0^(k-1)7` -/

theorem isLosingPos_iff_xorSum_eq_zero {k : ℕ} (hk : 0 < k) (P : List ℕ) :
    IsLosingPos k P ↔ xorSum k P = 0 := by
  sorry

theorem isLosing_iff_G_eq_zero {k n : ℕ} (hk : 0 < k) :
    IsLosing k n ↔ G k n = 0 := by
  sorry

/-! ## Proposition 6 (Lean part): first occurrences of the values `8` and `16` -/

theorem first_val_8_all_k_ge_3 {k : ℕ} (hk : 3 ≤ k) :
    G k (20 * k - 5) = 8 ∧ ∀ n < 20 * k - 5, G k n ≠ 8 := by
  sorry

theorem first_val_8_fails_k2 :
    G 2 (20 * 2 - 5) ≠ 8 ∧ G 2 69 = 8 ∧ ∀ n < 69, G 2 n ≠ 8 := by
  sorry

theorem first_val_16_all_k_ge_5 {k : ℕ} (hk : 5 ≤ k) :
    G k (40 * k - 10) = 16 ∧ ∀ n < 40 * k - 10, G k n ≠ 16 := by
  sorry

theorem first_val_16_fails_k2_k3_k4 :
    G 2 (40 * 2 - 10) ≠ 16 ∧ G 3 (40 * 3 - 10) ≠ 16 ∧ G 4 (40 * 4 - 10) ≠ 16 := by
  sorry

/-- Exact values `G 4 n` for `n = 0, ..., 20`. -/
theorem k4_values_0_to_20 :
    (List.range 21).map (G 4) =
      [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 0, 4] := by
  sorry


/-! ## Lemma 3: candidate parity -/

/-- Every nontrivial losing length `n ≥ k` (`k ≥ 2`) has odd `m = n - k`,
`G k ((m - 1) / 2) ≠ G k ((m + 1) / 2)`, and `n = 2 * e - 1 + k` for a run breakpoint `e ≥ 1`. -/
theorem lem_candidate_parity {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (h0 : G k n = 0) :
    (n - k) % 2 = 1 ∧
    G k ((n - k - 1) / 2) ≠ G k ((n - k + 1) / 2) ∧
    ∃ e : ℕ, 1 ≤ e ∧ n = 2 * e - 1 + k ∧ G k e ≠ G k (e - 1) := by
  sorry

/-- The same statement for normal-play losing positions `IsLosing k n`. -/
theorem lem_candidate_parity_isLosing {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (hlose : IsLosing k n) :
    (n - k) % 2 = 1 ∧
    G k ((n - k - 1) / 2) ≠ G k ((n - k + 1) / 2) ∧
    ∃ e : ℕ, 1 ≤ e ∧ n = 2 * e - 1 + k ∧ G k e ≠ G k (e - 1) := by
  sorry

/-! ## Lemma 4: soundness of the symbolic-interval algorithm -/

/-- For every horizon `M ≥ 1` and every `k > T(M)`, the breakpoints of `symRunAlgo M` run strictly
upward from `0` to `M * k`, each run agrees with `G k` on its interval, and the runs cover
`[0, M * k)`. -/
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
  sorry

/-! ## Theorem 5: breakpoint invariant and half-range threshold bound -/

/-- Every non-origin breakpoint `(a, b)` has `b ≤ 0` and `a + 2b ≥ 1`; `T(M) ≤ M / 2`; and for
`k ≥ 2` the horizon `M = 2k - 1` gives exact agreement with `G k` on `[0, (2k - 1)k) ⊇ [0, k^2)`. -/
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
  sorry

end OctalGameTwelve
