/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge

import Mathlib.Tactic

/-!
# Sanity Checks for the `OctalGameTwelve` Challenge

Literal-mode tests against `Challenge.lean`: one affirmative and one negative test per
definition, and a hypothesis-satisfiability witness for every quantified theorem.
-/

@[expose] public section

namespace OctalGameTwelve

/-! ## `mexAux`, `mex` -/

theorem sanity_mexAux_pos : mexAux [0] 0 2 = 1 := by decide
theorem sanity_mexAux_neg : mexAux [0] 0 0 ≠ 1 := by decide
theorem sanity_mex_pos : mex [0, 1, 3] = 2 := by decide
theorem sanity_mex_neg : mex [1, 2] ≠ 1 := by decide

/-! ## `G` -/

theorem sanity_G_2_1 : G 2 1 = 0 := by
  rw [G]; simp

theorem sanity_G_2_2 : G 2 2 = 1 := by
  rw [G]; simp [mex, mexAux]

theorem sanity_G_2_2_ne : G 2 2 ≠ 0 := by
  rw [sanity_G_2_2]; decide

/-! ## `Move` and the normal-play predicates -/

/-- Any move splits a row of length at least `k`. -/
theorem move_has_big_row {k : ℕ} {P Q : List ℕ} (h : Move k P Q) : ∃ n ∈ P, k ≤ n := by
  cases h with
  | split hn ha => exact ⟨_, by simp, hn⟩

theorem sanity_Move_pos : Move 2 [3] [0, 1] :=
  (Move.split (k := 2) (pre := []) (suf := []) (n := 3) (a := 0) (by decide) (by decide) :)

theorem sanity_Move_neg : ¬ Move 2 [1] [0] := by
  intro h
  obtain ⟨n, hn, h2⟩ := move_has_big_row h
  simp at hn; omega

theorem sanity_IsWinningPos_neg : ¬ IsWinningPos 2 [1] := by
  unfold IsWinningPos
  rw [IsWinningPosAux]
  simp only [show 0 < 2 from by decide, dite_true, not_exists]
  intro Q hm _
  obtain ⟨n, hn, h2⟩ := move_has_big_row hm
  simp at hn; omega

theorem sanity_IsWinningPos_pos : IsWinningPos 2 [2] := by
  unfold IsWinningPos
  rw [IsWinningPosAux]
  simp only [show 0 < 2 from by decide, dite_true]
  refine ⟨[0, 0],
    (Move.split (k := 2) (pre := []) (suf := []) (n := 2) (a := 0) le_rfl (by decide) :), ?_⟩
  rw [IsWinningPosAux]
  simp only [show 0 < 2 from by decide, dite_true, not_exists]
  intro Q hm _
  obtain ⟨n, hn, h2⟩ := move_has_big_row hm
  simp at hn; omega

theorem sanity_IsWinningPosAux_pos : IsWinningPosAux 2 [2].sum [2] rfl :=
  sanity_IsWinningPos_pos
theorem sanity_IsWinningPosAux_neg : ¬ IsWinningPosAux 2 [1].sum [1] rfl :=
  sanity_IsWinningPos_neg
theorem sanity_IsLosingPos_pos : IsLosingPos 2 [1] := sanity_IsWinningPos_neg
theorem sanity_IsLosingPos_neg : ¬ IsLosingPos 2 [2] := fun h => h sanity_IsWinningPos_pos
theorem sanity_IsLosing_pos : IsLosing 2 1 := sanity_IsLosingPos_pos
theorem sanity_IsLosing_neg : ¬ IsLosing 2 2 := sanity_IsLosingPos_neg

/-! ## `xorSum` -/

theorem sanity_xorSum_pos : xorSum 2 [2, 1] = 1 := by
  simp [xorSum, sanity_G_2_2, sanity_G_2_1]

theorem sanity_xorSum_neg : xorSum 2 [2] ≠ 0 := by
  simp [xorSum, sanity_G_2_2]

/-! ## Flammenkamp's twelve lengths -/

theorem sanity_flammenkampPairs_pos : flammenkampPairs.length = 12 := by decide
theorem sanity_flammenkampPairs_neg : flammenkampPairs.head? ≠ some (3, 3) := by decide

theorem sanity_flammenkampTwelve_pos :
    flammenkampTwelve 4 = [11, 19, 33, 47, 63, 77, 107, 121, 153, 183, 241, 257] := by decide
theorem sanity_flammenkampTwelve_neg : 259 ∉ flammenkampTwelve 4 := by decide

/-! ## Affine forms and the 175-run pattern -/

theorem sanity_Form_a_pos : (⟨3, 1⟩ : Form).a = 3 := rfl
theorem sanity_Form_a_neg : (⟨3, 1⟩ : Form).a ≠ 1 := by decide
theorem sanity_Form_c_pos : (⟨3, 1⟩ : Form).c = 1 := rfl
theorem sanity_Form_c_neg : (⟨3, 1⟩ : Form).c ≠ 3 := by decide
theorem sanity_Form_eval_pos : (⟨3, 1⟩ : Form).eval 4 = 11 := by decide
theorem sanity_Form_eval_neg : (⟨3, 1⟩ : Form).eval 4 ≠ 12 := by decide

theorem sanity_SymRun_pos :
    (⟨⟨22, 6⟩, ⟨23, 9⟩, 7⟩ : SymRun).l.a = 22 ∧ (⟨⟨22, 6⟩, ⟨23, 9⟩, 7⟩ : SymRun).r.c = 9 ∧
    (⟨⟨22, 6⟩, ⟨23, 9⟩, 7⟩ : SymRun).val = 7 := ⟨rfl, rfl, rfl⟩
theorem sanity_SymRun_l_neg : (⟨⟨22, 6⟩, ⟨23, 9⟩, 7⟩ : SymRun).l.a ≠ 23 := by decide
theorem sanity_SymRun_r_neg : (⟨⟨22, 6⟩, ⟨23, 9⟩, 7⟩ : SymRun).r.c ≠ 6 := by decide
theorem sanity_SymRun_val_neg : (⟨⟨22, 6⟩, ⟨23, 9⟩, 7⟩ : SymRun).val ≠ 0 := by decide

theorem sanity_symRuns70B0_pos :
    symRuns70B0.map (·.val) = [0, 1, 2, 0, 3, 1, 0, 4, 3, 2, 4, 0, 5, 2, 3, 5] := by decide
theorem sanity_symRuns70B0_neg : symRuns70B0.length ≠ 15 := by decide
theorem sanity_symRuns70B1_pos :
    symRuns70B1.map (·.val) = [0, 1, 3, 2, 4, 1, 0, 5, 6, 2, 3, 7, 8, 0, 1, 9] := by decide
theorem sanity_symRuns70B1_neg : symRuns70B1.length ≠ 15 := by decide
theorem sanity_symRuns70B2_pos :
    symRuns70B2.map (·.val) = [7, 2, 3, 2, 3, 9, 5, 1, 4, 8, 6, 5, 2, 3, 10, 4] := by decide
theorem sanity_symRuns70B2_neg : symRuns70B2.length ≠ 15 := by decide
theorem sanity_symRuns70B3_pos :
    symRuns70B3.map (·.val) = [0, 5, 9, 10, 9, 3, 2, 8, 5, 0, 1, 4, 12, 15, 13, 2] := by decide
theorem sanity_symRuns70B3_neg : symRuns70B3.length ≠ 15 := by decide
theorem sanity_symRuns70B4_pos :
    symRuns70B4.map (·.val) = [5, 3, 9, 4, 1, 4, 1, 5, 14, 3, 2, 8, 16, 14, 5, 1] := by decide
theorem sanity_symRuns70B4_neg : symRuns70B4.length ≠ 15 := by decide
theorem sanity_symRuns70B5_pos :
    symRuns70B5.map (·.val) = [0, 14, 9, 15, 16, 2, 3, 6, 13, 17, 15, 4, 1, 14, 2, 6] := by decide
theorem sanity_symRuns70B5_neg : symRuns70B5.length ≠ 15 := by decide
theorem sanity_symRuns70B6_pos :
    symRuns70B6.map (·.val) = [3, 7, 3, 16, 12, 16, 8, 5, 0, 5, 9, 18, 12, 7, 2, 6] := by decide
theorem sanity_symRuns70B6_neg : symRuns70B6.length ≠ 15 := by decide
theorem sanity_symRuns70B7_pos :
    symRuns70B7.map (·.val) = [16, 8, 13, 14, 5, 4, 12, 2, 6, 3, 7, 3, 16, 17, 15, 1] := by decide
theorem sanity_symRuns70B7_neg : symRuns70B7.length ≠ 15 := by decide
theorem sanity_symRuns70B8_pos :
    symRuns70B8.map (·.val) = [15, 5, 18, 14, 3, 20, 2, 9, 17, 16, 1, 14, 5, 4, 19, 15] := by decide
theorem sanity_symRuns70B8_neg : symRuns70B8.length ≠ 15 := by decide
theorem sanity_symRuns70B9_pos :
    symRuns70B9.map (·.val) = [18, 19, 2, 3, 13, 16, 17, 15, 5, 0, 15, 1, 14, 19, 8, 7] := by decide
theorem sanity_symRuns70B9_neg : symRuns70B9.length ≠ 15 := by decide
theorem sanity_symRuns70B10_pos :
    symRuns70B10.map (·.val) = [3, 2, 16, 12, 9, 20, 5, 17, 1, 0, 25, 19, 18, 15, 18] := by decide
theorem sanity_symRuns70B10_neg : symRuns70B10.length ≠ 16 := by decide

theorem sanity_symRuns70Blocks_pos : symRuns70Blocks.length = 11 := by decide
theorem sanity_symRuns70Blocks_neg : symRuns70Blocks.length ≠ 10 := by decide
theorem sanity_symRuns70_pos : symRuns70.length = 175 := by rfl
theorem sanity_symRuns70_neg : symRuns70.length ≠ 174 := by
  rw [sanity_symRuns70_pos]; decide

/-! ## Affine forms `AffForm` and their order thresholds -/

theorem sanity_AffForm_a_pos : (⟨3, -1⟩ : AffForm).a = 3 := rfl
theorem sanity_AffForm_a_neg : (⟨3, -1⟩ : AffForm).a ≠ -1 := by decide
theorem sanity_AffForm_b_pos : (⟨3, -1⟩ : AffForm).b = -1 := rfl
theorem sanity_AffForm_b_neg : (⟨3, -1⟩ : AffForm).b ≠ 3 := by decide
theorem sanity_AffForm_pos : (⟨1, 0⟩ : AffForm) = ⟨1, 0⟩ := by decide
theorem sanity_AffForm_neg : (⟨1, 0⟩ : AffForm) ≠ ⟨0, 1⟩ := by decide
theorem sanity_AffForm_decEq_pos :
    (instDecidableEqAffForm.decEq (⟨1, 0⟩ : AffForm) ⟨1, 0⟩).decide = true := by decide
theorem sanity_AffForm_decEq_neg :
    (instDecidableEqAffForm.decEq (⟨1, 0⟩ : AffForm) ⟨0, 1⟩).decide ≠ true := by decide
theorem sanity_AffForm_eval_pos : (⟨3, -1⟩ : AffForm).eval 4 = 11 := by decide
theorem sanity_AffForm_eval_neg : (⟨3, -1⟩ : AffForm).eval 4 ≠ 12 := by decide
theorem sanity_AffForm_add_pos : (⟨1, 2⟩ : AffForm).add ⟨3, -5⟩ = ⟨4, -3⟩ := by decide
theorem sanity_AffForm_add_neg : (⟨1, 2⟩ : AffForm).add ⟨3, -5⟩ ≠ ⟨4, -2⟩ := by decide
theorem sanity_AffForm_subOne_pos : (⟨2, 0⟩ : AffForm).subOne = ⟨2, -1⟩ := by decide
theorem sanity_AffForm_subOne_neg : (⟨2, 0⟩ : AffForm).subOne ≠ ⟨2, 0⟩ := by decide
theorem sanity_AffForm_shift_pos : (⟨2, -1⟩ : AffForm).shift = ⟨3, -1⟩ := by decide
theorem sanity_AffForm_shift_neg : (⟨2, -1⟩ : AffForm).shift ≠ ⟨2, -1⟩ := by decide
theorem sanity_AffForm_phi_pos : (⟨3, -1⟩ : AffForm).phi = 1 := by decide
theorem sanity_AffForm_phi_neg : (⟨3, -1⟩ : AffForm).phi ≠ 0 := by decide
theorem sanity_AffForm_lt_pos : (⟨0, 5⟩ : AffForm).lt ⟨1, 0⟩ := by decide
theorem sanity_AffForm_lt_neg : ¬ (⟨1, 0⟩ : AffForm).lt ⟨1, 0⟩ := by decide
theorem sanity_AffForm_le_pos : (⟨1, 0⟩ : AffForm).le ⟨1, 0⟩ := by decide
theorem sanity_AffForm_le_neg : ¬ (⟨1, 1⟩ : AffForm).le ⟨1, 0⟩ := by decide
theorem sanity_orderThresh_pos : orderThresh ⟨0, 5⟩ ⟨1, 0⟩ = 5 := by decide
theorem sanity_orderThresh_neg : orderThresh ⟨0, 0⟩ ⟨1, 0⟩ ≠ 1 := by decide
theorem sanity_cmpThresh_pos : cmpThresh ⟨1, 0⟩ ⟨0, 5⟩ = 5 := by decide
theorem sanity_cmpThresh_neg : cmpThresh ⟨1, 0⟩ ⟨1, 0⟩ ≠ 1 := by decide

/-! ## Runs, segments and the symbolic-interval algorithm -/

theorem sanity_AlgRun_lo_pos : (⟨⟨0, 0⟩, ⟨1, 0⟩, 3⟩ : AlgRun).lo = ⟨0, 0⟩ := rfl
theorem sanity_AlgRun_lo_neg : (⟨⟨0, 0⟩, ⟨1, 0⟩, 3⟩ : AlgRun).lo ≠ ⟨1, 0⟩ := by decide
theorem sanity_AlgRun_hi_pos : (⟨⟨0, 0⟩, ⟨1, 0⟩, 3⟩ : AlgRun).hi = ⟨1, 0⟩ := rfl
theorem sanity_AlgRun_hi_neg : (⟨⟨0, 0⟩, ⟨1, 0⟩, 3⟩ : AlgRun).hi ≠ ⟨0, 0⟩ := by decide
theorem sanity_AlgRun_val_pos : (⟨⟨0, 0⟩, ⟨1, 0⟩, 3⟩ : AlgRun).val = 3 := rfl
theorem sanity_AlgRun_val_neg : (⟨⟨0, 0⟩, ⟨1, 0⟩, 3⟩ : AlgRun).val ≠ 2 := by decide
theorem sanity_AlgRun_neg : (⟨⟨0, 0⟩, ⟨1, 0⟩, 3⟩ : AlgRun) ≠ ⟨⟨0, 0⟩, ⟨1, 0⟩, 2⟩ := by decide
theorem sanity_SymSeg_s_pos : (⟨⟨1, 0⟩, ⟨2, -1⟩, 4⟩ : SymSeg).s = ⟨1, 0⟩ := rfl
theorem sanity_SymSeg_s_neg : (⟨⟨1, 0⟩, ⟨2, -1⟩, 4⟩ : SymSeg).s ≠ ⟨2, -1⟩ := by decide
theorem sanity_SymSeg_t_pos : (⟨⟨1, 0⟩, ⟨2, -1⟩, 4⟩ : SymSeg).t = ⟨2, -1⟩ := rfl
theorem sanity_SymSeg_t_neg : (⟨⟨1, 0⟩, ⟨2, -1⟩, 4⟩ : SymSeg).t ≠ ⟨1, 0⟩ := by decide
theorem sanity_SymSeg_val_pos : (⟨⟨1, 0⟩, ⟨2, -1⟩, 4⟩ : SymSeg).val = 4 := rfl
theorem sanity_SymSeg_val_neg : (⟨⟨1, 0⟩, ⟨2, -1⟩, 4⟩ : SymSeg).val ≠ 0 := by decide
theorem sanity_SymSeg_neg : (⟨⟨1, 0⟩, ⟨2, -1⟩, 4⟩ : SymSeg) ≠ ⟨⟨1, 0⟩, ⟨2, 0⟩, 4⟩ := by decide

theorem sanity_runPairs_pos :
    (runPairs [⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩, ⟨⟨1, 0⟩, ⟨2, 0⟩, 1⟩]).length = 3 := by decide
theorem sanity_runPairs_neg :
    (runPairs [⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩, ⟨⟨1, 0⟩, ⟨2, 0⟩, 1⟩]).length ≠ 4 := by decide
theorem sanity_clipPair_pos :
    clipPair ⟨1, 0⟩ ⟨2, 0⟩ ⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩ ⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩ =
      (some ⟨⟨1, 0⟩, ⟨2, -1⟩, 0⟩, 1) := by decide
theorem sanity_clipPair_neg :
    (clipPair ⟨1, 0⟩ ⟨2, 0⟩ ⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩ ⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩).1 ≠ none := by decide
theorem sanity_clipPairs_pos :
    (clipPairs ⟨1, 0⟩ ⟨2, 0⟩ [(⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩, ⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩)]).2 = 1 := by decide
theorem sanity_clipPairs_neg :
    (clipPairs ⟨1, 0⟩ ⟨2, 0⟩ [(⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩, ⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩)]).1 ≠ [] := by decide
theorem sanity_insertAff_pos : insertAff ⟨0, 0⟩ [⟨1, 0⟩] = [⟨0, 0⟩, ⟨1, 0⟩] := by decide
theorem sanity_insertAff_neg : insertAff ⟨1, 0⟩ [⟨1, 0⟩] ≠ [⟨1, 0⟩, ⟨1, 0⟩] := by decide
theorem sanity_sortDedupAff_pos :
    sortDedupAff [⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩] = [⟨0, 0⟩, ⟨1, 0⟩] := by decide
theorem sanity_sortDedupAff_neg :
    sortDedupAff [⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩] ≠ [⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩] := by decide
theorem sanity_chainThresh_pos : chainThresh [⟨0, 3⟩, ⟨1, 0⟩] = 3 := by decide
theorem sanity_chainThresh_neg : chainThresh [⟨0, 3⟩, ⟨1, 0⟩] ≠ 0 := by decide
theorem sanity_boundaryEventThresh_pos : boundaryEventThresh ⟨0, 0⟩ ⟨1, 0⟩ [⟨0, 3⟩] = 3 := by
  decide
theorem sanity_boundaryEventThresh_neg : boundaryEventThresh ⟨0, 0⟩ ⟨1, 0⟩ [⟨0, 3⟩] ≠ 0 := by
  decide
theorem sanity_activeVals_pos : activeVals [⟨⟨0, 0⟩, ⟨1, 0⟩, 3⟩] ⟨0, 0⟩ = [3] := by decide
theorem sanity_activeVals_neg : activeVals [⟨⟨0, 0⟩, ⟨1, 0⟩, 3⟩] ⟨1, 0⟩ ≠ [3] := by decide
theorem sanity_buildPieces_pos :
    buildPieces [⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩] [⟨0, 0⟩, ⟨1, 0⟩] = [⟨⟨1, 0⟩, ⟨2, 0⟩, 1⟩] := by decide
theorem sanity_buildPieces_neg : buildPieces [⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩] [⟨0, 0⟩, ⟨1, 0⟩] ≠ [] := by
  decide
theorem sanity_pushMerge_pos :
    pushMerge ⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩ [⟨⟨1, 0⟩, ⟨2, 0⟩, 0⟩] = [⟨⟨0, 0⟩, ⟨2, 0⟩, 0⟩] := by decide
theorem sanity_pushMerge_neg :
    (pushMerge ⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩ [⟨⟨1, 0⟩, ⟨2, 0⟩, 1⟩]).length ≠ 1 := by decide
theorem sanity_mergeRuns_pos :
    mergeRuns [⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩, ⟨⟨1, 0⟩, ⟨2, 0⟩, 0⟩] = [⟨⟨0, 0⟩, ⟨2, 0⟩, 0⟩] := by decide
theorem sanity_mergeRuns_neg :
    mergeRuns [⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩, ⟨⟨1, 0⟩, ⟨2, 0⟩, 1⟩] ≠ [⟨⟨0, 0⟩, ⟨2, 0⟩, 0⟩] := by decide
theorem sanity_runsThresh_pos : runsThresh [⟨⟨0, 3⟩, ⟨1, 0⟩, 0⟩] = 3 := by decide
theorem sanity_runsThresh_neg : runsThresh [⟨⟨0, 3⟩, ⟨1, 0⟩, 0⟩] ≠ 0 := by decide
theorem sanity_symBlockStep_pos :
    symBlockStep 1 [⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩] 0 =
      ([⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩, ⟨⟨1, 0⟩, ⟨2, 0⟩, 1⟩], 1) := by decide
theorem sanity_symBlockStep_neg : (symBlockStep 1 [⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩] 0).2 ≠ 0 := by decide
theorem sanity_symRunAlgo_pos :
    symRunAlgo 2 = ([⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩, ⟨⟨1, 0⟩, ⟨2, 0⟩, 1⟩], 1) := by decide
theorem sanity_symRunAlgo_neg : (symRunAlgo 3).2 ≠ 0 := by decide
theorem sanity_runBreakpoints_pos :
    runBreakpoints [⟨⟨0, 0⟩, ⟨1, 0⟩, 0⟩, ⟨⟨1, 0⟩, ⟨2, 0⟩, 1⟩] = [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩] := by
  decide
theorem sanity_runBreakpoints_neg : runBreakpoints [] ≠ [⟨0, 0⟩] := by decide

/-! ## A nontrivial losing length: `5 = 3 * 2 - 1` at `k = 2` -/

theorem sanity_G_2_0 : G 2 0 = 0 := by rw [G]; simp
theorem sanity_G_2_3 : G 2 3 = 1 := by
  rw [G]; simp [List.range_succ, sanity_G_2_0, sanity_G_2_1, mex, mexAux]
theorem sanity_G_2_5 : G 2 5 = 0 := by
  rw [G]
  simp [List.range_succ, sanity_G_2_0, sanity_G_2_1, sanity_G_2_2, sanity_G_2_3, mex, mexAux]

/-- A position with every row shorter than `k` is not winning. -/
theorem not_winning_of_small_rows {k : ℕ} {P : List ℕ} (h : ∀ n ∈ P, n < k) :
    ¬ IsWinningPos k P := by
  unfold IsWinningPos
  rw [IsWinningPosAux]
  split_ifs with hk
  · rintro ⟨Q, hm, -⟩
    obtain ⟨n, hn, h2⟩ := move_has_big_row hm
    exact absurd (h n hn) (by omega)
  · simp

/-- A position with a move to a position whose rows are all shorter than `k` is winning. -/
theorem winning_of_move_small {k : ℕ} {P Q : List ℕ} (hk : 0 < k) (hm : Move k P Q)
    (hQ : ∀ n ∈ Q, n < k) : IsWinningPos k P := by
  unfold IsWinningPos
  rw [IsWinningPosAux]
  simp only [hk, dite_true]
  exact ⟨Q, hm, not_winning_of_small_rows hQ⟩

/-- Every move from a single row `[m]` leaves two rows `[a, m - k - a]`. -/
theorem move_singleton {k m : ℕ} {Q : List ℕ} (h : Move k [m] Q) :
    ∃ a, a ≤ m - k ∧ Q = [a, m - k - a] := by
  generalize hP : [m] = P at h
  cases h with
  | split hn ha =>
    rename_i pre suf n a
    rcases pre with _ | ⟨x, pre⟩
    · simp only [List.nil_append, List.cons.injEq] at hP
      obtain ⟨rfl, rfl⟩ := hP
      exact ⟨a, ha, rfl⟩
    · simp at hP

theorem sanity_IsLosing_2_5 : IsLosing 2 5 := by
  unfold IsLosing IsLosingPos IsWinningPos
  rw [IsWinningPosAux]
  simp only [show 0 < 2 from by decide, dite_true, not_exists, not_not]
  intro Q hm
  obtain ⟨a, ha, rfl⟩ := move_singleton hm
  have ha3 : a ≤ 3 := by omega
  interval_cases a
  · exact winning_of_move_small (by decide)
      (Move.split (k := 2) (pre := [0]) (suf := []) (n := 3) (a := 0) (by decide) (by decide))
      (by decide)
  · exact winning_of_move_small (by decide)
      (Move.split (k := 2) (pre := [1]) (suf := []) (n := 2) (a := 0) (by decide) (by decide))
      (by decide)
  · exact winning_of_move_small (by decide)
      (Move.split (k := 2) (pre := []) (suf := [1]) (n := 2) (a := 0) (by decide) (by decide))
      (by decide)
  · exact winning_of_move_small (by decide)
      (Move.split (k := 2) (pre := []) (suf := [0]) (n := 3) (a := 0) (by decide) (by decide))
      (by decide)

/-! ## Hypothesis-satisfiability witnesses: the hypotheses of every quantified theorem are
satisfiable -/

theorem Move.sum_lt_nonvacuous :
    ∃ (k : ℕ) (P Q : List ℕ) (_ : 0 < k) (_ : Move k P Q), True :=
  ⟨2, [3], [0, 1], by decide, sanity_Move_pos, trivial⟩

theorem flammenkamp_twelve_losing_lengths_nonvacuous :
    ∃ (k n : ℕ) (_ : 4 ≤ k) (_ : k ≤ n) (_ : n ≤ 69 * k - 19), True :=
  ⟨4, 4, le_rfl, le_rfl, by decide, trivial⟩

theorem flammenkamp_twelve_losing_positions_nonvacuous :
    ∃ (k n : ℕ) (_ : 4 ≤ k) (_ : k ≤ n) (_ : n ≤ 69 * k - 19), True :=
  ⟨4, 4, le_rfl, le_rfl, by decide, trivial⟩

theorem flammenkamp_first_twelve_losing_list_nonvacuous : ∃ (k : ℕ) (_ : 4 ≤ k), True :=
  ⟨4, le_rfl, trivial⟩

theorem flammenkamp_losing_below_70k_of_ge_6_nonvacuous :
    ∃ (k n : ℕ) (_ : 6 ≤ k) (_ : k ≤ n) (_ : n < 70 * k), True :=
  ⟨6, 6, le_rfl, le_rfl, by decide, trivial⟩

theorem G_of_lt_nonvacuous : ∃ (k n : ℕ) (_ : n < k), True :=
  ⟨1, 0, by decide, trivial⟩

theorem G_eq_one_of_mem_Ico_nonvacuous :
    ∃ (k n : ℕ) (_ : 1 ≤ k) (_ : k ≤ n) (_ : n < 2 * k), True :=
  ⟨1, 1, le_rfl, le_rfl, by decide, trivial⟩

theorem G_eq_two_of_mem_Ico_nonvacuous :
    ∃ (k n : ℕ) (_ : 2 ≤ k) (_ : 2 * k ≤ n) (_ : n < 3 * k - 1), True :=
  ⟨2, 4, le_rfl, le_rfl, by decide, trivial⟩

theorem G_three_mul_sub_one_nonvacuous : ∃ (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨1, le_rfl, trivial⟩

theorem first_losing_length_eq_three_mul_sub_one_nonvacuous : ∃ (k : ℕ) (_ : 2 ≤ k), True :=
  ⟨2, le_rfl, trivial⟩

theorem isLosingPos_iff_xorSum_eq_zero_nonvacuous :
    ∃ (k : ℕ) (_ : 0 < k) (_ : List ℕ), True :=
  ⟨1, by decide, [], trivial⟩

theorem isLosing_iff_G_eq_zero_nonvacuous : ∃ (k _n : ℕ) (_ : 0 < k), True :=
  ⟨1, 0, by decide, trivial⟩

theorem first_val_8_all_k_ge_3_nonvacuous : ∃ (k : ℕ) (_ : 3 ≤ k), True :=
  ⟨3, le_rfl, trivial⟩

theorem first_val_16_all_k_ge_5_nonvacuous : ∃ (k : ℕ) (_ : 5 ≤ k), True :=
  ⟨5, le_rfl, trivial⟩

theorem lem_candidate_parity_nonvacuous :
    ∃ (k n : ℕ) (_ : 2 ≤ k) (_ : k ≤ n) (_ : G k n = 0), True :=
  ⟨2, 5, le_rfl, by decide, sanity_G_2_5, trivial⟩

theorem lem_candidate_parity_isLosing_nonvacuous :
    ∃ (k n : ℕ) (_ : 2 ≤ k) (_ : k ≤ n) (_ : IsLosing k n), True :=
  ⟨2, 5, le_rfl, by decide, sanity_IsLosing_2_5, trivial⟩

theorem lem_symbolic_soundness_nonvacuous :
    ∃ (M : ℕ) (_ : 1 ≤ M) (k : ℕ) (_ : (symRunAlgo M).2 < k), True :=
  ⟨1, le_rfl, 1, by decide, trivial⟩

end OctalGameTwelve
