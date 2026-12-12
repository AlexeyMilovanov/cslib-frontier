/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.TimeSpace
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.SemanticReadK
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.PermMatrixUpper
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.MatchingIPGraph
import Mathlib.Tactic.Ring

/-!
# Linear-Size Semantic Read-`2` Deterministic Upper Bound for `matchingIP`

Proves `exists_semanticReadTwo_bp_matchingIP`: for every `m : ℕ`, the perfect-matching inner
product `matchingIP m` is computed by a deterministic branching program of size
`≤ 12 * m * (2 * m - 1) + 2` and time `≤ 4 * m ^ 2` that is all-input semantically read-`2`
(`Q.IsSemanticReadK 2`) and reads every vertex payload bit `Sum.inr i` at most once on every input.

## Main results

* `Cslib.BranchingPrograms.exists_semanticReadTwo_bp_matchingIP`: compiles `matchingGraph` and
  combines its edge-query budget (`≤ 2`), payload-query budget (`≤ 1`), and evaluation invariant.

## Implementation notes

* The payload-query budget (`matchingYBudget`) tracks whether vertex `x` can still be queried
  either as `p.val.fst` (during its own scan row `u = x`) or as `p.val.snd` (on a later back-edge
  `u' > x` when `x` has degree `1` in all preceding rows). The invariant `matchingInv` ensures
  at most one such back-edge exists whenever `x < u`, bounding every payload query count by `1`.
* Evaluation correctness (`matchingGraph_eval`) matches `matchingEvalSpec` by strong induction on
  `matchingRank`, decomposing the double fold in `matchingIP` into row parities
  (`matchingRowParity`) and tail parities (`matchingTailParity`).
-/

public section

namespace Cslib.BranchingPrograms

open Finset

/-! ### Payload-query invariant and budget for `matchingGraph` -/

section MatchingYBudget

variable {m : ℕ} (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool)

private def matchingInv : MatchingNode m → Prop
  | .sink _ => True
  | .edgeStep u j _ seen =>
    (∀ a : Fin (2 * m), a < u → matchingDegAll w a = 1) ∧
    (if seen then
      ((List.finRange (2 * m - 1)).take j.val).countP
        (fun j' => matchingHasEdge w u (matchingOther u j')) = 1
     else
      ((List.finRange (2 * m - 1)).take j.val).countP
        (fun j' => matchingHasEdge w u (matchingOther u j')) = 0)
  | .yFirst p _ =>
    (∀ a : Fin (2 * m), a < p.val.fst → matchingDegAll w a = 1) ∧
    matchingHasEdge w p.val.fst p.val.snd = true ∧
    ((List.finRange (2 * m - 1)).take p.val.snd.val).countP
      (fun j' => matchingHasEdge w p.val.fst (matchingOther p.val.fst j')) = 0
  | .ySecond p _ =>
    (∀ a : Fin (2 * m), a < p.val.fst → matchingDegAll w a = 1) ∧
    matchingHasEdge w p.val.fst p.val.snd = true ∧
    ((List.finRange (2 * m - 1)).take p.val.snd.val).countP
      (fun j' => matchingHasEdge w p.val.fst (matchingOther p.val.fst j')) = 0

private def matchingYBudget (x : Fin (2 * m)) : MatchingNode m → ℕ
  | .sink _ => 0
  | .edgeStep u j _ seen =>
    if x < u then
      if ∃ (u' : Fin (2 * m)) (hxu' : x < u'), matchingHasEdge w x u' = true ∧
          matchingStepPos u j ≤
            matchingStepPos u' ⟨x.val, lt_of_lt_of_le hxu' (Nat.le_sub_one_of_lt u'.isLt)⟩
        then 1 else 0
    else if x = u then
      if (!seen ∧ ∃ v : Fin (2 * m), v < x ∧ j.val ≤ v.val ∧ matchingHasEdge w x v = true) ∨
          (∀ v : Fin (2 * m), v < x → matchingHasEdge w x v = false) then 1 else 0
    else 1
  | .yFirst p _ =>
    if x = p.val.fst then 1
    else if x = p.val.snd then 1
    else if p.val.fst < x then 1
    else if ∃ (u' : Fin (2 * m)) (hxu' : x < u'), matchingHasEdge w x u' = true ∧
        matchingStepPos p.val.fst (matchingPairIdx p) <
          matchingStepPos u' ⟨x.val, lt_of_lt_of_le hxu' (Nat.le_sub_one_of_lt u'.isLt)⟩
      then 1
    else 0
  | .ySecond p _ =>
    if x = p.val.fst then 0
    else if x = p.val.snd then 1
    else if p.val.fst < x then 1
    else if ∃ (u' : Fin (2 * m)) (hxu' : x < u'), matchingHasEdge w x u' = true ∧
        matchingStepPos p.val.fst (matchingPairIdx p) <
          matchingStepPos u' ⟨x.val, lt_of_lt_of_le hxu' (Nat.le_sub_one_of_lt u'.isLt)⟩
      then 1
    else 0

private theorem countP_take_succ_finRange (n : ℕ) (f : Fin n → Bool) (k : ℕ) (hk : k < n) :
    ((List.finRange n).take (k + 1)).countP f =
      ((List.finRange n).take k).countP f + if f ⟨k, hk⟩ then 1 else 0 := by
  have htake : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk⟩] := by
    rw [List.take_succ_eq_append_getElem (by simp [hk])]
    simp
  rw [htake, List.countP_append, List.countP_cons, List.countP_nil]
  cases f ⟨k, hk⟩ <;> simp

private theorem matchingHasEdge_unique_of_degAll {a b₁ b₂ : Fin (2 * m)}
    (hdeg : matchingDegAll w a = 1) (h1 : matchingHasEdge w a b₁ = true)
    (h2 : matchingHasEdge w a b₂ = true) : b₁ = b₂ := by
  by_contra hne
  have hnd : ((List.finRange (2 * m)).filter fun v => matchingHasEdge w a v).Nodup :=
    (List.nodup_finRange _).filter _
  have hcard : #(((List.finRange (2 * m)).filter fun v => matchingHasEdge w a v).toFinset) = 1 := by
    rw [List.toFinset_card_of_nodup hnd]
    exact hdeg
  have hsub : ({b₁, b₂} : Finset (Fin (2 * m))) ⊆
      ((List.finRange (2 * m)).filter fun v => matchingHasEdge w a v).toFinset := by
    intro v hv
    rw [List.mem_toFinset, List.mem_filter]
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact ⟨List.mem_finRange _, h1⟩
    · rw [Finset.mem_singleton.mp hv']
      exact ⟨List.mem_finRange _, h2⟩
  have h2le := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at h2le
  omega

private theorem matchingAfterEdge_inv_budget
    (x u : Fin (2 * m)) (j : Fin (2 * m - 1)) (acc seen' : Bool)
    (hprev : ∀ a : Fin (2 * m), a < u → matchingDegAll w a = 1)
    (htake : if seen' then
        ((List.finRange (2 * m - 1)).take (j.val + 1)).countP
          (fun j' => matchingHasEdge w u (matchingOther u j')) = 1
      else
        ((List.finRange (2 * m - 1)).take (j.val + 1)).countP
          (fun j' => matchingHasEdge w u (matchingOther u j')) = 0) :
    matchingInv w (matchingAfterEdge u j acc seen') ∧
    matchingYBudget w x (matchingAfterEdge u j acc seen') ≤
      (if x < u then
        if ∃ (u' : Fin (2 * m)) (hxu' : x < u'), matchingHasEdge w x u' = true ∧
            matchingStepPos u j <
              matchingStepPos u' ⟨x.val, lt_of_lt_of_le hxu' (Nat.le_sub_one_of_lt u'.isLt)⟩
          then 1 else 0
       else if x = u then
        if (!seen' ∧ ∃ v : Fin (2 * m), v < x ∧ j.val + 1 ≤ v.val ∧
              matchingHasEdge w x v = true) ∨
            (∀ v : Fin (2 * m), v < x → matchingHasEdge w x v = false) then 1 else 0
       else 1) := by
  dsimp only [matchingAfterEdge]
  by_cases hj : j.val + 1 < 2 * m - 1
  · -- Remaining neighbors in the same vertex row `u`.
    rw [dite_eq_left hj]
    refine ⟨⟨hprev, htake⟩, ?_⟩
    dsimp only [matchingYBudget]
    by_cases hxu : x < u
    · simp only [hxu, ↓reduceIte]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        apply h2
        rcases h1 with ⟨u', hu', he, hsp⟩
        refine ⟨u', hu', he, ?_⟩
        dsimp only [matchingStepPos] at hsp ⊢
        omega
      · omega
      · exact le_rfl
    · by_cases hxe : x = u
      · simp only [hxe, ↓reduceIte]
        exact le_rfl
      · simp only [hxu, hxe, ↓reduceIte]
        exact le_rfl
  · rw [dite_eq_right hj]
    by_cases hs : (!seen') = true
    · rw [ite_eq_left hs]
      exact ⟨trivial, Nat.zero_le _⟩
    · rw [ite_eq_right hs]
      by_cases hu : u.val + 1 < 2 * m
      · -- End of row `u` with degree `1`: advance to row `u + 1`.
        rw [dite_eq_left hu]
        have hj_eq : j.val + 1 = 2 * m - 1 := by
          have := j.isLt
          omega
        have hst : seen' = true := by
          cases h' : seen'
          · rw [h'] at hs
            simp at hs
          · rfl
        have hdeg_u : matchingDegAll w u = 1 := by
          rw [matchingDegAll_eq_degFrom]
          dsimp only [matchingDegFrom]
          rw [List.drop_zero]
          rw [hst, hj_eq] at htake
          simp only [↓reduceIte] at htake
          rwa [List.take_of_length_le (by simp)] at htake
        have hprev' : ∀ a : Fin (2 * m), a < ⟨u.val + 1, hu⟩ → matchingDegAll w a = 1 := by
          intro a ha
          by_cases hau : a < u
          · exact hprev a hau
          · have ha_eq : a = u := by
              apply Fin.ext
              simp only [Fin.lt_def] at ha hau
              omega
            subst ha_eq
            exact hdeg_u
        refine ⟨⟨hprev', by simp⟩, ?_⟩
        dsimp only [matchingYBudget]
        have hstep_next : ∀ (u' : Fin (2 * m)) (j' : Fin (2 * m - 1)),
            matchingStepPos ⟨u.val + 1, hu⟩ ⟨0, by omega⟩ ≤ matchingStepPos u' j' ↔
              matchingStepPos u j < matchingStepPos u' j' := fun u' j' => by
          dsimp only [matchingStepPos]
          have hmul : (u.val + 1) * (2 * m - 1) = u.val * (2 * m - 1) + (2 * m - 1) :=
            Nat.succ_mul u.val (2 * m - 1)
          omega
        by_cases hxu : x < u
        · have hxu' : x < ⟨u.val + 1, hu⟩ := lt_trans hxu (by simp [Fin.lt_def])
          simp only [hxu, hxu', ↓reduceIte]
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso
            apply h2
            rcases h1 with ⟨u', hu', he, hsp⟩
            exact ⟨u', hu', he, (hstep_next u' _).mp hsp⟩
          · omega
          · exact le_rfl
        · by_cases hxe : x = u
          · subst hxe
            have hxu' : x < ⟨x.val + 1, hu⟩ := by simp [Fin.lt_def]
            simp only [lt_irrefl, hxu', ↓reduceIte]
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso
              apply h2
              right
              rcases h1 with ⟨u', hu', he, _⟩
              intro v hv
              by_contra hve
              have hve' : matchingHasEdge w x v = true := Bool.eq_true_of_not_eq_false hve
              have heq := matchingHasEdge_unique_of_degAll w hdeg_u he hve'
              exact lt_asymm hu' (heq ▸ hv)
            · omega
            · exact le_rfl
          · simp only [hxu, hxe, ↓reduceIte]
            split_ifs <;> omega
      · rw [dite_eq_right hu]
        exact ⟨trivial, Nat.zero_le _⟩

private theorem matchingYBudget_afterEdge_le
    (x u : Fin (2 * m)) (j : Fin (2 * m - 1)) (acc seen seen' : Bool)
    (hseen : seen = true → seen' = true) :
    (if x < u then
      if ∃ (u' : Fin (2 * m)) (hxu' : x < u'), matchingHasEdge w x u' = true ∧
          matchingStepPos u j <
            matchingStepPos u' ⟨x.val, lt_of_lt_of_le hxu' (Nat.le_sub_one_of_lt u'.isLt)⟩
        then 1 else 0
     else if x = u then
      if (!seen' ∧ ∃ v : Fin (2 * m), v < x ∧ j.val + 1 ≤ v.val ∧
            matchingHasEdge w x v = true) ∨
          (∀ v : Fin (2 * m), v < x → matchingHasEdge w x v = false) then 1 else 0
     else 1) ≤ matchingYBudget w x (.edgeStep u j acc seen) := by
  dsimp only [matchingYBudget]
  by_cases hxu : x < u
  · simp only [hxu, ↓reduceIte]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      rcases h1 with ⟨u', hu', he, hsp⟩
      exact ⟨u', hu', he, hsp.le⟩
    · omega
    · exact le_rfl
  · by_cases hxe : x = u
    · subst hxe
      simp only [lt_irrefl, ↓reduceIte]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        apply h2
        rcases h1 with ⟨hs', v, hv, hjv, hve⟩ | hall
        · refine Or.inl ⟨?_, v, hv, by omega, hve⟩
          cases hs : seen
          · rfl
          · rw [hseen hs] at hs'
            cases hs'
        · exact Or.inr hall
      · omega
      · exact le_rfl
    · simp only [hxu, hxe, ↓reduceIte]
      exact le_rfl

private theorem matchingY_take_after
    (p : {p : Fin (2 * m) × Fin (2 * m) // p.snd < p.fst})
    (he : matchingHasEdge w p.val.fst p.val.snd = true)
    (hcnt : ((List.finRange (2 * m - 1)).take p.val.snd.val).countP
      (fun j' => matchingHasEdge w p.val.fst (matchingOther p.val.fst j')) = 0) :
    ((List.finRange (2 * m - 1)).take (p.val.snd.val + 1)).countP
      (fun j' => matchingHasEdge w p.val.fst (matchingOther p.val.fst j')) = 1 := by
  let j : Fin (2 * m - 1) :=
    ⟨p.val.snd.val, lt_of_lt_of_le p.property (Nat.le_sub_one_of_lt p.val.fst.isLt)⟩
  have hlt : j.val < p.val.fst.val := p.property
  have hoth_j : matchingOther p.val.fst j = p.val.snd := by
    simp [matchingOther, j, hlt]
  rw [countP_take_succ_finRange (2 * m - 1) _ j.val j.isLt, hoth_j, he]
  simpa [j] using hcnt

/-- Budget comparison when transitioning from `edgeStep u j acc false` to `yFirst (u, v) acc`
on a newly discovered true back-edge `v = matchingOther u j < u`. -/
private theorem matchingYBudget_yFirst_le_edgeStep (x u : Fin (2 * m)) (j : Fin (2 * m - 1))
    (acc : Bool) (hlt : matchingOther u j < u)
    (he : matchingHasEdge w u (matchingOther u j) = true) :
    matchingYBudget w x (.yFirst ⟨(u, matchingOther u j), hlt⟩ acc) ≤
      matchingYBudget w x (.edgeStep u j acc false) := by
  have hjeq : (matchingOther u j).val = j.val := by
    simp [matchingOther, (matchingOther_lt_iff u j).mp hlt]
  dsimp only [matchingYBudget]
  by_cases hxu : x < u
  · have hne1 : x ≠ u := ne_of_lt hxu
    have hnotgt : ¬ u < x := not_lt.mpr hxu.le
    simp only [hxu, hne1, hnotgt, ↓reduceIte]
    by_cases hxv : x = matchingOther u j
    · subst hxv
      simp only [↓reduceIte]
      have hex : ∃ (u' : Fin (2 * m)) (hxu' : matchingOther u j < u'),
          matchingHasEdge w (matchingOther u j) u' = true ∧
          matchingStepPos u j ≤ matchingStepPos u'
            ⟨(matchingOther u j).val, lt_of_lt_of_le hxu' (Nat.le_sub_one_of_lt u'.isLt)⟩ :=
        ⟨u, hlt, (matchingHasEdge_symm w _ _).trans he, by
          dsimp only [matchingStepPos]
          omega⟩
      rw [ite_eq_left hex]
    · simp only [hxv, ↓reduceIte]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        apply h2
        rcases h1 with ⟨u', hu', he', hsp⟩
        refine ⟨u', hu', he', ?_⟩
        dsimp only [matchingStepPos, matchingPairIdx] at hsp ⊢
        rw [hjeq] at hsp
        omega
      · omega
      · exact le_rfl
  · by_cases hxe : x = u
    · subst hxe
      simp only [lt_irrefl, Bool.not_false, true_and, ↓reduceIte]
      have hex : (∃ v : Fin (2 * m), v < x ∧ j.val ≤ v.val ∧
          matchingHasEdge w x v = true) ∨
          (∀ v : Fin (2 * m), v < x → matchingHasEdge w x v = false) :=
        Or.inl ⟨matchingOther x j, hlt, hjeq.symm.le, he⟩
      rw [ite_eq_left hex]
    · have hugtx : u < x := lt_of_le_of_ne (not_lt.mp hxu) (Ne.symm hxe)
      have hne2 : x ≠ matchingOther u j := ne_of_gt (lt_trans hlt hugtx)
      simp only [hxu, hxe, hne2, hugtx, ↓reduceIte]
      exact le_rfl

/-- Every vertex payload bit `Sum.inr x` is queried at most `matchingYBudget w x v` times from any
reachable state `v` satisfying `matchingInv w v`. -/
private theorem matchingGraph_y_count (hm : 1 ≤ m)
    (Q : BranchingProgram (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool)
    (idx : MatchingNode m ≃ Fin Q.size)
    (hQsink : ∀ v b, (matchingGraph hm).node v = .sink b → Q.stepOf (idx v) = .sink b)
    (hQbranch : ∀ v i next, (matchingGraph hm).node v = .branch i next →
      Q.stepOf (idx v) = .branch i fun a => idx (next a))
    (x : Fin (2 * m)) :
    ∀ (r : ℕ) (v : MatchingNode m), matchingRank v = r → matchingInv w v →
      (BranchingProgram.Nodes.queryTrace w Q.nodes (idx v)).count (Sum.inr x) ≤
        matchingYBudget w x v := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro v hr hinv
    cases v with
    | sink b =>
      rw [BranchingProgram.Nodes.queryTrace_eq_of_stepOf_sink Q.nodes w (hQsink (.sink b) b rfl)]
      simp
    | edgeStep u j acc seen =>
      -- Edge query does not touch `Sum.inr x`; branch on edge bit and `seen`.
      rw [BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch Q.nodes w
        (hQbranch (.edgeStep u j acc seen) _ _ rfl), List.count_cons]
      have hbeq : ((Sum.inl (matchingEdgeIdx u (matchingOther u j) (matchingOther_ne u j)) :
          Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) == Sum.inr x) = false := rfl
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero]
      set b := w (Sum.inl (matchingEdgeIdx u (matchingOther u j) (matchingOther_ne u j)))
      have hb_edge : matchingHasEdge w u (matchingOther u j) = b := by
        simp [matchingHasEdge, matchingOther_ne u j, b]
      have htake_succ := countP_take_succ_finRange (2 * m - 1)
        (fun j' => matchingHasEdge w u (matchingOther u j')) j.val j.isLt
      have hprev := hinv.left
      have htake_cur := hinv.right
      cases hb : b
      · simp only [Bool.not_false, ↓reduceIte]
        have htake' : if seen then
            ((List.finRange (2 * m - 1)).take (j.val + 1)).countP
              (fun j' => matchingHasEdge w u (matchingOther u j')) = 1
          else
            ((List.finRange (2 * m - 1)).take (j.val + 1)).countP
              (fun j' => matchingHasEdge w u (matchingOther u j')) = 0 := by
          rw [htake_succ, hb_edge, hb]
          simpa using htake_cur
        obtain ⟨hinv', hbud'⟩ := matchingAfterEdge_inv_budget w x u j acc seen hprev htake'
        have hih := ih _ (hr ▸ matchingRank_afterEdge_lt u j acc seen (by decide)) _ rfl hinv'
        exact (hih.trans hbud').trans (matchingYBudget_afterEdge_le w x u j acc seen seen id)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hseen : seen
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hseen] at htake_cur
          simp only [Bool.false_eq_true, ↓reduceIte] at htake_cur
          by_cases hlt : matchingOther u j < u
          · rw [dite_eq_left hlt]
            have hjeq : (matchingOther u j).val = j.val := by
              simp [matchingOther, (matchingOther_lt_iff u j).mp hlt]
            have hinv' : matchingInv w (.yFirst ⟨(u, matchingOther u j), hlt⟩ acc) :=
              ⟨hprev, hb_edge.trans hb, hjeq ▸ htake_cur⟩
            have hr' : matchingRank (.yFirst ⟨(u, matchingOther u j), hlt⟩ acc) < r := by
              rw [← hr]
              dsimp only [matchingRank, matchingStepPos, matchingPairIdx]
              rw [hjeq]
              omega
            exact (ih _ hr' _ rfl hinv').trans
              (matchingYBudget_yFirst_le_edgeStep w x u j acc hlt (hb_edge.trans hb))
          · rw [dite_eq_right hlt]
            have htake' : if true then
                ((List.finRange (2 * m - 1)).take (j.val + 1)).countP
                  (fun j' => matchingHasEdge w u (matchingOther u j')) = 1
              else
                ((List.finRange (2 * m - 1)).take (j.val + 1)).countP
                  (fun j' => matchingHasEdge w u (matchingOther u j')) = 0 := by
              simp only [↓reduceIte, htake_succ, hb_edge, hb, htake_cur]
            obtain ⟨hinv', hbud'⟩ := matchingAfterEdge_inv_budget w x u j acc true hprev htake'
            have hih := ih _
              (hr ▸ matchingRank_afterEdge_lt u j acc true (by decide)) _ rfl hinv'
            exact (hih.trans hbud').trans
              (matchingYBudget_afterEdge_le w x u j acc false true (fun h => by cases h))
        · simp only [↓reduceIte]
          rw [BranchingProgram.Nodes.queryTrace_eq_of_stepOf_sink Q.nodes w
            (hQsink (.sink false) false rfl)]
          simp
    | yFirst p acc =>
      -- Querying `y (p.fst)` spends its single budget unit; short-circuits if `false`.
      rw [BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch Q.nodes w
        (hQbranch (.yFirst p acc) _ _ rfl), List.count_cons]
      have hv0_lt : p.val.snd < p.val.fst := p.property
      let j : Fin (2 * m - 1) := matchingPairIdx p
      by_cases hyu : w (Sum.inr p.val.fst) = true
      · rw [ite_eq_left hyu]
        have hlt_r : matchingRank (.ySecond p acc) < r := by
          rw [← hr]
          dsimp only [matchingRank]
          omega
        have hih := ih _ hlt_r (.ySecond p acc) rfl hinv
        by_cases hxu : x = p.val.fst
        · subst hxu
          simp only [beq_self_eq_true, ↓reduceIte]
          dsimp only [matchingYBudget] at hih ⊢
          simp only [↓reduceIte] at hih ⊢
          omega
        · have hbeq : ((Sum.inr p.val.fst : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) == Sum.inr x) =
              false := beq_false_of_ne fun h => hxu (Sum.inr.inj h).symm
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero]
          refine hih.trans ?_
          dsimp only [matchingYBudget]
          simp only [hxu, ↓reduceIte]
          exact le_rfl
      · rw [ite_eq_right hyu]
        obtain ⟨hinv', hbud'⟩ := matchingAfterEdge_inv_budget w x p.val.fst j acc true
          hinv.left (by simpa only [↓reduceIte, j, matchingPairIdx] using
            matchingY_take_after w p hinv.right.left hinv.right.right)
        have hih := ih _ (hr ▸ matchingRank_afterEdge_lt p.val.fst j acc true (by decide)) _ rfl
          hinv'
        by_cases hxu : x = p.val.fst
        · subst hxu
          have hnotall : ¬ (∀ v : Fin (2 * m), v < p.val.fst →
              matchingHasEdge w p.val.fst v = false) := fun hall => by
            have := hall p.val.snd hv0_lt
            rw [hinv.right.left] at this
            cases this
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl] at hbud'
          have hbud0 :
              matchingYBudget w p.val.fst (matchingAfterEdge p.val.fst j acc true) ≤ 0 := by
            simpa [hnotall] using hbud'
          have hle0 := hih.trans hbud0
          dsimp only [matchingYBudget]
          simp only [↓reduceIte]
          exact Nat.add_le_add_right hle0 1
        · have hbeq : ((Sum.inr p.val.fst : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) == Sum.inr x) =
              false := beq_false_of_ne fun h => hxu (Sum.inr.inj h).symm
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero]
          refine (hih.trans hbud').trans ?_
          dsimp only [matchingYBudget]
          by_cases hxv0 : x = p.val.snd
          · simp only [hxv0, ↓reduceIte]
            split_ifs <;> omega
          · by_cases hlt : x < p.val.fst
            · have hnotgt : ¬ p.val.fst < x := not_lt.mpr hlt.le
              simp only [hxu, hxv0, hlt, hnotgt, ↓reduceIte]
              exact le_rfl
            · have hgt : p.val.fst < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxu)
              simp only [hxu, hxv0, hlt, hgt, ↓reduceIte]
              exact le_rfl
    | ySecond p acc =>
      -- Querying `y (p.snd)` spends its budget; degree-`1` uniqueness prevents later re-queries.
      rw [BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch Q.nodes w
        (hQbranch (.ySecond p acc) _ _ rfl), List.count_cons]
      have hv0_lt : p.val.snd < p.val.fst := p.property
      let j : Fin (2 * m - 1) := matchingPairIdx p
      obtain ⟨hinv', hbud'⟩ := matchingAfterEdge_inv_budget w x p.val.fst j
        (if w (Sum.inr p.val.snd) then !acc else acc) true hinv.left
        (by simpa only [↓reduceIte, j, matchingPairIdx] using
          matchingY_take_after w p hinv.right.left hinv.right.right)
      have hih := ih _
        (hr ▸ matchingRank_afterEdge_lt p.val.fst j _ true (by decide)) _ rfl hinv'
      by_cases hxv0 : x = p.val.snd
      · subst hxv0
        have hxu : p.val.snd ≠ p.val.fst := ne_of_lt hv0_lt
        simp only [beq_self_eq_true, ↓reduceIte]
        have hno_u' : ¬ ∃ (u' : Fin (2 * m)) (hxu' : p.val.snd < u'),
            matchingHasEdge w p.val.snd u' = true ∧
            matchingStepPos p.val.fst j <
              matchingStepPos u' ⟨p.val.snd.val, by
                have : p.val.snd.val < u'.val := hxu'
                have := u'.isLt
                omega⟩ := by
          rintro ⟨u', _, he, hsp⟩
          have he_u : matchingHasEdge w p.val.snd p.val.fst = true := by
            rw [matchingHasEdge_symm]
            exact hinv.right.left
          have heq : u' = p.val.fst :=
            matchingHasEdge_unique_of_degAll w (hinv.left p.val.snd hv0_lt) he he_u
          subst heq
          exact lt_irrefl _ hsp
        simp only [hv0_lt, hno_u', ↓reduceIte] at hbud'
        have hle0 := hih.trans hbud'
        dsimp only [matchingYBudget]
        simp only [hxu, ↓reduceIte]
        exact Nat.add_le_add_right hle0 1
      · have hbeq : ((Sum.inr p.val.snd : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) == Sum.inr x) =
            false := beq_false_of_ne fun h => hxv0 (Sum.inr.inj h).symm
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero]
        refine (hih.trans hbud').trans ?_
        dsimp only [matchingYBudget]
        by_cases hxu : x = p.val.fst
        · have hnotall : ¬ (∀ v : Fin (2 * m), v < p.val.fst →
              matchingHasEdge w p.val.fst v = false) := fun hall => by
            have := hall p.val.snd hv0_lt
            rw [hinv.right.left] at this
            cases this
          rw [hxu, ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_left rfl]
          simp [hnotall]
        · by_cases hlt : x < p.val.fst
          · have hnotgt : ¬ p.val.fst < x := not_lt.mpr hlt.le
            simp only [hxu, hxv0, hlt, hnotgt, ↓reduceIte]
            exact le_rfl
          · have hgt : p.val.fst < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxu)
            simp only [hxu, hxv0, hlt, hgt, ↓reduceIte]
            exact le_rfl

end MatchingYBudget

/-! ### Row/tail parity decomposition and evaluation correctness -/

section MatchingEval

variable {m : ℕ} (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool)

private def matchingRowParity (u : Fin (2 * m)) (k : ℕ) : Bool :=
  ((List.finRange (2 * m)).drop k).foldl (fun a v =>
    if h : v < u then
      if w (Sum.inl (matchingEdgeIdx v u (Fin.ne_of_lt h))) &&
          w (Sum.inr v) && w (Sum.inr u) then !a else a
    else a) false

private def matchingTailParity (u0 : ℕ) : Bool :=
  ((List.finRange (2 * m)).drop u0).foldl (fun acc v =>
    (List.finRange (2 * m)).foldl (fun a u =>
      if h : u < v then
        if w (Sum.inl (matchingEdgeIdx u v (Fin.ne_of_lt h))) &&
            w (Sum.inr u) && w (Sum.inr v) then !a else a
      else a) acc) false

private theorem matchingRowParity_step (u : Fin (2 * m)) (k : ℕ) (hk : k < 2 * m) :
    matchingRowParity w u k =
      xor (if h : (⟨k, hk⟩ : Fin (2 * m)) < u then
          w (Sum.inl (matchingEdgeIdx ⟨k, hk⟩ u (Fin.ne_of_lt h))) &&
            w (Sum.inr ⟨k, hk⟩) && w (Sum.inr u)
        else false) (matchingRowParity w u (k + 1)) := by
  dsimp only [matchingRowParity]
  have hdrop : (List.finRange (2 * m)).drop k =
      ⟨k, hk⟩ :: (List.finRange (2 * m)).drop (k + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [hk])]
    simp
  rw [hdrop, List.foldl_cons]
  have hxf := foldl_xor_bool ((List.finRange (2 * m)).drop (k + 1))
    (fun v => if h : v < u then
        w (Sum.inl (matchingEdgeIdx v u (Fin.ne_of_lt h))) && w (Sum.inr v) && w (Sum.inr u)
      else false)
  have hfn : (fun a v => if h : v < u then
      if w (Sum.inl (matchingEdgeIdx v u (Fin.ne_of_lt h))) &&
          w (Sum.inr v) && w (Sum.inr u) then !a else a
      else a) = fun a v => if (if h : v < u then
        w (Sum.inl (matchingEdgeIdx v u (Fin.ne_of_lt h))) && w (Sum.inr v) && w (Sum.inr u)
      else false) then !a else a := by
    funext a v
    by_cases h : v < u <;> simp [h]
  rw [hfn, hxf]
  by_cases h : (⟨k, hk⟩ : Fin (2 * m)) < u
  · simp only [h, ↓reduceDIte]
    cases (w (Sum.inl (matchingEdgeIdx ⟨k, hk⟩ u (Fin.ne_of_lt h))) &&
        w (Sum.inr ⟨k, hk⟩) && w (Sum.inr u)) <;> simp
  · simp [h]

private theorem matchingRowParity_eq_false_of_ge (u : Fin (2 * m)) {k : ℕ} (hk : u.val ≤ k) :
    matchingRowParity w u k = false := by
  have hrec : ∀ l : List (Fin (2 * m)), (∀ v ∈ l, u.val ≤ v.val) →
      l.foldl (fun a v =>
        if h : v < u then
          if w (Sum.inl (matchingEdgeIdx v u (Fin.ne_of_lt h))) &&
              w (Sum.inr v) && w (Sum.inr u) then !a else a
        else a) false = false := by
    intro l hl
    induction l with
    | nil => rfl
    | cons v t ih =>
      simp only [List.foldl_cons]
      have hnot : ¬ v < u := by
        have := hl v (List.mem_cons_self ..)
        simp only [Fin.lt_def]
        omega
      rw [dite_eq_right hnot]
      exact ih fun v' hv' => hl v' (List.mem_cons_of_mem _ hv')
  refine hrec _ fun v hv => ?_
  rcases List.getElem_of_mem hv with ⟨idx, hidx, rfl⟩
  simp only [List.getElem_drop, List.getElem_finRange]
  change u.val ≤ k + idx
  omega

private theorem matchingRowParity_eq_false_of_degFrom_zero (u : Fin (2 * m)) (k : ℕ)
    (hdeg0 : matchingDegFrom w u k = 0) :
    (if k < u.val then matchingRowParity w u k else false) = false := by
  by_cases h1 : k < u.val
  · rw [ite_eq_left h1]
    have hno_edge : ∀ v : Fin (2 * m), k ≤ v.val → v < u → matchingHasEdge w u v = false := by
      intro v hv hvu
      let jv : Fin (2 * m - 1) := ⟨v.val, lt_of_lt_of_le hvu (Nat.le_sub_one_of_lt u.isLt)⟩
      have hjv_mem : jv ∈ (List.finRange (2 * m - 1)).drop k := by
        rw [List.mem_iff_getElem]
        refine ⟨v.val - k, ?_, ?_⟩
        · simp only [List.length_drop, List.length_finRange]
          have := u.isLt
          omega
        · simp only [List.getElem_drop, List.getElem_finRange]
          apply Fin.ext
          change k + (v.val - k) = v.val
          omega
      have hall0 := List.countP_eq_zero.mp hdeg0 jv hjv_mem
      have hothv : matchingOther u jv = v := by
        have : jv.val < u.val := hvu
        simp [matchingOther, jv, this]
      rw [hothv] at hall0
      exact Bool.eq_false_iff.mpr hall0
    have hrec : ∀ l : List (Fin (2 * m)), (∀ v ∈ l, k ≤ v.val) →
        l.foldl (fun a v =>
          if h : v < u then
            if w (Sum.inl (matchingEdgeIdx v u (Fin.ne_of_lt h))) &&
                w (Sum.inr v) && w (Sum.inr u) then !a else a
          else a) false = false := by
      intro l hl
      induction l with
      | nil => rfl
      | cons v t ih =>
        simp only [List.foldl_cons]
        by_cases hv : v < u
        · have hno := hno_edge v (hl v (List.mem_cons_self ..)) hv
          have heq_e : w (Sum.inl (matchingEdgeIdx v u (Fin.ne_of_lt hv))) = false := by
            have h1' : matchingHasEdge w u v =
                w (Sum.inl (matchingEdgeIdx v u (Fin.ne_of_lt hv))) := by
              rw [matchingHasEdge, dite_eq_left (Fin.ne_of_lt hv).symm, matchingEdgeIdx_symm]
            rw [← h1', hno]
          simp only [hv, ↓reduceDIte, heq_e, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact ih fun v' hv' => hl v' (List.mem_cons_of_mem _ hv')
        · rw [dite_eq_right hv]
          exact ih fun v' hv' => hl v' (List.mem_cons_of_mem _ hv')
    refine hrec _ fun v hv => ?_
    rcases List.getElem_of_mem hv with ⟨idx, hidx, rfl⟩
    simp only [List.getElem_drop, List.getElem_finRange]
    change k ≤ k + idx
    omega
  · rw [ite_eq_right h1]

private theorem matchingTailParity_step (u0 : ℕ) (hu0 : u0 < 2 * m) :
    matchingTailParity w u0 =
      xor (matchingRowParity w ⟨u0, hu0⟩ 0) (matchingTailParity w (u0 + 1)) := by
  dsimp only [matchingTailParity, matchingRowParity]
  have hdrop : (List.finRange (2 * m)).drop u0 =
      ⟨u0, hu0⟩ :: (List.finRange (2 * m)).drop (u0 + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [hu0])]
    simp
  rw [hdrop, List.foldl_cons, List.drop_zero]
  have hinner : ∀ (v : Fin (2 * m)) (init : Bool),
      (List.finRange (2 * m)).foldl (fun a u =>
        if h : u < v then
          if w (Sum.inl (matchingEdgeIdx u v (Fin.ne_of_lt h))) &&
              w (Sum.inr u) && w (Sum.inr v) then !a else a
        else a) init =
      xor init ((List.finRange (2 * m)).foldl (fun a u =>
        if h : u < v then
          if w (Sum.inl (matchingEdgeIdx u v (Fin.ne_of_lt h))) &&
              w (Sum.inr u) && w (Sum.inr v) then !a else a
        else a) false) := fun v init => by
    have hfn : (fun a u => if h : u < v then
        if w (Sum.inl (matchingEdgeIdx u v (Fin.ne_of_lt h))) &&
            w (Sum.inr u) && w (Sum.inr v) then !a else a
        else a) = fun a u => if (if h : u < v then
          w (Sum.inl (matchingEdgeIdx u v (Fin.ne_of_lt h))) && w (Sum.inr u) && w (Sum.inr v)
        else false) then !a else a := by
      funext a u
      by_cases h : u < v <;> simp [h]
    rw [hfn, foldl_xor_bool]
  have houter : ∀ (l : List (Fin (2 * m))) (init : Bool),
      l.foldl (fun acc v =>
        (List.finRange (2 * m)).foldl (fun a u =>
          if h : u < v then
            if w (Sum.inl (matchingEdgeIdx u v (Fin.ne_of_lt h))) &&
                w (Sum.inr u) && w (Sum.inr v) then !a else a
          else a) acc) init =
      xor init (l.foldl (fun acc v =>
        (List.finRange (2 * m)).foldl (fun a u =>
          if h : u < v then
            if w (Sum.inl (matchingEdgeIdx u v (Fin.ne_of_lt h))) &&
                w (Sum.inr u) && w (Sum.inr v) then !a else a
          else a) acc) false) := by
    intro l
    induction l with
    | nil =>
      intro init
      simp
    | cons v t ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih, ih (List.foldl _ false _), hinner v init, Bool.xor_assoc]
  rw [houter]

private def matchingEvalSpec : MatchingNode m → Prop
  | .sink b => b = true
  | .edgeStep u j acc seen =>
    (if seen then matchingDegFrom w u j.val = 0 else matchingDegFrom w u j.val = 1) ∧
    (∀ u' : Fin (2 * m), u.val + 1 ≤ u'.val → matchingDegAll w u' = 1) ∧
    xor acc (xor (if j.val < u.val then matchingRowParity w u j.val else false)
      (matchingTailParity w (u.val + 1))) = true
  | .yFirst p acc =>
    matchingDegFrom w p.val.fst (p.val.snd.val + 1) = 0 ∧
    (∀ u' : Fin (2 * m), p.val.fst.val + 1 ≤ u'.val → matchingDegAll w u' = 1) ∧
    xor (xor acc (w (Sum.inr p.val.fst) && w (Sum.inr p.val.snd)))
      (matchingTailParity w (p.val.fst.val + 1)) = true
  | .ySecond p acc =>
    matchingDegFrom w p.val.fst (p.val.snd.val + 1) = 0 ∧
    (∀ u' : Fin (2 * m), p.val.fst.val + 1 ≤ u'.val → matchingDegAll w u' = 1) ∧
    xor (xor acc (w (Sum.inr p.val.snd)))
      (matchingTailParity w (p.val.fst.val + 1)) = true

private theorem matchingEvalSpec_afterEdge
    (u : Fin (2 * m)) (j : Fin (2 * m - 1)) (acc seen' : Bool) :
    matchingEvalSpec w (matchingAfterEdge u j acc seen') ↔
      (if seen' then matchingDegFrom w u (j.val + 1) = 0
       else matchingDegFrom w u (j.val + 1) = 1) ∧
      (∀ u' : Fin (2 * m), u.val + 1 ≤ u'.val → matchingDegAll w u' = 1) ∧
      xor acc (xor (if j.val + 1 < u.val then matchingRowParity w u (j.val + 1) else false)
        (matchingTailParity w (u.val + 1))) = true := by
  dsimp only [matchingAfterEdge]
  by_cases hj : j.val + 1 < 2 * m - 1
  · rw [dite_eq_left hj]
    rfl
  · rw [dite_eq_right hj]
    have hjeq : j.val + 1 = 2 * m - 1 := by
      have := j.isLt
      omega
    have hdeg0 : matchingDegFrom w u (j.val + 1) = 0 := by
      dsimp only [matchingDegFrom]
      rw [List.drop_eq_nil_of_le ((List.length_finRange).trans_le hjeq.symm.le), List.countP_nil]
    have hnotlt : ¬ j.val + 1 < u.val := by
      have := u.isLt
      omega
    cases seen'
    · simp [matchingEvalSpec, hdeg0]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hu : u.val + 1 < 2 * m
      · rw [dite_eq_left hu]
        have hsplit_u : (∀ u' : Fin (2 * m), u.val + 1 ≤ u'.val → matchingDegAll w u' = 1) ↔
            (matchingDegFrom w ⟨u.val + 1, hu⟩ 0 = 1 ∧
              ∀ u' : Fin (2 * m), u.val + 2 ≤ u'.val → matchingDegAll w u' = 1) := by
          rw [← matchingDegAll_eq_degFrom]
          refine ⟨fun h => ⟨h ⟨u.val + 1, hu⟩ le_rfl, fun u' h' => h u' (by omega)⟩,
            fun ⟨h1, h2⟩ u' h' => ?_⟩
          by_cases heq : u'.val = u.val + 1
          · have hu_eq : u' = ⟨u.val + 1, hu⟩ := Fin.ext heq
            rwa [hu_eq]
          · exact h2 u' (by omega)
        have hpar := matchingTailParity_step w (u.val + 1) hu
        dsimp only [matchingEvalSpec]
        rw [hdeg0, ite_eq_right hnotlt, ite_eq_left (Nat.zero_lt_succ _), hsplit_u, hpar]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, true_and, and_assoc]
      · rw [dite_eq_right hu]
        have hrest : ∀ u' : Fin (2 * m), u.val + 1 ≤ u'.val → matchingDegAll w u' = 1 :=
          fun u' h' => by
            have := u'.isLt
            omega
        have htp : matchingTailParity w (u.val + 1) = false := by
          dsimp only [matchingTailParity]
          have hle : (List.finRange (2 * m)).length ≤ u.val + 1 := by
            rw [List.length_finRange]
            omega
          rw [List.drop_eq_nil_of_le hle, List.foldl_nil]
        simp only [matchingEvalSpec, hdeg0, hnotlt, htp, ↓reduceIte, Bool.xor_false, true_and]
        exact ⟨fun h => ⟨fun u' hu' => hrest u' hu', h⟩, fun h => h.right⟩

private theorem matchingGraph_eval (hm : 1 ≤ m)
    (Q : BranchingProgram (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool)
    (idx : MatchingNode m ≃ Fin Q.size)
    (hQsink : ∀ v b, (matchingGraph hm).node v = .sink b → Q.stepOf (idx v) = .sink b)
    (hQbranch : ∀ v i next, (matchingGraph hm).node v = .branch i next →
      Q.stepOf (idx v) = .branch i fun a => idx (next a)) :
    ∀ (r : ℕ) (v : MatchingNode m), matchingRank v = r →
      (Q.nodes.eval w (idx v) = true ↔ matchingEvalSpec w v) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro v hr
    cases v with
    | sink b =>
      rw [BranchingProgram.Nodes.eval_eq_of_stepOf_sink Q.nodes w (hQsink (.sink b) b rfl)]
      rfl
    | edgeStep u j acc seen =>
      rw [BranchingProgram.Nodes.eval_eq_of_stepOf_branch Q.nodes w
        (hQbranch (.edgeStep u j acc seen) _ _ rfl)]
      set b := w (Sum.inl (matchingEdgeIdx u (matchingOther u j) (matchingOther_ne u j)))
      have hb_edge : matchingHasEdge w u (matchingOther u j) = b := by
        simp [matchingHasEdge, matchingOther_ne u j, b]
      have hdeg_step := countP_drop_finRange_eq_one_iff (2 * m - 1)
        (fun j' => matchingHasEdge w u (matchingOther u j')) j.val seen
      simp only [j.isLt, ↓reduceDIte, hb_edge] at hdeg_step
      -- Peel the `j`-th term off `matchingRowParity w u j.val` when `j < u`.
      have hrow_rel : (if j.val < u.val then matchingRowParity w u j.val else false) =
          xor (if j.val < u.val then b && w (Sum.inr (matchingOther u j)) && w (Sum.inr u)
            else false)
          (if j.val + 1 < u.val then matchingRowParity w u (j.val + 1) else false) := by
        by_cases hlt : j.val < u.val
        · have hlt2 : j.val < 2 * m := by
            have := u.isLt
            omega
          have hoth : matchingOther u j = ⟨j.val, hlt2⟩ := by simp [matchingOther, hlt]
          have hr1 := matchingRowParity_step w u j.val hlt2
          have hltF : (⟨j.val, hlt2⟩ : Fin (2 * m)) < u := hlt
          simp only [hlt, hltF, ↓reduceIte, ↓reduceDIte] at hr1 ⊢
          rw [hr1]
          have hidx_eq : matchingEdgeIdx ⟨j.val, hlt2⟩ u (Fin.ne_of_lt hltF) =
              matchingEdgeIdx u (matchingOther u j) (matchingOther_ne u j) := by
            rw [matchingEdgeIdx_symm]
            congr 1
            exact hoth.symm
          rw [hidx_eq, ← hoth]
          by_cases hlt' : j.val + 1 < u.val
          · simp [hlt', b]
          · simp [hlt', matchingRowParity_eq_false_of_ge w u (by omega : u.val ≤ j.val + 1), b]
        · have hlt' : ¬ j.val + 1 < u.val := by omega
          simp [hlt, hlt']
      cases hb : b
      · simp only [Bool.not_false, ↓reduceIte]
        rw [ih _ (hr ▸ matchingRank_afterEdge_lt u j acc seen (by decide)) _ rfl,
          matchingEvalSpec_afterEdge]
        dsimp only [matchingEvalSpec]
        rw [hrow_rel, hb]
        simp only [Bool.false_and, ite_self, Bool.false_xor]
        refine and_congr_left fun _ => ?_
        dsimp only [matchingDegFrom]
        rw [hdeg_step, hb]
        cases seen <;> simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hseen : seen
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hdeg_iff : matchingDegFrom w u (j.val + 1) = 0 ↔
              matchingDegFrom w u j.val = 1 := by
            dsimp only [matchingDegFrom]
            rw [hseen, hb] at hdeg_step
            exact hdeg_step.symm
          by_cases hlt : matchingOther u j < u
          · rw [dite_eq_left hlt]
            have hlt' : j.val < u.val := (matchingOther_lt_iff u j).mp hlt
            have hjeq : (matchingOther u j).val = j.val := by simp [matchingOther, hlt']
            have hr' : matchingRank (.yFirst ⟨(u, matchingOther u j), hlt⟩ acc) < r := by
              rw [← hr]
              dsimp only [matchingRank, matchingStepPos, matchingPairIdx]
              rw [hjeq]
              omega
            rw [ih _ hr' _ rfl]
            dsimp only [matchingEvalSpec]
            simp only [hjeq, Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun ⟨h1, h2, h3⟩ => ⟨hdeg_iff.mp h1, h2, ?_⟩,
              fun ⟨h1, h2, h3⟩ => ⟨hdeg_iff.mpr h1, h2, ?_⟩⟩
            · rw [hrow_rel, ite_eq_left hlt', hb,
                matchingRowParity_eq_false_of_degFrom_zero w u (j.val + 1) h1]
              simpa only [Bool.true_and, Bool.xor_false, Bool.and_comm, Bool.xor_assoc] using h3
            · rw [hrow_rel, ite_eq_left hlt', hb,
                matchingRowParity_eq_false_of_degFrom_zero w u (j.val + 1) (hdeg_iff.mpr h1)] at h3
              simpa only [Bool.true_and, Bool.xor_false, Bool.and_comm, Bool.xor_assoc] using h3
          · rw [dite_eq_right hlt]
            have hnotlt : ¬ j.val < u.val := fun h => hlt ((matchingOther_lt_iff u j).mpr h)
            rw [ih _ (hr ▸ matchingRank_afterEdge_lt u j acc true (by decide)) _ rfl,
              matchingEvalSpec_afterEdge]
            dsimp only [matchingEvalSpec]
            simp only [↓reduceIte, Bool.false_eq_true]
            refine and_congr hdeg_iff (and_congr_right fun _ => ?_)
            rw [hrow_rel, ite_eq_right hnotlt, Bool.false_xor]
        · simp only [↓reduceIte]
          rw [BranchingProgram.Nodes.eval_eq_of_stepOf_sink Q.nodes w
            (hQsink (.sink false) false rfl)]
          dsimp only [matchingEvalSpec]
          rw [hseen, hb] at hdeg_step
          exact ⟨fun h => (by cases h), fun h => False.elim (hdeg_step.mp h.left)⟩
    | yFirst p acc =>
      rw [BranchingProgram.Nodes.eval_eq_of_stepOf_branch Q.nodes w
        (hQbranch (.yFirst p acc) _ _ rfl)]
      let j : Fin (2 * m - 1) := matchingPairIdx p
      cases hyu : w (Sum.inr p.val.fst)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih _ (hr ▸ matchingRank_afterEdge_lt p.val.fst j acc true (by decide)) _ rfl,
          matchingEvalSpec_afterEdge]
        dsimp only [matchingEvalSpec]
        simp only [↓reduceIte, hyu, Bool.false_and, Bool.xor_false]
        refine and_congr_right fun h1 => and_congr_right fun _ => ?_
        rw [matchingRowParity_eq_false_of_degFrom_zero w p.val.fst (j.val + 1) h1, Bool.false_xor]
      · simp only [↓reduceIte]
        have hlt_r : matchingRank (.ySecond p acc) < r := by
          rw [← hr]
          dsimp only [matchingRank]
          omega
        rw [ih _ hlt_r (.ySecond p acc) rfl]
        simp [matchingEvalSpec, hyu]
    | ySecond p acc =>
      rw [BranchingProgram.Nodes.eval_eq_of_stepOf_branch Q.nodes w
        (hQbranch (.ySecond p acc) _ _ rfl)]
      let j : Fin (2 * m - 1) := matchingPairIdx p
      rw [ih _ (hr ▸ matchingRank_afterEdge_lt p.val.fst j _ true (by decide)) _ rfl,
        matchingEvalSpec_afterEdge]
      dsimp only [matchingEvalSpec]
      simp only [↓reduceIte]
      refine and_congr_right fun h1 => and_congr_right fun _ => ?_
      rw [matchingRowParity_eq_false_of_degFrom_zero w p.val.fst (j.val + 1) h1, Bool.false_xor]
      cases w (Sum.inr p.val.snd) <;> cases acc <;> simp

end MatchingEval

/-- Each undirected edge index `e` has at most two ordered scan-position preimages `(u, j)`. -/
private theorem card_matchingEdgeIdx_preimage_le_two (m' : ℕ)
    (e : Fin ((m' + 1) * (2 * (m' + 1) - 1))) :
    #{uj : Fin (2 * (m' + 1)) × Fin (2 * (m' + 1) - 1) |
      matchingEdgeIdx uj.fst (matchingOther uj.fst uj.snd)
        (matchingOther_ne uj.fst uj.snd) = e} ≤ 2 := by
  set S := univ.filter fun uj : Fin (2 * (m' + 1)) × Fin (2 * (m' + 1) - 1) =>
    matchingEdgeIdx uj.fst (matchingOther uj.fst uj.snd) (matchingOther_ne uj.fst uj.snd) = e
  by_cases hne : S.Nonempty
  · obtain ⟨⟨u₀, j₀⟩, h₀⟩ := hne
    have he0 := (Finset.mem_filter.mp h₀).right
    let v₀ := matchingOther u₀ j₀
    let j₀' : Fin (2 * (m' + 1) - 1) :=
      if hlt : u₀.val < v₀.val then ⟨u₀.val, by omega⟩
      else ⟨u₀.val - 1, by
        have := Fin.val_ne_of_ne (matchingOther_ne u₀ j₀)
        omega⟩
    have hsub : S ⊆ {(u₀, j₀), (v₀, j₀')} := by
      intro ⟨u, j⟩ huj
      have he1 := (Finset.mem_filter.mp huj).right
      have hpair := (matchingEdgeIdx_eq_iff (matchingOther_ne u j)
        (matchingOther_ne u₀ j₀)).mp (he1.trans he0.symm)
      rcases hpair with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
      · have hj := matchingOther_injective u hv
        subst hj
        exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Prod.ext rfl ?_))
        apply matchingOther_injective v₀
        rw [hv]
        by_cases hlt : u₀.val < v₀.val
        · have hj0 : j₀' = ⟨u₀.val, by omega⟩ := dite_eq_left hlt
          rw [hj0]
          simp [matchingOther, hlt]
        · have hj0 : j₀' = ⟨u₀.val - 1, by
              have := Fin.val_ne_of_ne (matchingOther_ne u₀ j₀)
              have := u₀.isLt
              omega⟩ :=
            dite_eq_right hlt
          rw [hj0]
          have hne_val : u₀.val ≠ v₀.val := Fin.val_ne_of_ne (matchingOther_ne u₀ j₀)
          have hnot : ¬ u₀.val - 1 < v₀.val := by omega
          simp only [matchingOther, hnot, ↓reduceDIte]
          exact Fin.ext (by
            dsimp only
            omega)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-! ### Main semantic read-`2` upper bound for `matchingIP m` -/

/-- **Linear-size, linear-time, all-input deterministic `IsSemanticReadK 2` upper bound for
`matchingIP m`**: scanning each vertex `u : Fin (2 * m)` in order and querying `y u, y v` only on
the first true edge `{v, u}` with `v < u` (short-circuiting on `y u = false`) ensures every edge
bit is queried `≤ 2` times and every vertex payload bit `Sum.inr i` is queried `≤ 1` time on
every input (accepting or rejecting). -/
theorem exists_semanticReadTwo_bp_matchingIP (m : ℕ) :
    ∃ Q : BranchingProgram (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool,
      Q.IsSemanticReadK 2 ∧
      (∀ w i, (Q.queryTrace w).count (Sum.inr i) ≤ 1) ∧
      Q.RunsInTime (4 * m ^ 2) ∧
      Q.size ≤ 12 * m * (2 * m - 1) + 2 ∧
      ∀ w, Q.eval w = matchingIP m w := by
  cases m with
  | zero =>
    refine ⟨BranchingProgram.const _ Bool false, ?_, ?_, ?_, by decide, fun w => by
      simp [matchingIP]⟩
    · intro w i
      cases i with
      | inl e => exact e.elim0
      | inr v => exact v.elim0
    · intro w i
      exact i.elim0
    · intro w
      change BranchingProgram.Nodes.evalTime w
        (BranchingProgram.Nodes.node .empty (.sink false)) 0 ≤ 0
      rfl
  | succ m' =>
    have hm : 1 ≤ m' + 1 := Nat.succ_pos m'
    let : Fintype (MatchingNode (m' + 1)) := Fintype.ofEquiv _ (matchingNodeEquiv (m' + 1)).symm
    obtain ⟨Q, idx, hQstart, hQs, hQb⟩ := (matchingGraph hm).exists_branchingProgram_stepOf
    -- Size bound from `matchingNodeEquiv`.
    have hcard : Q.size = 12 * (m' + 1) * (2 * (m' + 1) - 1) + 2 := by
      rw [← Fintype.card_fin Q.size, Fintype.card_congr (idx.symm.trans (matchingNodeEquiv _))]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      rw [card_lt_pairs_fin]
      have hdiv : 2 * (m' + 1) * (2 * (m' + 1) - 1) / 2 = (m' + 1) * (2 * (m' + 1) - 1) := by
        rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ two_pos]
      rw [hdiv]
      ring
    -- Payload-query bound (`≤ 1`) and all-input semantic read-`2` bound.
    have hy_le1 : ∀ w i, (Q.queryTrace w).count (Sum.inr i) ≤ 1 := fun w i => by
      have hstart_inv : matchingInv w (matchingGraph hm).start :=
        ⟨fun a ha => absurd ha (Nat.not_lt_zero _), by simp⟩
      have h := matchingGraph_y_count w hm Q idx (fun _ _ => hQs) (fun _ _ _ => hQb) i _ _ rfl
        hstart_inv
      have htr : Q.queryTrace w =
          BranchingProgram.Nodes.queryTrace w Q.nodes (idx (matchingGraph hm).start) := by
        rw [BranchingProgram.queryTrace, hQstart]
      rw [htr]
      refine h.trans ?_
      dsimp only [matchingYBudget, matchingGraph]
      split_ifs <;> omega
    have hsem2 : Q.IsSemanticReadK 2 := by
      rw [BranchingProgram.isSemanticReadK_iff_count_queryTrace]
      intro w coord
      cases coord with
      | inl e =>
        have h := matchingGraph_edge_count w hm Q idx (fun _ _ => hQs) (fun _ _ _ => hQb) e
          (matchingRank (matchingGraph hm).start) (matchingGraph hm).start rfl
        have htr : Q.queryTrace w =
            BranchingProgram.Nodes.queryTrace w Q.nodes (idx (matchingGraph hm).start) := by
          rw [BranchingProgram.queryTrace, hQstart]
        have hle : (Q.queryTrace w).count (Sum.inl e) ≤ 2 := by
          rw [htr]
          refine h.trans ((Finset.card_le_card fun uj huj => ?_).trans
            (card_matchingEdgeIdx_preimage_le_two m' e))
          simp only [mem_filter, mem_univ, true_and] at huj ⊢
          exact huj.left
        convert hle
      | inr i => convert (hy_le1 w i).trans (by decide : 1 ≤ 2)
    -- Linear time bound from summing edge (`≤ 2`) and payload (`≤ 1`) query counts.
    have htime : Q.RunsInTime (4 * (m' + 1) ^ 2) := by
      intro w
      rw [BranchingProgram.evalTime_eq_sum_count_queryTrace, Fintype.sum_sum_type]
      have hL : (∑ e : Fin ((m' + 1) * (2 * (m' + 1) - 1)),
          @List.count _ instBEqOfDecidableEq (Sum.inl e) (Q.queryTrace w)) ≤
          2 * ((m' + 1) * (2 * (m' + 1) - 1)) := by
        calc _ ≤ ∑ _e : Fin ((m' + 1) * (2 * (m' + 1) - 1)), 2 :=
              Finset.sum_le_sum fun e _ => by
                convert (BranchingProgram.isSemanticReadK_iff_count_queryTrace 2 Q).mp
                  hsem2 w (Sum.inl e)
          _ = 2 * ((m' + 1) * (2 * (m' + 1) - 1)) := by simp [Nat.mul_comm]
      have hR : (∑ i : Fin (2 * (m' + 1)),
          @List.count _ instBEqOfDecidableEq (Sum.inr i) (Q.queryTrace w)) ≤ 2 * (m' + 1) := by
        calc _ ≤ ∑ _i : Fin (2 * (m' + 1)), 1 :=
              Finset.sum_le_sum fun i _ => by convert hy_le1 w i
          _ = 2 * (m' + 1) := by simp
      have hsub : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
      have hsq : 2 * ((m' + 1) * (2 * (m' + 1) - 1)) + 2 * (m' + 1) = 4 * (m' + 1) ^ 2 := by
        rw [hsub]
        ring
      omega
    -- Evaluation correctness matching `matchingIP (m' + 1)`.
    refine ⟨Q, hsem2, hy_le1, htime, hcard.le, fun w => ?_⟩
    rw [Bool.eq_iff_iff]
    have h0 := matchingGraph_eval w hm Q idx (fun _ _ => hQs) (fun _ _ _ => hQb)
      (matchingRank (matchingGraph hm).start) (matchingGraph hm).start rfl
    have hstart_ev : Q.eval w = Q.nodes.eval w (idx (matchingGraph hm).start) := by
      rw [BranchingProgram.eval, hQstart]
    rw [hstart_ev, h0]
    dsimp only [matchingEvalSpec, matchingGraph]
    simp only [Bool.false_eq_true, ↓reduceIte, lt_irrefl, Bool.false_xor]
    have htp0 : matchingTailParity w 0 = matchingTailParity w 1 := by
      rw [matchingTailParity_step w 0 (by omega),
        matchingRowParity_eq_false_of_ge w ⟨0, by omega⟩ le_rfl, Bool.false_xor]
    have hmip : matchingIP (m' + 1) w = true ↔
        (∀ u : Fin (2 * (m' + 1)), matchingDegAll w u = 1) ∧ matchingTailParity w 0 = true := by
      rw [matchingIP, Bool.and_eq_true, List.all_eq_true]
      simp only [List.mem_finRange, true_implies, beq_iff_eq]
      rfl
    rw [hmip, htp0, ← matchingDegAll_eq_degFrom]
    constructor
    · rintro ⟨h0', hrest, htp⟩
      refine ⟨fun u => ?_, htp⟩
      by_cases hu0 : u.val = 0
      · have heq : u = ⟨0, by omega⟩ := Fin.ext hu0
        rw [heq]
        exact h0'
      · exact hrest u (by omega)
    · rintro ⟨hall, htp⟩
      exact ⟨hall ⟨0, by omega⟩, fun u _ => hall u, htp⟩

end Cslib.BranchingPrograms
