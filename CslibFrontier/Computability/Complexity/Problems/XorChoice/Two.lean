/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.XorChoice
import CslibFrontier.Computability.Complexity.Problems.XORSAT
import CslibFrontier.Tactic.PolyTime

/-!
# XOR choice with two candidates per list

At each list start with the first word. Switching to the second adds their XOR.
This gives one Boolean variable per list and one affine equation per target bit.
The reduction uses the native dense XOR-SAT solver. It works for arbitrary targets
and allows identical candidates and empty words.

## Main result

* `Cslib.Complexity.XorChoice.Two.mem_P` decides the two-choice language in polynomial time.
-/

public section

namespace Cslib.Complexity.XorChoice

open Turing.MultiTapeTM

/-- A witness reaches the target exactly when its column parities match the target bits. -/
private theorem mem_iff_columnParity {a : XorChoiceInstance}
    (hwidth : ∀ r ∈ a.lists, ∀ w ∈ r, w.length = a.target.length) :
    a ∈ XorChoice ↔ ∃ ws : List (List Bool),
      List.Forall₂ (fun xs w => w ∈ xs) a.lists ws ∧
      ∀ i < a.target.length, (ws.map fun w => w.getD i false).sum = a.target.getD i false := by
  refine exists_congr fun ws => and_congr_right fun hws => ?_
  have hw : ∀ w ∈ ws, w.length = a.target.length := by
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hw
    have hi : i.val < a.lists.length := by rw [hws.length_eq]; exact i.isLt
    exact hwidth _ (List.getElem_mem hi) _ (hws.get hi i.isLt)
  rw [and_iff_right hw]
  have eq (i : ℕ) (hi : i < a.target.length) :
      (BitString.listXor a.target.length ws).getD i false =
        (ws.map fun w => w.getD i false).sum := by
    simp [BitString.listXor, List.getD_eq_getElem?_getD, hi, List.sum_eq_foldl,
      Bool.add_eq_xor, Bool.zero_eq_false]
  constructor
  · intro h i hi
    rw [← eq i hi, h]
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hi', Option.getD_some] using
      (eq i hi').trans (h i hi')

/-- Each row contains exactly two words, both of the target width. -/
@[expose] def Two : Set XorChoiceInstance :=
  {a | (∀ r ∈ a.lists, r.length = 2 ∧ ∀ w ∈ r, w.length = a.target.length) ∧
    a ∈ XorChoice}

private example :
    (⟨[[[false], [true]], [[false], [false]]], [true]⟩ : XorChoiceInstance) ∈ Two := by
  refine ⟨by decide, [[true], [false]], ?_, by decide, by decide⟩
  simp [List.forall₂_cons]

private example : (⟨[[[], []]], []⟩ : XorChoiceInstance) ∈ Two := by
  refine ⟨by decide, [[]], ?_, by decide, by decide⟩
  simp [List.forall₂_cons]

private example : (⟨[[[false], []]], [false]⟩ : XorChoiceInstance) ∉ Two := by
  intro h
  exact (by decide : ([] : List Bool).length ≠ 1) ((h.1 [[false], []] (by simp)).2 [] (by simp))

private def validTwo (a : XorChoiceInstance) : Bool :=
  a.lists.all fun r => (r.length == 2) && r.all fun w => w.length == a.target.length

private def coeff (i : ℕ) (r : List (List Bool)) : Bool :=
  (r.getD 0 []).getD i false ^^ (r.getD 1 []).getD i false

private def base (i : ℕ) (r : List (List Bool)) : Bool := (r.getD 0 []).getD i false

private def system (a : XorChoiceInstance) : XORSAT.Dense.Input :=
  ⟨a.lists.length, (List.range a.target.length).map fun i =>
    ⟨a.lists.map (coeff i), a.target.getD i false ^^ (a.lists.map (base i)).sum⟩⟩

open scoped XORSAT.Dense in
private theorem system_polyTime :
    ComputableInPolyTime system encXorChoice XORSAT.Dense.encInput := by
  have := XORSAT.computableInPolyTime_sum
  polytime [system, coeff, base]

private theorem selections (rs : List (List (List Bool))) (h : ∀ r ∈ rs, r.length = 2)
    (Q : (ℕ → Bool) → Prop) :
    (∃ ws, List.Forall₂ (fun xs w => w ∈ xs) rs ws ∧
      Q (fun i => (ws.map fun w => w.getD i false).sum)) ↔
    ∃ bs : List Bool, bs.length = rs.length ∧
      Q (fun i => (rs.map (base i)).sum + BitString.listDot (rs.map (coeff i)) bs) := by
  induction rs generalizing Q with
  | nil =>
    simp [List.forall₂_nil_left_iff, BitString.listDot_nil_left,
      Bool.zero_eq_false, Bool.add_eq_xor]
  | cons r rs ih =>
    obtain ⟨u,v,rfl⟩ := List.length_eq_two.mp (h r List.mem_cons_self)
    have ht := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    have step (b : Bool) (bs : List Bool) :
        (fun i => (([u,v] :: rs).map (base i)).sum +
          BitString.listDot (([u,v] :: rs).map (coeff i)) (b :: bs)) =
        fun i => (if b then v else u).getD i false +
          ((rs.map (base i)).sum + BitString.listDot (rs.map (coeff i)) bs) := by
      funext i
      simp only [List.map_cons, List.sum_cons, BitString.listDot_cons]
      rw [add_add_add_comm]
      cases b <;> simp [base, coeff, Bool.mul_eq_and, Bool.add_eq_xor]
    constructor
    · rintro ⟨ws, hw, hq⟩
      obtain ⟨w, t, hmem, ht', rfl⟩ := List.forall₂_cons_left_iff.mp hw
      obtain ⟨b, rfl⟩ : ∃ b : Bool, (if b then v else u) = w := by
        simpa [eq_comm] using hmem
      obtain ⟨bs, hl, hs⟩ := (ht (fun f => Q (fun i =>
        (if b then v else u).getD i false + f i))).mp ⟨t, ht', by simpa using hq⟩
      exact ⟨b :: bs, by simp [hl], by rw [step]; exact hs⟩
    · rintro ⟨bs, hl, hs⟩
      cases bs with
      | nil => simp at hl
      | cons b bs =>
        rw [step] at hs
        obtain ⟨t, hw, hq⟩ := (ht (fun f => Q (fun i =>
          (if b then v else u).getD i false + f i))).mpr ⟨bs, by simpa using hl, hs⟩
        exact ⟨(if b then v else u) :: t, .cons (by cases b <;> simp) hw, by simpa using hq⟩

private theorem correct {a : XorChoiceInstance}
    (h : ∀ r ∈ a.lists, r.length = 2 ∧ ∀ w ∈ r, w.length = a.target.length) :
    a ∈ XorChoice ↔ XORSAT.Dense.decide (system a) = true := by
  rw [mem_iff_columnParity (fun r hr => (h r hr).2), XORSAT.Dense.decide_eq_true_iff]
  have hw : XORSAT.Dense.Width (system a).width (system a).rows := by
    simp [XORSAT.Dense.Width, system]
  rw [and_iff_right hw]
  have he (x y z : Bool) : x + y = z ↔ y = (z ^^ x) := by
    cases x <;> cases y <;> cases z <;> decide
  refine (selections a.lists (fun r hr => (h r hr).1)
    (fun f => ∀ i < a.target.length, f i = a.target.getD i false)).trans ?_
  simp [XORSAT.Dense.Satisfiable, XORSAT.Dense.Holds, system, he]

/-- Two-choice XOR with arbitrary target is in P under the explicit list encoding. -/
theorem Two.mem_P : Two ∈ P encXorChoice := by
  have hs := XORSAT.Dense.computableInPolyTime_decide.comp system_polyTime
  refine ⟨fun a => validTwo a && XORSAT.Dense.decide (system a), ?_, fun a => ?_⟩
  · polytime [validTwo]
  · simp only [Two, Set.mem_ofPred_eq, validTwo, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    exact and_congr_right fun h => correct h

end Cslib.Complexity.XorChoice
