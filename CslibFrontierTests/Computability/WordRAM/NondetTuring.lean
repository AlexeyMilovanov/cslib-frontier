/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.WordRAM.NondetTuring

/-!
# Tests for `CslibFrontier.Computability.WordRAM.NondetTuring`

Exercises `prefilterFrames`, `verifyAdditiveExec`, `verifyAdditiveExecList`, completeness,
soundness, single-valuedness, and the `RAMTIME .additive ⊆ NTIME ∩ coNTIME` simulation theorem.
-/

public section

namespace CslibFrontierTests.Computability.WordRAM.NondetTuring

open Cslib.WordRAM Cslib.Complexity

/-- Non-trivial bitstring language of strings beginning with `true`. -/
@[expose] def startsTrueLang : Set (List Bool) := {bs | bs.head? = some true}

/-- Positive membership witness for `startsTrueLang`. -/
theorem mem_startsTrueLang_true : [true] ∈ startsTrueLang := rfl

/-- Empty-input membership witness for `startsTrueLangᶜ`. -/
theorem mem_startsTrueLang_compl_nil : [] ∈ startsTrueLangᶜ := by simp [startsTrueLang]

/-- Nonempty negative membership witness for `startsTrueLangᶜ`. -/
theorem mem_startsTrueLang_compl_false : [false] ∈ startsTrueLangᶜ := by simp [startsTrueLang]

/-- Input-reading, branching additive program deciding `startsTrueLang`: loads the input length
from address `0`, branches to reject empty inputs, loads the first input word from address `1`,
and branches to halt with `1` iff it is nonzero. -/
@[expose] def startsTrueProg : Program .additive 2 :=
  [ .op (.load 0 0),
    .branch (.eq 0 1) 6,
    .op (.const 0 1),
    .op (.load 0 0),
    .branch (.eq 0 1) 6,
    .halt 0,
    .halt 1 ]

/-- `startsTrueProg` rejects the empty input in `3` instructions. -/
theorem startsTrueProg_executes_nil {w : ℕ} :
    Executes w startsTrueProg (.init []) 0 3 := by
  refine .of_run (fuel := 3) ?_
  simp [run, Cslib.WordRAM.step, startsTrueProg, Op.eval, State.init]

/-- `startsTrueProg` rejects inputs starting with `false` in `6` instructions. -/
theorem startsTrueProg_executes_false {w : ℕ} (h1 : Fits w 1) (bs : List Bool) :
    Executes w startsTrueProg (.init ((false :: bs).map Bool.toNat)) 0 6 := by
  refine .of_run (fuel := 6) ?_
  simp [run, Cslib.WordRAM.step, startsTrueProg, Op.eval, State.init, Data.put, h1]

/-- `startsTrueProg` accepts inputs starting with `true` in `6` instructions. -/
theorem startsTrueProg_executes_true {w : ℕ} (h1 : Fits w 1) (bs : List Bool) :
    Executes w startsTrueProg (.init ((true :: bs).map Bool.toNat)) 1 6 := by
  refine .of_run (fuel := 6) ?_
  simp [run, Cslib.WordRAM.step, startsTrueProg, Op.eval, State.init, Data.put, h1]

private theorem inputFits_four_pair {a b : ℕ} (ha : a < 16) (hb : b < 16) :
    InputFits 4 [a, b] := by
  refine ⟨fits_iff.mpr (by simp), fun x hx => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> exact fits_iff.mpr (by omega)

example :
    (∃ cert : List Bool,
      cert.length = additiveCertLen startsTrueProg.length 2 4 6 ∧
        verifyAdditiveExec startsTrueProg ⟨4, [1, 0], 1, 6⟩ cert = true) ∧
    (∃ cert : List Bool,
      cert.length = additiveCertLen startsTrueProg.length 2 4 6 ∧
        verifyAdditiveExec startsTrueProg ⟨4, [0, 1], 0, 6⟩ cert = true) ∧
    (∃ cert : List Bool,
      cert.length = additiveCertLen startsTrueProg.length 2 4 3 ∧
        verifyAdditiveExec startsTrueProg ⟨4, [], 0, 3⟩ cert = true) :=
  ⟨verifyAdditiveExec_complete (q := ⟨4, [1, 0], 1, 6⟩) (inputFits_four_pair (by omega) (by omega))
      le_rfl (startsTrueProg_executes_true (by decide) [false]) le_rfl,
    verifyAdditiveExec_complete (q := ⟨4, [0, 1], 0, 6⟩) (inputFits_four_pair (by omega) (by omega))
      le_rfl (startsTrueProg_executes_false (by decide) [true]) le_rfl,
    verifyAdditiveExec_complete (q := ⟨4, [], 0, 3⟩) ⟨by decide, fun _ h => by simp at h⟩
      le_rfl startsTrueProg_executes_nil le_rfl⟩

private theorem verifyAdditiveExec_false_of_executes {r : ℕ} {p : Program .additive r}
    {w v v' steps stepBound : ℕ} {input : List ℕ} (hfit : InputFits w input)
    (hsteps : steps ≤ stepBound) (hex : Executes w p (.init input) v steps) (hne : v ≠ v')
    (cert : List Bool) :
    verifyAdditiveExec p ⟨w, input, v', stepBound⟩ cert = false := by
  refine Bool.eq_false_iff.mpr fun htrue => ?_
  obtain ⟨_, _, hok⟩ := verifyAdditiveExec_complete (q := ⟨w, input, v, stepBound⟩)
    hfit hsteps hex le_rfl
  exact hne (verifyAdditiveExec_unique hok htrue)

example (cert : List Bool) :
    verifyAdditiveExec startsTrueProg ⟨4, [1, 0], 0, 6⟩ cert = false ∧
      verifyAdditiveExec startsTrueProg ⟨4, [0, 1], 1, 6⟩ cert = false ∧
      verifyAdditiveExec startsTrueProg ⟨4, [], 1, 3⟩ cert = false :=
  ⟨verifyAdditiveExec_false_of_executes (inputFits_four_pair (by decide) (by decide)) le_rfl
      (startsTrueProg_executes_true (by decide) [false]) (by decide) cert,
    verifyAdditiveExec_false_of_executes (inputFits_four_pair (by decide) (by decide)) le_rfl
      (startsTrueProg_executes_false (by decide) [true]) (by decide) cert,
    verifyAdditiveExec_false_of_executes ⟨by decide, fun _ h => by simp at h⟩ le_rfl
      startsTrueProg_executes_nil (by decide) cert⟩

example : ∃ m ≤ 6, Executes 4 startsTrueProg (.init [1, 0]) 1 m := by
  obtain ⟨_, _, hok⟩ := verifyAdditiveExec_complete (q := ⟨4, [1, 0], 1, 6⟩)
    (inputFits_four_pair (by omega) (by omega)) le_rfl
    (startsTrueProg_executes_true (by decide) [false]) le_rfl
  exact verifyAdditiveExec_sound hok

/-- Additive list-output program that reads the first input word from address `1`, increments it
via `Basis.additive` addition, stores the updated word back at address `1`, and halts with
address `0` to return the modified list. -/
@[expose] def incHeadListProg : Program .additive 3 :=
  [ .op (.const 1 1),
    .op (.load 2 1),
    .op (.alu ⟨.bin .add, by simp⟩ 2 ![2, 1]),
    .op (.store 1 2),
    .halt 0 ]

/-- `incHeadListProg` mutates `[1, 2]` to `[2, 2]` in `5` instructions (`4` transitions plus
`halt`) at width `4`. -/
theorem incHeadListProg_executesList :
    ExecutesList 4 incHeadListProg (.init [1, 2]) [2, 2] 5 := by
  let d₀ : Data 3 := Data.init [1, 2]
  let d₁ : Data 3 := d₀.set 1 1
  let d₂ : Data 3 := d₁.set 2 1
  let d₃ : Data 3 := d₂.set 2 2
  let d₄ : Data 3 := d₃.write 1 2
  have h01 : Next 4 incHeadListProg ⟨0, d₀⟩ ⟨1, d₁⟩ :=
    step_op rfl (by simp [Data.put, fits_iff, d₀, d₁])
  have h12 : Next 4 incHeadListProg ⟨1, d₁⟩ ⟨2, d₂⟩ :=
    step_op rfl (by simp [d₀, d₁, d₂])
  have h23 : Next 4 incHeadListProg ⟨2, d₂⟩ ⟨3, d₃⟩ :=
    step_op rfl (by
      simp [Basis.additive, Basis.restrict, StandardOp.eval, Data.put, fits_iff, d₀, d₁, d₂, d₃])
  have h34 : Next 4 incHeadListProg ⟨3, d₃⟩ ⟨4, d₄⟩ :=
    step_op rfl (by simp [d₀, d₁, d₂, d₃, d₄])
  have hruns : Runs 4 incHeadListProg (.init [1, 2]) ⟨4, d₄⟩ 4 :=
    (((Relation.RelatesInSteps.refl _).head _ _ _ _ h34).head _ _ _ _ h23).head _ _ _ _ h12 |>.head
      _ _ _ _ h01
  have hout : outputList d₄.mem 0 = [2, 2] := by
    simp [outputList, readMemSlice, List.range_succ, d₀, d₁, d₂, d₃, d₄]
  exact ⟨⟨4, d₄⟩, 4, 0, hruns, rfl, hout, by decide, rfl⟩

example :
    ∃ cert : List Bool,
      cert.length = additiveCertLen incHeadListProg.length 3 4 5 ∧
        verifyAdditiveExecList incHeadListProg ⟨4, [1, 2], [2, 2], 5⟩ cert = true :=
  verifyAdditiveExecList_complete (q := ⟨4, [1, 2], [2, 2], 5⟩)
    (inputFits_four_pair (by omega) (by omega)) le_rfl incHeadListProg_executesList le_rfl

example (cert : List Bool) :
    verifyAdditiveExecList incHeadListProg ⟨4, [1, 2], [1, 2], 5⟩ cert = false := by
  refine Bool.eq_false_iff.mpr fun htrue => ?_
  obtain ⟨cert', _, hok⟩ := verifyAdditiveExecList_complete (q := ⟨4, [1, 2], [2, 2], 5⟩)
    (inputFits_four_pair (by omega) (by omega)) le_rfl incHeadListProg_executesList le_rfl
  exact absurd (verifyAdditiveExecList_unique hok htrue) (by decide)

example : ∃ m ≤ 5, ExecutesList 4 incHeadListProg (.init [1, 2]) [2, 2] m := by
  obtain ⟨_, _, hok⟩ := verifyAdditiveExecList_complete (q := ⟨4, [1, 2], [2, 2], 5⟩)
    (inputFits_four_pair (by omega) (by omega)) le_rfl incHeadListProg_executesList le_rfl
  exact verifyAdditiveExecList_sound hok

example :
    prefilterFrames 1 1 [true, true, false] = true ∧
      prefilterFrames 1 1 [true, true] = false ∧
      prefilterFrames 1 1 [false, false] = false ∧
      prefilterFrames 1 1 [true, true, true, false, false] = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `startsTrueLang` is decided in constant additive word-RAM time by `startsTrueProg`. -/
theorem startsTrueLang_mem_RAMTIME_const_one :
    startsTrueLang ∈
      RAMTIME .additive (Function.Embedding.refl (List Bool)) (fun _ => 1) := by
  refine ⟨3, 1, Nat.zero_lt_one, 2, startsTrueProg, fun a w hw _ => ?_,
    fun a => InputFits.exists_width _ _⟩
  have h1 : Fits w 1 := fits_one (by
    have hlog : 1 ≤ w := le_trans (by simp [logWidth]) hw
    omega)
  rcases a with _ | ⟨b, bs⟩
  · exact ⟨0, 3, startsTrueProg_executes_nil, (by decide : 3 ≤ 6), by decide,
      by simp [startsTrueLang]⟩
  · cases b
    · exact ⟨0, 6, startsTrueProg_executes_false h1 bs, le_rfl, by decide,
        by simp [startsTrueLang]⟩
    · exact ⟨1, 6, startsTrueProg_executes_true h1 bs, le_rfl, le_rfl,
        by simp [startsTrueLang]⟩

example :
    startsTrueLang.Nonempty ∧ startsTrueLangᶜ.Nonempty ∧
      ∃ d, startsTrueLang ∈
          NTIME (Function.Embedding.refl (List Bool))
            (fun n => (n + 1 + 1) * (Nat.size (n + 1 + 1) + 1) ^ d) ∧
        startsTrueLangᶜ ∈
          NTIME (Function.Embedding.refl (List Bool))
            (fun n => (n + 1 + 1) * (Nat.size (n + 1 + 1) + 1) ^ d) :=
  ⟨⟨[true], mem_startsTrueLang_true⟩, ⟨[false], mem_startsTrueLang_compl_false⟩,
    mem_NTIME_inter_coNTIME_of_mem_RAMTIME_additive (timeConstructible_const 1)
      startsTrueLang_mem_RAMTIME_const_one⟩

end CslibFrontierTests.Computability.WordRAM.NondetTuring
