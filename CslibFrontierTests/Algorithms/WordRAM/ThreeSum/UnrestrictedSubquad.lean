/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Tests for `CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad`

Non-vacuity admissibility and output instantiation checks for
`chanDomZeroTriangleProgram_decidesInTime` and `unrestrictedConv3SumProgram_decidesInTime` on
200-bit superpolynomial signed weights, all-zeros instances (note `chanSlabSize t = 1` for all
`t < 2 ^ 24 - 2`, so `t = 2` exercises the `d = 1` regime rather than the `d ≥ 2`
dominance/permutation tie-flood branch), and positive/odd no-instances, together with explicit
`chanSlabSize` threshold witnesses at `t = 2`, `2 ^ 24 - 3`, and `2 ^ 24 - 2`.
-/

public section

namespace CslibFrontierTests.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

open Cslib.WordRAM
open Cslib.Algorithms.ExactTriangle (HasZeroTriangle)
open Cslib.Algorithms.ThreeSum (Convolution)
open Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

/-- A 2×2 Zero-Weight Triangle instance with 200-bit superpolynomial signed weights. -/
@[expose] def bigZeroTriYes : ZeroTriangleInstance where
  t := 2
  wAB := fun i j => if i.val = 0 ∧ j.val = 1 then (2 ^ 200 : ℤ) else 7
  wBC := fun j k => if j.val = 1 ∧ k.val = 0 then (3 : ℤ) else 11
  wAC := fun i k => if i.val = 0 ∧ k.val = 0 then -((2 ^ 200 : ℤ) + 3) else 13

/-- `bigZeroTriYes` is admissible at `W = 210` and certified by
`chanDomZeroTriangleProgram_decidesInTime`. -/
theorem chanDomZeroTriangle_accepts_big200bit :
    chanDomZeroTriangleProgram.Answers 210 bigZeroTriYes.encode True
      (chanDomZeroTriangleSteps 2 + 1) := by
  have hadm : bigZeroTriYes.Admissible 210 := by
    refine ⟨by decide, fun a b => ?_⟩
    fin_cases a <;> fin_cases b <;> simp [bigZeroTriYes]
  have hyes : HasZeroTriangle bigZeroTriYes.wAB bigZeroTriYes.wBC bigZeroTriYes.wAC :=
    ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, by simp [bigZeroTriYes]⟩
  have h := chanDomZeroTriangleProgram_decidesInTime bigZeroTriYes 210 hadm
    (ZeroTriangleInstance.inputFits_of_admissible hadm)
  simpa only [WordSizeDependentProgram.const, Set.mem_ofPred_eq, eq_true hyes,
    show bigZeroTriYes.t = 2 from rfl] using h

/-- All-zeros 2×2 Zero-Weight Triangle instance (`chanSlabSize 2 = 1`, `d = 1` regime). -/
@[expose] def allZeroTri : ZeroTriangleInstance :=
  ⟨2, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩

/-- `chanDomZeroTriangleProgram_decidesInTime` certifies acceptance of `allZeroTri` at `W = 16`. -/
theorem chanDomZeroTriangle_accepts_allZeros :
    chanDomZeroTriangleProgram.Answers 16 allZeroTri.encode True
      (chanDomZeroTriangleSteps 2 + 1) := by
  have hadm : allZeroTri.Admissible 16 := ⟨by decide, fun _ _ => by simp [allZeroTri]⟩
  have hyes : HasZeroTriangle allZeroTri.wAB allZeroTri.wBC allZeroTri.wAC :=
    ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, by simp [allZeroTri]⟩
  have h := chanDomZeroTriangleProgram_decidesInTime allZeroTri 16 hadm
    (ZeroTriangleInstance.inputFits_of_admissible hadm)
  simpa only [WordSizeDependentProgram.const, Set.mem_ofPred_eq, eq_true hyes,
    show allZeroTri.t = 2 from rfl] using h

/-- All-positive 2×2 Zero-Weight Triangle no-instance (every triangle has weight `3 ≠ 0`). -/
@[expose] def posZeroTriNo : ZeroTriangleInstance :=
  ⟨2, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1⟩

/-- `chanDomZeroTriangleProgram_decidesInTime` certifies rejection of `posZeroTriNo` at `W = 16`. -/
theorem chanDomZeroTriangle_rejects_pos :
    chanDomZeroTriangleProgram.Answers 16 posZeroTriNo.encode False
      (chanDomZeroTriangleSteps 2 + 1) := by
  have hadm : posZeroTriNo.Admissible 16 := ⟨by decide, fun _ _ => by simp [posZeroTriNo]⟩
  have hno : ¬HasZeroTriangle posZeroTriNo.wAB posZeroTriNo.wBC posZeroTriNo.wAC := by
    rintro ⟨_, _, _, hsum⟩
    simp [posZeroTriNo] at hsum
  have h := chanDomZeroTriangleProgram_decidesInTime posZeroTriNo 16 hadm
    (ZeroTriangleInstance.inputFits_of_admissible hadm)
  simpa only [WordSizeDependentProgram.const, Set.mem_ofPred_eq, eq_false hno,
    show posZeroTriNo.t = 2 from rfl] using h

/-- A 200-bit signed Convolution-3SUM yes-instance (`x[1] + x[2] = x[3]`). -/
@[expose] def bigConvYes : List ℤ := [1, (2 ^ 200 : ℤ), 5, (2 ^ 200 : ℤ) + 5]

/-- `unrestrictedConv3SumProgram_decidesInTime` certifies acceptance of `bigConvYes` at `W = 210`.
-/
theorem unrestrictedConv3Sum_accepts_big200bit :
    unrestrictedConv3SumProgram.Answers 210 (bigConvYes.map Signed.encode) True
      (unrestrictedConv3SumSteps 4 + 1) := by
  have hadm : conv3SumAdmissible bigConvYes 210 := by
    refine ⟨by decide, fun z hz => ?_⟩
    simp only [bigConvYes, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> decide
  have hyes : Convolution 4 (fun i => bigConvYes.getD i 0) :=
    ⟨1, 2, by decide, by simp [bigConvYes]⟩
  have h := unrestrictedConv3SumProgram_decidesInTime bigConvYes 210 hadm
    (inputFits_of_conv3SumAdmissible hadm)
  simpa only [WordSizeDependentProgram.const, Set.mem_ofPred_eq,
    show bigConvYes.length = 4 from rfl, eq_true hyes] using h

/-- A Convolution-3SUM no-instance (all odd entries: odd + odd ≠ odd). -/
@[expose] def oddConvNo : List ℤ := [1, 3, 5, 7]

/-- `unrestrictedConv3SumProgram_decidesInTime` certifies rejection of `oddConvNo` at `W = 24`. -/
theorem unrestrictedConv3Sum_rejects_odd :
    unrestrictedConv3SumProgram.Answers 24 (oddConvNo.map Signed.encode) False
      (unrestrictedConv3SumSteps 4 + 1) := by
  have hadm : conv3SumAdmissible oddConvNo 24 := by
    refine ⟨by decide, fun z hz => ?_⟩
    simp only [oddConvNo, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> decide
  have hno : ¬Convolution 4 (fun i => oddConvNo.getD i 0) := by
    rintro ⟨i, j, hij, hsum⟩
    have hi4 : i < 4 := by omega
    have hj4 : j < 4 := by omega
    interval_cases i <;> interval_cases j <;> simp [oddConvNo] at hij hsum
  have h := unrestrictedConv3SumProgram_decidesInTime oddConvNo 24 hadm
    (inputFits_of_conv3SumAdmissible hadm)
  simpa only [WordSizeDependentProgram.const, Set.mem_ofPred_eq,
    show oddConvNo.length = 4 from rfl, eq_false hno] using h

/-- Concrete threshold values of `chanSlabSize`: `chanSlabSize t = 1` for `t = 2` and
`t = 2 ^ 24 - 3`, jumping to `chanSlabSize (2 ^ 24 - 2) = 2` at `t + 2 = 2 ^ 24`. -/
theorem chanSlabSize_threshold_witness :
    chanSlabSize 2 = 1 ∧ chanSlabSize (2 ^ 24 - 3) = 1 ∧ chanSlabSize (2 ^ 24 - 2) = 2 := by
  have h23 : Nat.log 2 (2 ^ 24 - 3 + 2) = 23 := by
    have heq : 2 ^ 24 - 3 + 2 = 2 ^ 24 - 1 := by omega
    rw [heq, Nat.log_eq_iff (by decide)]
    refine ⟨?_, Nat.sub_lt (Nat.two_pow_pos 24) Nat.one_pos⟩
    rw [Nat.pow_succ]
    have hpos := Nat.two_pow_pos 23
    omega
  have h24 : Nat.log 2 (2 ^ 24 - 2 + 2) = 24 := by
    have heq : 2 ^ 24 - 2 + 2 = 2 ^ 24 := by omega
    rw [heq, Nat.log_pow Nat.one_lt_two]
  refine ⟨by unfold chanSlabSize; decide, ?_, ?_⟩
  · unfold chanSlabSize
    rw [h23]
    decide
  · unfold chanSlabSize
    rw [h24]
    decide

/-- `exec_scanMaxMagCode` requires full-word `Fits` on every loaded entry `x.mem (b + i)`:
at `w = 3`, scanning `[5]` (`Signed.encode (-2)`) succeeds with `maxR = 2`, whereas at `w = 2`
the halved bound `Fits 2 (5 / 2)` holds while the loaded word `5` violates `Fits 2 5`. -/
theorem scanMaxMagCode_fullWord_fit_boundary :
    (∃ y, ExecWithin 3 (scanMaxMagCode (r := 7) 0 1 2 3 4 5 6)
        ⟨fun i => if i = 1 then 1 else 0, fun a => if a = 0 then 5 else 0⟩ y 16 ∧
      y.regs 3 = 2) ∧
    (Fits 2 (0 + 1 + 2) ∧ Fits 2 (5 / 2) ∧ ¬Fits 2 5) := by
  let x : Data 7 := ⟨fun i => if i = 1 then 1 else 0, fun a => if a = 0 then 5 else 0⟩
  obtain ⟨y, he, hmax, -, -⟩ := exec_scanMaxMagCode (w := 3) (b := 0) (N := 1)
    (base := (0 : Fin 7)) (len := 1) (idx := 2) (maxR := 3) (cur := 4) (two := 5) (one := 6)
    (by decide) x rfl rfl (by decide) (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      decide)
  refine ⟨⟨y, he, ?_⟩, by decide⟩
  simpa [x, prefixMax] using hmax

end CslibFrontierTests.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad
