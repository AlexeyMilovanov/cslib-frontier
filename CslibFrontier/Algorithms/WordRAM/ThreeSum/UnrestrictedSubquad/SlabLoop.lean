/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.BaseCaseBSearch
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.CoordSort
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.DomDfsCode
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.DomDfsInvariant
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Preliminaries
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Primitives
public import CslibFrontier.Computability.WordRAM.ListArray
public import CslibFrontier.Computability.WordRAM.Structured

import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.DomDfsStep
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Per-Slab Permutation Loop and Naive Slab-1 Fallback for `[Chan2008]` Zero-Weight Triangle

This module verifies one complete middle-vertex slab iteration `chanDomSlabStepCode` of the
`[Chan2008]` unrestricted Zero-Weight Triangle solver:

* When the current slab width is `ds = 1`, it executes the direct `O(t^2)` fallback
  `chanDomSlab1Code` scanning all `(a, c)` pairs for the single middle vertex `b0`.
* When `ds ≥ 2`, it computes `ds!` (`computeFactCode`) and iterates over all `pIdx < ds!`
  (`chanDomSlabPermLoopCode`): decoding the permutation `π = fyDecode ds pIdx`, preparing and
  sorting the initial `2 * t` red/blue points on coordinate `0` (`chanDomSlabPermPrepCode`),
  pushing the root frame, and running `domDfsLoopCode`.
* Summing the base-case work across all `ds!` permutations uses the unique-permutation partition
  (`sum_card_domFramePairs_fyDecode`) to bound total base-case probes by `t^2`, yielding the
  per-slab cost `chanSlabStepBound t d = O(t^2 log d)`.

## Main definitions

* `chanSlabFootprint`: contiguous workspace footprint (`2 * d + 6 * t + d * (2 * t) + 3 * d * t`
  words starting at `work`) used during slab processing.
* `chanSlabStepBound`: per-slab instruction bound `t^2 (40 (⌊log₂ d⌋ + 1) + 1600) + 600 t + 600`.
* `ChanSlabRegs`: invariant structure bundling the 12 read-only slab-level registers.
* `chanDomSlabStepCode`: Word-RAM code processing one slab `[b0, b0 + min d (t - b0))` and
  advancing `zB0`.

## Main results

* `chanSlabSize_le_clog_add_one`: upper bound `chanSlabSize t ≤ ⌈log₂ (2 * t)⌉ + 1`.
* `not_readsWidth_chanDomSlabStepCode`, `isRandFree_chanDomSlabStepCode`: width-independence and
  determinism of `chanDomSlabStepCode`.
* `exec_chanDomSlabStep`: correctness, `chanSlabStepBound` time bound, and footprint/register
  preservation for a single slab iteration.

## Implementation notes

Named invariant structures (`Slab1InnerInv`, `Slab1OuterInv`, `PermLoopInv`, `FactLoopInv`) and
named step-bound definitions (`chanSlabFootprint`, `chanPermStepBound`, `chanSlabStepBound`)
replace nested tuple projections and repeated `let`-bindings across slab-loop specifications.
`not_readsWidth_chanDomSlabStepCode` and `isRandFree_chanDomSlabStepCode` compose directly from
the leaf subroutine lemmas without unfolding `MergeSort` or `domDfsLoopCode`.

## References

* [T. M. Chan, *All-Pairs Shortest Paths with Real Weights in O(n³ / log n) Time*][Chan2008]
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

open Cslib.WordRAM
open ChanDomReg

attribute [local wram_arith]
  chanKeyBase chanSortPermBase chanTmpPtsBase chanLevelBase chanStackBase

/-! ## Slab-Level Footprint, Step Bounds, and Read-Only Registers -/

/-- Workspace footprint modified during slab processing (`2 * d + 6 * t + d * (2 * t) + 3 * d * t`
words starting at `work`). -/
abbrev chanSlabFootprint (work d t : ℕ) : Finset ℕ :=
  (Block.mk work (2 * d + 6 * t + d * (2 * t) + 3 * d * t)).footprint

/-- Non-base-case per-permutation instruction budget for slab width `ds` and graph size `t`. -/
private abbrev chanPermStepBound (t ds : ℕ) : ℕ :=
  20 * ds + 10 + (10 * t + 12) +
    (90 * (2 * t) * (Nat.log 2 (2 * t) + 1) + 47 * (2 * t) + 56) + 17 +
    (90 * (Nat.log 2 (2 * t) + 1) + 150) * (2 * t) *
      domPot (ds - 1) (Nat.clog 2 (2 * t)) + 20

/-- Per-slab instruction bound for slab size `d` and graph size `t`. -/
abbrev chanSlabStepBound (t d : ℕ) : ℕ :=
  t * t * (40 * (Nat.log 2 d + 1) + 1600) + 600 * t + 600

/-- Read-only register bundle preserved across every slab iteration. -/
structure ChanSlabRegs (t bAB bBC bAC M work d : ℕ) (s : Data 44) : Prop where
  /-- Graph size `t`. -/
  rT : s.regs zT = t
  /-- Base address of matrix `wAB`. -/
  rAB : s.regs zBaseAB = bAB
  /-- Base address of matrix `wBC`. -/
  rBC : s.regs zBaseBC = bBC
  /-- Base address of matrix `wAC`. -/
  rAC : s.regs zBaseAC = bAC
  /-- Entry magnitude bound `M`. -/
  rM : s.regs zM = M
  /-- Workspace base address `work`. -/
  rWork : s.regs zWork = work
  /-- Slab size `d = chanSlabSize t`. -/
  rD : s.regs zD = d
  /-- Constant `0`. -/
  rZero : s.regs zZero = 0
  /-- Constant `1`. -/
  rOne : s.regs zOne = 1
  /-- Constant `2`. -/
  rTwo : s.regs zTwo = 2
  /-- Precomputed `2 * M`. -/
  rTwoM : s.regs zTwoM = 2 * M
  /-- Precomputed `3 * M`. -/
  rThreeM : s.regs zThreeM = 3 * M

/-- Transport `ChanSlabRegs` across any state agreement on registers `< 13` other than `zAns`. -/
private theorem ChanSlabRegs.of_regs_lt13 {t bAB bBC bAC M work d : ℕ} {s u : Data 44}
    (hs : ChanSlabRegs t bAB bBC bAC M work d s)
    (heq : ∀ i : Fin 44, i.val < 13 → i ≠ zAns → u.regs i = s.regs i) :
    ChanSlabRegs t bAB bBC bAC M work d u :=
  ⟨(heq zT (by decide) (by decide)).trans hs.rT,
   (heq zBaseAB (by decide) (by decide)).trans hs.rAB,
   (heq zBaseBC (by decide) (by decide)).trans hs.rBC,
   (heq zBaseAC (by decide) (by decide)).trans hs.rAC,
   (heq zM (by decide) (by decide)).trans hs.rM,
   (heq zWork (by decide) (by decide)).trans hs.rWork,
   (heq zD (by decide) (by decide)).trans hs.rD,
   (heq zZero (by decide) (by decide)).trans hs.rZero,
   (heq zOne (by decide) (by decide)).trans hs.rOne,
   (heq zTwo (by decide) (by decide)).trans hs.rTwo,
   (heq zTwoM (by decide) (by decide)).trans hs.rTwoM,
   (heq zThreeM (by decide) (by decide)).trans hs.rThreeM⟩

/-! ## Slab-1 Fallback and Slab-Loop Code -/

private def chanDomSlab1CellCode : Code .standard 44 := ram[
  zS0 ← zI * zT; zS0 ← zS0 + zB0; zS0 ← zBaseAB + zS0; zS0 ← *zS0;
  ⟪decodeShiftCode zS0 zS1 zS2 zS3 zZero zTwo zM⟫;
  zS0 ← zB0 * zT; zS0 ← zS0 + zJ; zS0 ← zBaseBC + zS0; zS0 ← *zS0;
  ⟪decodeShiftCode zS0 zS4 zS2 zS3 zZero zTwo zM⟫;
  zS1 ← zS1 + zS4;
  zS0 ← zI * zT; zS0 ← zS0 + zJ; zS0 ← zBaseAC + zS0; zS0 ← *zS0;
  ⟪decodeShiftCode zS0 zS4 zS2 zS3 zZero zTwo zM⟫;
  zS1 ← zS1 + zS4;
  if zS1 = zThreeM then [ zAns ← zOne ] else [ zS0 ← zS0 ] ]

private def chanDomSlab1InnerCode : Code .standard 44 := ram[
  while zJ < zT do [
    ⟪chanDomSlab1CellCode⟫;
    zJ ← zJ + zOne ] ]

private def chanDomSlab1Code : Code .standard 44 := ram[
  zI ← #0;
  while zI < zT do [
    zJ ← #0;
    ⟪chanDomSlab1InnerCode⟫;
    zI ← zI + zOne ] ]

private def computeFactCode : Code .standard 44 := ram[
  zFact ← #1; zI ← #1;
  while zI < zDs do [ zI ← zI + zOne; zFact ← zFact * zI ];
  zMCoord ← zDs - zOne; zPIdx ← #0 ]

private def chanDomSlabPermPrepCode : Code .standard 44 := ram[
  ⟪fyDecodeCode⟫;
  zS0 ← zD + zD; zS1 ← zT + zT; zK ← zS1;
  zS2 ← zWork + zS0; zS2 ← zS2 + zS1; zS2 ← zS2 + zS1;
  ⟪fillRangeLoop zS2 zK zI zOne zS3⟫;
  zCoord ← #0;
  ⟪buildCoordKeysAndSortCode⟫ ]

private def chanDomSlabPermStepCode : Code .standard 44 := ram[
  ⟪chanDomSlabPermPrepCode⟫;
  zSp ← #0;
  ⟪domDfsPushCode zZero zZero zK⟫;
  ⟪domDfsLoopCode⟫;
  zPIdx ← zPIdx + zOne ]

private def chanDomSlabPermLoopCode : Code .standard 44 := ram[
  while zPIdx < zFact do [ ⟪chanDomSlabPermStepCode⟫ ] ]

/-- Word-RAM subroutine processing one middle-vertex slab `[zB0, zB0 + min zD (zT - zB0))` and
advancing `zB0` to the start of the next slab. -/
def chanDomSlabStepCode : Code .standard 44 := ram[
  zDs ← zT - zB0;
  if zD < zDs then [ zDs ← zD ] else [ zS0 ← zS0 ];
  if zDs = zOne then [ ⟪chanDomSlab1Code⟫ ] else [
    ⟪computeFactCode⟫;
    ⟪chanDomSlabPermLoopCode⟫ ];
  zB0 ← zB0 + zDs ]

/-- `chanDomSlabStepCode` never reads word width. -/
theorem not_readsWidth_chanDomSlabStepCode : ¬chanDomSlabStepCode.ReadsWidth := by
  have h1 : ¬chanDomSlab1Code.ReadsWidth := by
    simp only [chanDomSlab1Code, chanDomSlab1InnerCode, chanDomSlab1CellCode, Code.ReadsWidth,
      not_readsWidth_decodeShiftCode, false_or]
    decide
  have hfact : ¬computeFactCode.ReadsWidth := by decide
  have hprep : ¬chanDomSlabPermPrepCode.ReadsWidth := by
    simp only [chanDomSlabPermPrepCode, Code.ReadsWidth, not_readsWidth_fyDecodeCode,
      not_readsWidth_fillRangeLoop, not_readsWidth_buildCoordKeysAndSortCode, false_or, or_false]
    decide
  have hloop : ¬chanDomSlabPermLoopCode.ReadsWidth := by
    simp only [chanDomSlabPermLoopCode, chanDomSlabPermStepCode, Code.ReadsWidth, hprep,
      not_readsWidth_domDfsPushCode, not_readsWidth_domDfsLoopCode, false_or]
    decide
  simp only [chanDomSlabStepCode, Code.ReadsWidth, h1, hfact, hloop, false_or]
  decide

/-- `chanDomSlabStepCode` is randomness-free. -/
theorem isRandFree_chanDomSlabStepCode : chanDomSlabStepCode.IsRandFree := by
  have h1 : chanDomSlab1Code.IsRandFree := by
    simp only [chanDomSlab1Code, chanDomSlab1InnerCode, chanDomSlab1CellCode, Code.IsRandFree,
      isRandFree_decodeShiftCode, and_true]
  have hfact : computeFactCode.IsRandFree := by decide
  have hprep : chanDomSlabPermPrepCode.IsRandFree := by
    simp only [chanDomSlabPermPrepCode, Code.IsRandFree, isRandFree_fyDecodeCode,
      isRandFree_fillRangeLoop, isRandFree_buildCoordKeysAndSortCode, and_true]
  have hloop : chanDomSlabPermLoopCode.IsRandFree := by
    simp only [chanDomSlabPermLoopCode, chanDomSlabPermStepCode, Code.IsRandFree, hprep,
      isRandFree_domDfsPushCode, isRandFree_domDfsLoopCode, true_and]
  simp only [chanDomSlabStepCode, Code.IsRandFree, h1, hfact, hloop, and_true]

/-! ## Slab-1 Direct Fallback Verification -/

private theorem exec_chanDomSlab1Cell {w bAB bBC bAC M : ℕ} {I : ZeroTriangleInstance}
    {a b c : Fin I.t} (u : Data 44) (hmat : MatrixMem I bAB bBC bAC M u.mem)
    (hT : u.regs zT = I.t) (hAB : u.regs zBaseAB = bAB) (hBC : u.regs zBaseBC = bBC)
    (hAC : u.regs zBaseAC = bAC) (hM : u.regs zM = M) (h3M : u.regs zThreeM = 3 * M)
    (hB0 : u.regs zB0 = b.val) (h0 : u.regs zZero = 0) (h1 : u.regs zOne = 1) (h2 : u.regs zTwo = 2)
    (hI : u.regs zI = a.val) (hJ : u.regs zJ = c.val) (hans : u.regs zAns ≤ 1)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (max (max bAB bBC) bAC + I.t * I.t + I.t + 2)) :
    ∃ v, ExecWithin w chanDomSlab1CellCode u v 41 ∧
      v.mem = u.mem ∧ v.regs zAns ≤ 1 ∧
      (v.regs zAns = 1 ↔ u.regs zAns = 1 ∨ I.wAB a b + I.wBC b c + I.wAC a c = 0) ∧
      ∀ r : Fin 44, r.val < 26 → r ≠ zAns → v.regs r = u.regs r := by
  have hfit2M : Fits w (2 * M) := by fits
  have h1ab := List.mul_add_lt_sq a.isLt b.isLt
  have h2bc := List.mul_add_lt_sq b.isLt c.isLt
  have h3ac := List.mul_add_lt_sq a.isLt c.isLt
  have hs_ab := shiftSigned_le_two_mul (hmat.boundAB a b)
  have hs_bc := shiftSigned_le_two_mul (hmat.boundBC b c)
  have hs_ac := shiftSigned_le_two_mul (hmat.boundAC a c)
  have hsum_iff := shiftSigned_sum_three_iff (hmat.boundAB a b) (hmat.boundBC b c)
    (hmat.boundAC a c)
  refine WP.exists_execWithin ?_
  unfold chanDomSlab1CellCode
  -- Phase 1: decode `wAB a b`.
  wram_exec (disch := first | assumption | fits | omega) [hI, hT, hB0, hAB, hmat.ab a b]
  refine WP.of_spec (exec_decodeShiftCode (M := M) (z := I.wAB a b) (by decide) _ (by wram_simp)
    (hmat.boundAB a b) (by wram_simp [h0]) (by wram_simp [h2]) (by wram_simp [hM]) hfit2M) ?_
  rintro v₁ ⟨hv1_sh, hv1_m, hv1_p⟩
  have hv1_r (q : Fin 44) (hq : q.val < 26) : v₁.regs q = u.regs q := by
    have h := hv1_p q (ne_of_lt_26_le hq (by decide)) (ne_of_lt_26_le hq (by decide))
      (ne_of_lt_26_le hq (by decide))
    simpa only [Data.set_regs,
      Function.update_of_ne (ne_of_lt_26_le hq (by decide : 26 ≤ zS0.val))] using h
  -- Phase 2: decode `wBC b c` and accumulate.
  wram_exec (disch := first | assumption | fits | omega)
    [(hv1_r zB0 (by decide)).trans hB0, (hv1_r zT (by decide)).trans hT,
     (hv1_r zJ (by decide)).trans hJ, (hv1_r zBaseBC (by decide)).trans hBC,
     hv1_m.symm ▸ hmat.bc b c]
  refine WP.of_spec (exec_decodeShiftCode (M := M) (z := I.wBC b c) (by decide) _ (by wram_simp)
    (hmat.boundBC b c) (by wram_simp [hv1_r zZero (by decide), h0])
    (by wram_simp [hv1_r zTwo (by decide), h2]) (by wram_simp [hv1_r zM (by decide), hM]) hfit2M) ?_
  rintro v₂ ⟨hv2_sh, hv2_m, hv2_p⟩
  have hv2_r (q : Fin 44) (hq : q.val < 26) : v₂.regs q = u.regs q := by
    have h := hv2_p q (ne_of_lt_26_le hq (by decide)) (ne_of_lt_26_le hq (by decide))
      (ne_of_lt_26_le hq (by decide))
    simp only [Data.set_regs,
      Function.update_of_ne (ne_of_lt_26_le hq (by decide : 26 ≤ zS0.val))] at h
    exact h.trans (hv1_r q hq)
  have hv2_s1 : v₂.regs zS1 = shiftSigned M (I.wAB a b) := by
    have h := hv2_p zS1 (by decide) (by decide) (by decide)
    wram_simp [hv1_sh] at h
    exact h
  -- Phase 3: decode `wAC a c`, sum all three shifted weights, and test equality with `3 * M`.
  wram_exec (disch := first | assumption | fits | omega)
    [hv2_s1, hv2_sh, (hv2_r zI (by decide)).trans hI, (hv2_r zT (by decide)).trans hT,
     (hv2_r zJ (by decide)).trans hJ, (hv2_r zBaseAC (by decide)).trans hAC,
     (hv2_m.trans hv1_m).symm ▸ hmat.ac a c]
  refine WP.of_spec (exec_decodeShiftCode (M := M) (z := I.wAC a c) (by decide) _ (by wram_simp)
    (hmat.boundAC a c) (by wram_simp [hv2_r zZero (by decide), h0])
    (by wram_simp [hv2_r zTwo (by decide), h2]) (by wram_simp [hv2_r zM (by decide), hM]) hfit2M) ?_
  rintro v₃ ⟨hv3_sh, hv3_m, hv3_p⟩
  have hv3_r (q : Fin 44) (hq : q.val < 26) : v₃.regs q = u.regs q := by
    have h := hv3_p q (ne_of_lt_26_le hq (by decide)) (ne_of_lt_26_le hq (by decide))
      (ne_of_lt_26_le hq (by decide))
    simp only [Data.set_regs,
      Function.update_of_ne (ne_of_lt_26_le hq (by decide : 26 ≤ zS0.val)),
      Function.update_of_ne (ne_of_lt_26_le hq (by decide : 26 ≤ zS1.val))] at h
    exact h.trans (hv2_r q hq)
  have hv3_s1 : v₃.regs zS1 = shiftSigned M (I.wAB a b) + shiftSigned M (I.wBC b c) := by
    have h := hv3_p zS1 (by decide) (by decide) (by decide)
    wram_simp at h
    exact h
  have hmem3 : v₃.mem = u.mem := hv3_m.trans (hv2_m.trans hv1_m)
  by_cases hhit : shiftSigned M (I.wAB a b) + shiftSigned M (I.wBC b c) +
      shiftSigned M (I.wAC a c) = 3 * M
  · wram_exec (disch := first | assumption | fits | omega)
      [hv3_s1, hv3_sh, (hv3_r zThreeM (by decide)).trans h3M, hhit,
       (hv3_r zOne (by decide)).trans h1]
    refine ⟨hmem3, by wram_simp, ?_, fun r hr hneA => by
      simp only [Data.set_regs, Function.update_of_ne hneA,
        Function.update_of_ne (ne_of_lt_26_le hr (by decide : 26 ≤ zS1.val))]
      exact hv3_r r hr⟩
    wram_simp
    exact ⟨fun _ => Or.inr (hsum_iff.mp hhit), fun _ => trivial⟩
  · wram_exec (disch := first | assumption | fits | omega)
      [hv3_s1, hv3_sh, (hv3_r zThreeM (by decide)).trans h3M, hhit]
    exact ⟨hmem3, by wram_simp [hv3_r zAns (by decide), hans],
      by
        wram_simp [hv3_r zAns (by decide)]
        exact ⟨Or.inl, fun h => h.elim id fun h0 => absurd (hsum_iff.mpr h0) hhit⟩,
      fun r hr _ => by
        simp only [Data.set_regs,
          Function.update_of_ne (ne_of_lt_26_le hr (by decide : 26 ≤ zS0.val)),
          Function.update_of_ne (ne_of_lt_26_le hr (by decide : 26 ≤ zS1.val))]
        exact hv3_r r hr⟩

private structure Slab1InnerKeep (r : Fin 44) : Prop where
  lt26 : r.val < 26
  neAns : r ≠ zAns
  neJ : r ≠ zJ

private structure Slab1InnerInv (I : ZeroTriangleInstance) (a b : Fin I.t) (s : Data 44)
    (jj : ℕ) (u : Data 44) : Prop where
  mem : u.mem = s.mem
  regs : ∀ r, Slab1InnerKeep r → u.regs r = s.regs r
  ansLe : u.regs zAns ≤ 1
  ansIff : u.regs zAns = 1 ↔ s.regs zAns = 1 ∨
    ∃ c : Fin I.t, c.val < jj ∧ I.wAB a b + I.wBC b c + I.wAC a c = 0

private theorem exec_chanDomSlab1Inner {w bAB bBC bAC M b0 : ℕ} {I : ZeroTriangleInstance}
    {a : Fin I.t} (s : Data 44) (hmat : MatrixMem I bAB bBC bAC M s.mem) (hb0 : b0 < I.t)
    (hT : s.regs zT = I.t) (hAB : s.regs zBaseAB = bAB) (hBC : s.regs zBaseBC = bBC)
    (hAC : s.regs zBaseAC = bAC) (hM : s.regs zM = M) (h3M : s.regs zThreeM = 3 * M)
    (hB0 : s.regs zB0 = b0) (h0 : s.regs zZero = 0) (h1 : s.regs zOne = 1) (h2 : s.regs zTwo = 2)
    (hI : s.regs zI = a.val) (hJ : s.regs zJ = 0) (hans : s.regs zAns ≤ 1)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (max (max bAB bBC) bAC + I.t * I.t + I.t + 2)) :
    ∃ y, ExecWithin w chanDomSlab1InnerCode s y (44 * I.t + 2) ∧
      y.mem = s.mem ∧ y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ s.regs zAns = 1 ∨
        ∃ c : Fin I.t, I.wAB a ⟨b0, hb0⟩ + I.wBC ⟨b0, hb0⟩ c + I.wAC a c = 0) ∧
      ∀ r : Fin 44, r.val < 26 → r ≠ zAns → r ≠ zJ → y.regs r = s.regs r := by
  let b : Fin I.t := ⟨b0, hb0⟩
  let Pi := Slab1InnerInv I a b s
  obtain ⟨y, hy, hyInv, _⟩ := ExecWithin.loop_count (B := .standard) (w := w)
    (index := zJ) (limit := zT) (N := I.t) (T := 42)
    (body := ram[ ⟪chanDomSlab1CellCode⟫; zJ ← zJ + zOne ]) Pi
    (fun _ hu => (hu.regs zT ⟨by decide, by decide, by decide⟩).trans hT) (by
      intro u hu hltj
      set jj := u.regs zJ
      let c : Fin I.t := ⟨jj, hltj⟩
      let lu (r : Fin 44) {v} (hs : s.regs r = v) (h1' : r.val < 26 := by decide)
          (h2' : r ≠ zAns := by decide) (h3' : r ≠ zJ := by decide) :=
        (hu.regs r ⟨h1', h2', h3'⟩).trans hs
      refine WP.exists_execWithin ?_
      refine WP.seq (WP.of_spec (exec_chanDomSlab1Cell (a := a) (b := b) (c := c) u
        (hu.mem ▸ hmat) (lu zT hT) (lu zBaseAB hAB) (lu zBaseBC hBC) (lu zBaseAC hAC)
        (lu zM hM) (lu zThreeM h3M) (lu zB0 hB0) (lu zZero h0) (lu zOne h1) (lu zTwo h2)
        (lu zI hI) rfl hu.ansLe hfit_val hfit_addr) ?_)
      rintro v ⟨hvm, hvans, hviff, hvr⟩
      have hfit_j1 : Fits w (jj + 1) := by fits
      wram_exec [hvr zJ (by decide) (by decide), jj,
        (hvr zOne (by decide) (by decide)).trans (lu zOne h1), hfit_j1]
      refine ⟨⟨hvm.trans hu.mem, fun r hr => by
          simp only [Data.set_regs, Function.update_of_ne hr.neJ]
          exact (hvr r hr.lt26 hr.neAns).trans (hu.regs r hr),
        by wram_simp [hvans], ?_⟩, by
          wram_simp
          rfl⟩
      wram_simp [hviff, hu.ansIff]
      refine ⟨?_, ?_⟩
      · rintro ((h0 | ⟨c', hc', h0⟩) | h0)
        · exact Or.inl h0
        · exact Or.inr ⟨c', by omega, h0⟩
        · exact Or.inr ⟨c, by dsimp only [c]; omega, h0⟩
      · rintro (h0 | ⟨c', hc', h0⟩)
        · exact Or.inl (Or.inl h0)
        · by_cases hce : c'.val = jj
          · exact Or.inr ((show c' = c from Fin.ext hce) ▸ h0)
          · exact Or.inl (Or.inr ⟨c', by omega, h0⟩))
    (hJ ▸ Nat.zero_le I.t) ⟨rfl, fun _ _ => rfl, hans, by simp [hJ]⟩
  rw [hJ, Nat.sub_zero] at hy
  refine ⟨y, hy.mono (by omega), hyInv.mem, hyInv.ansLe, ?_,
    fun r hr hA hJ' => hyInv.regs r ⟨hr, hA, hJ'⟩⟩
  rw [hyInv.ansIff]
  exact or_congr_right ⟨fun ⟨c, _, h0⟩ => ⟨c, h0⟩, fun ⟨c, h0⟩ => ⟨c, c.isLt, h0⟩⟩

private structure Slab1OuterKeep (r : Fin 44) : Prop where
  lt26 : r.val < 26
  neAns : r ≠ zAns
  neI : r ≠ zI
  neJ : r ≠ zJ

private structure Slab1OuterInv (I : ZeroTriangleInstance) (b : Fin I.t) (x : Data 44)
    (ii : ℕ) (s : Data 44) : Prop where
  mem : s.mem = x.mem
  regs : ∀ r, Slab1OuterKeep r → s.regs r = x.regs r
  ansLe : s.regs zAns ≤ 1
  ansIff : s.regs zAns = 1 ↔ x.regs zAns = 1 ∨
    ∃ a : Fin I.t, a.val < ii ∧ ∃ c : Fin I.t, I.wAB a b + I.wBC b c + I.wAC a c = 0

private theorem exec_chanDomSlab1Code {w bAB bBC bAC M b0 : ℕ} {I : ZeroTriangleInstance}
    (x : Data 44) (hmat : MatrixMem I bAB bBC bAC M x.mem) (hb0 : b0 < I.t)
    (hT : x.regs zT = I.t) (hAB : x.regs zBaseAB = bAB) (hBC : x.regs zBaseBC = bBC)
    (hAC : x.regs zBaseAC = bAC) (hM : x.regs zM = M) (h3M : x.regs zThreeM = 3 * M)
    (hB0 : x.regs zB0 = b0) (h0 : x.regs zZero = 0) (h1 : x.regs zOne = 1) (h2 : x.regs zTwo = 2)
    (hans : x.regs zAns ≤ 1)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (max (max bAB bBC) bAC + I.t * I.t + I.t + 2)) :
    ∃ y, ExecWithin w chanDomSlab1Code x y (44 * I.t * I.t + 8 * I.t + 4) ∧
      y.mem = x.mem ∧ y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ x.regs zAns = 1 ∨
        ∃ a c : Fin I.t, I.wAB a ⟨b0, hb0⟩ + I.wBC ⟨b0, hb0⟩ c + I.wAC a c = 0) ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zAns → i ≠ zI → i ≠ zJ → y.regs i = x.regs i := by
  let b : Fin I.t := ⟨b0, hb0⟩
  let Po := Slab1OuterInv I b x
  have hrun : ∃ y, ExecWithin w chanDomSlab1Code x y (44 * I.t * I.t + 8 * I.t + 4) ∧
      Po I.t y := by
    refine WP.exists_execWithin ?_
    unfold chanDomSlab1Code
    wram_exec
    refine WP.of_spec (ExecWithin.loop_count (index := zI) (limit := zT) (N := I.t)
      (T := 44 * I.t + 6) Po
      (fun _ hs => (hs.regs zT ⟨by decide, by decide, by decide, by decide⟩).trans hT) (by
        intro s hs hlt
        set ii := s.regs zI
        let a : Fin I.t := ⟨ii, hlt⟩
        let ls (r : Fin 44) {v} (hx : x.regs r = v) (h1' : r.val < 26 := by decide)
            (h2' : r ≠ zAns := by decide) (h3' : r ≠ zI := by decide)
            (h4' : r ≠ zJ := by decide) :=
          (hs.regs r ⟨h1', h2', h3', h4'⟩).trans hx
        refine WP.exists_execWithin ?_
        wram_exec
        refine WP.of_spec (exec_chanDomSlab1Inner (a := a) _ (hs.mem ▸ hmat) hb0
          (by wram_simp [ls zT hT]) (by wram_simp [ls zBaseAB hAB])
          (by wram_simp [ls zBaseBC hBC]) (by wram_simp [ls zBaseAC hAC])
          (by wram_simp [ls zM hM]) (by wram_simp [ls zThreeM h3M])
          (by wram_simp [ls zB0 hB0]) (by wram_simp [ls zZero h0])
          (by wram_simp [ls zOne h1]) (by wram_simp [ls zTwo h2])
          (by wram_simp [a, ii]) (by wram_simp) (by wram_simp [hs.ansLe]) hfit_val hfit_addr) ?_
        rintro u₂ ⟨hu2m, hu2ans, hu2iff, hu2r⟩
        have hu2I : u₂.regs zI = ii := by
          rw [hu2r zI (by decide) (by decide) (by decide)]
          wram_simp [ii]
        have hu2o : u₂.regs zOne = 1 := by
          rw [hu2r zOne (by decide) (by decide) (by decide)]
          wram_simp [ls zOne h1]
        wram_exec (disch := first | assumption | fits | omega) [hu2I, hu2o]
        refine ⟨⟨hu2m.trans hs.mem, fun r hr => by
            simp only [Data.set_regs, Function.update_of_ne hr.neI]
            rw [hu2r r hr.lt26 hr.neAns hr.neJ]
            simp only [Data.set_regs, Function.update_of_ne hr.neJ]
            exact hs.regs r hr,
          by wram_simp [hu2ans], ?_⟩, by wram_simp⟩
        wram_simp [hu2iff, hs.ansIff]
        refine ⟨?_, ?_⟩
        · rintro ((h0 | ⟨a', ha', c', h0⟩) | ⟨c', h0⟩)
          · exact Or.inl h0
          · exact Or.inr ⟨a', by omega, c', h0⟩
          · exact Or.inr ⟨a, by dsimp only [a]; omega, c', h0⟩
        · rintro (h0 | ⟨a', ha', c', h0⟩)
          · exact Or.inl (Or.inl h0)
          · by_cases hae : a'.val = ii
            · exact Or.inr ⟨c', (show a' = a from Fin.ext hae) ▸ h0⟩
            · exact Or.inl (Or.inr ⟨a', by omega, c', h0⟩))
      (by
        wram_simp
        exact Nat.zero_le I.t)
      ⟨rfl, fun r hr => by simp only [Data.set_regs, Function.update_of_ne hr.neI],
       by wram_simp [hans], by
         wram_simp
         simp⟩) ?_
    rintro y ⟨hPy, _⟩
    refine ⟨?_, hPy⟩
    wram_simp
    have : I.t * (44 * I.t + 6 + 2) = 44 * I.t * I.t + 8 * I.t := by ring
    omega
  obtain ⟨y, he, hyInv⟩ := hrun
  refine ⟨y, he, hyInv.mem, hyInv.ansLe, ?_, fun i hi hA hI hJ => hyInv.regs i ⟨hi, hA, hI, hJ⟩⟩
  rw [hyInv.ansIff]
  exact or_congr_right ⟨fun ⟨a, _, c, h0⟩ => ⟨a, c, h0⟩, fun ⟨a, c, h0⟩ => ⟨a, a.isLt, c, h0⟩⟩

/-! ## Permutation Partition and Per-Slab Cost Bound -/

private theorem sum_card_domFramePairs_fyDecode (I : ZeroTriangleInstance) (b0 ds : ℕ) :
    ∑ j ∈ Finset.range ds.factorial,
      (domFramePairs I b0 ds (fyDecode ds j) (List.range (2 * I.t))).card = I.t * I.t := by
  have hmem_iff : ∀ j (p : Fin I.t × Fin I.t),
      p ∈ domFramePairs I b0 ds (fyDecode ds j) (List.range (2 * I.t)) ↔
        SlabPairMatches I b0 ds (fyDecode ds j) p.1 p.2 := fun j p => by
    simp only [domFramePairs, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_range]
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨by omega, by omega, h⟩⟩
  have hdisj : ∀ j₁ ∈ Finset.range ds.factorial, ∀ j₂ ∈ Finset.range ds.factorial, j₁ ≠ j₂ →
      Disjoint (domFramePairs I b0 ds (fyDecode ds j₁) (List.range (2 * I.t)))
        (domFramePairs I b0 ds (fyDecode ds j₂) (List.range (2 * I.t))) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [hmem_iff] at hp₁ hp₂
    obtain ⟨u, _, huniq⟩ := existsUnique_fyDecode_slabPermMatches ds
      (fun k => if hk : b0 + k < I.t then I.wAB p.1 ⟨b0 + k, hk⟩ + I.wBC ⟨b0 + k, hk⟩ p.2 else 0)
    have h1 := huniq j₁ ⟨Finset.mem_range.mp hj₁, hp₁⟩
    have h2 := huniq j₂ ⟨Finset.mem_range.mp hj₂, hp₂⟩
    exact hne (h1.trans h2.symm)
  rw [← Finset.card_biUnion hdisj]
  have huniv : (Finset.range ds.factorial).biUnion
      (fun j => domFramePairs I b0 ds (fyDecode ds j) (List.range (2 * I.t))) = Finset.univ := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true, hmem_iff]
    obtain ⟨j, ⟨hj, hm⟩, _⟩ := existsUnique_fyDecode_slabPermMatches ds
      (fun k => if hk : b0 + k < I.t then I.wAB p.1 ⟨b0 + k, hk⟩ + I.wBC ⟨b0 + k, hk⟩ p.2 else 0)
    exact ⟨j, hj, hm⟩
  rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- Upper bound `chanSlabSize t ≤ ⌈log₂ (2 * t)⌉ + 1`. -/
theorem chanSlabSize_le_clog_add_one (t : ℕ) :
    chanSlabSize t ≤ Nat.clog 2 (2 * t) + 1 := by
  unfold chanSlabSize
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · decide
  · set b := Nat.log 2 (t + 2)
    have hb_le : b ≤ Nat.clog 2 (2 * t) + 1 := by
      have h1 : t + 2 ≤ 2 ^ (Nat.clog 2 (2 * t) + 1) := by
        have := Nat.le_pow_clog Nat.one_lt_two (2 * t)
        rw [pow_succ]
        omega
      calc b = Nat.log 2 (t + 2) := rfl
        _ ≤ Nat.log 2 (2 ^ (Nat.clog 2 (2 * t) + 1)) := Nat.log_mono_right h1
        _ = Nat.clog 2 (2 * t) + 1 := Nat.log_pow Nat.one_lt_two _
    have hdiv : b / (3 * Nat.log 2 (b + 2)) ≤ b := Nat.div_le_self _ _
    dsimp only [b] at hb_le hdiv ⊢
    exact max_le (by omega) (hdiv.trans hb_le)

private theorem chanDomSlab_cost_le {t ds : ℕ} (ht : 1 ≤ t) (hds_ge2 : 2 ≤ ds)
    (hds_le : ds ≤ chanSlabSize t) :
    ds.factorial * chanPermStepBound t ds + (40 * (Nat.log 2 ds + 1) + 70) * (t * t) +
      4 * ds + 12 ≤ chanSlabStepBound t (chanSlabSize t) - 10 := by
  set d := chanSlabSize t
  set L := Nat.clog 2 (2 * t)
  set P := domPot (ds - 1) L
  have hd_ge2 : 2 ≤ d := le_trans hds_ge2 hds_le
  have hwork_le := chanSlabSize_work_le (t := t) hd_ge2
  have hlog_le : Nat.log 2 (2 * t) ≤ L := Nat.log_le_clog 2 (2 * t)
  have hd_le_L : ds - 1 ≤ L + 1 := (by omega : ds - 1 ≤ d).trans (chanSlabSize_le_clog_add_one t)
  have hpot_le : P + 1 ≤ (L + 2) ^ (ds - 1) * 2 ^ (ds - 1) :=
    domPot_add_one_le_chan hd_le_L le_rfl
  -- Phase 1: bound `ds! * ((L + 2) * (P + 1) * 2) ≤ t + 2` from `chanSlabSize_work_le`.
  have hprod_le : ds.factorial * ((L + 2) * (P + 1) * 2) ≤ t + 2 := by
    have h1 : (L + 2) * (P + 1) * 2 ≤ (L + 2) ^ ds * 2 ^ ds := by
      have h1a : (L + 2) * ((L + 2) ^ (ds - 1) * 2 ^ (ds - 1)) * 2 = (L + 2) ^ ds * 2 ^ ds := by
        have hds_eq : ds = (ds - 1) + 1 := by omega
        conv_rhs => rw [hds_eq, pow_succ, pow_succ]
        ring
      calc (L + 2) * (P + 1) * 2
          ≤ (L + 2) * ((L + 2) ^ (ds - 1) * 2 ^ (ds - 1)) * 2 :=
            Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left _ hpot_le)
        _ = (L + 2) ^ ds * 2 ^ ds := h1a
    have h2 : ds.factorial * ((L + 2) ^ ds * 2 ^ ds) ≤ d.factorial * (L + 2) ^ d * 2 ^ d := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.factorial_le hds_le)
        (Nat.pow_le_pow_right (by omega) hds_le)) (Nat.pow_le_pow_right (by omega) hds_le)
    exact (Nat.mul_le_mul_left _ h1).trans (h2.trans hwork_le)
  have hfact_le : ds.factorial ≤ t + 2 :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (L + 2) * (P + 1) * 2)).trans hprod_le
  have hds_prod_le : ds.factorial * ds ≤ t + 2 := by
    have h1 : ds ≤ (L + 2) * (P + 1) * 2 := by
      calc ds ≤ L + 2 := by omega
        _ ≤ (L + 2) * ((P + 1) * 2) := Nat.le_mul_of_pos_right _ (by omega)
        _ = (L + 2) * (P + 1) * 2 := by ring
    exact (Nat.mul_le_mul_left _ h1).trans hprod_le
  -- Phase 2: dominate `ds! * chanPermStepBound t ds` by `O(t^2)`.
  have hBperm_le : chanPermStepBound t ds ≤ 300 * t * ((L + 2) * (P + 1) * 2) + 20 * ds + 120 := by
    have h1 : 90 * (2 * t) * (Nat.log 2 (2 * t) + 1) ≤ 90 * (2 * t) * (L + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (90 * (Nat.log 2 (2 * t) + 1) + 150) * (2 * t) * P ≤
        240 * (L + 2) * (2 * t) * P :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by
        omega : 90 * (Nat.log 2 (2 * t) + 1) + 150 ≤ 240 * (L + 2)))
    have h3 : 10 * t + 47 * (2 * t) ≤ 60 * (2 * t) * (L + 2) := by
      have h3a : 60 * (2 * t) * 2 ≤ 60 * (2 * t) * (L + 2) := Nat.mul_le_mul_left _ (by omega)
      linarith
    have h4 : 240 * (L + 2) * (2 * t) * P ≤ 300 * (L + 2) * (2 * t) * P :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    have h5 : 90 * (2 * t) * (L + 2) + 60 * (2 * t) * (L + 2) ≤ 300 * (L + 2) * (2 * t) := by
      have heq : 90 * (2 * t) * (L + 2) + 60 * (2 * t) * (L + 2) = 150 * (L + 2) * (2 * t) := by
        ring
      rw [heq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have h6 : 300 * t * ((L + 2) * (P + 1) * 2) =
        300 * (L + 2) * (2 * t) * P + 300 * (L + 2) * (2 * t) := by ring
    dsimp only [chanPermStepBound, L, P] at h1 h2 h3 h4 h5 h6 ⊢
    linarith
  have hB_total : ds.factorial * chanPermStepBound t ds ≤ 300 * t * (t + 2) + 140 * (t + 2) := by
    have h1 := Nat.mul_le_mul_left ds.factorial hBperm_le
    have h2 : ds.factorial * (300 * t * ((L + 2) * (P + 1) * 2) + 20 * ds + 120) =
        300 * t * (ds.factorial * ((L + 2) * (P + 1) * 2)) +
        20 * (ds.factorial * ds) + 120 * ds.factorial := by ring
    have h3 := Nat.mul_le_mul_left (300 * t) hprod_le
    linarith
  -- Phase 3: combine with the `O(t^2 log d)` base-case term.
  have hCbs_le : (40 * (Nat.log 2 ds + 1) + 70) * (t * t) ≤
      t * t * (40 * (Nat.log 2 d + 1) + 70) := by
    have hlog : Nat.log 2 ds ≤ Nat.log 2 d := Nat.log_mono_right hds_le
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hds_le_t : ds ≤ t + 2 := (Nat.le_mul_of_pos_left _ (Nat.factorial_pos ds)).trans hds_prod_le
  have h144t : 144 * t ≤ t * t * 144 := by
    have h1 : 144 * t * 1 ≤ 144 * t * t := Nat.mul_le_mul_left _ ht
    linarith
  have hcomb : t * t * 300 + t * t * 144 + t * t * (40 * (Nat.log 2 d + 1) + 70) ≤
      t * t * (40 * (Nat.log 2 d + 1) + 1600) := by
    have heq : t * t * 300 + t * t * 144 + t * t * (40 * (Nat.log 2 d + 1) + 70) =
        t * t * (40 * (Nat.log 2 d + 1) + 514) := by ring
    rw [heq]
    exact Nat.mul_le_mul_left _ (by omega)
  have h300 : 300 * t * (t + 2) = t * t * 300 + 600 * t := by ring
  have hsub : chanSlabStepBound t d - 10 =
      t * t * (40 * (Nat.log 2 d + 1) + 1600) + 600 * t + 590 := by
    dsimp only [chanSlabStepBound]
    omega
  rw [hsub]
  linarith

/-! ## Permutation Prep, Step, Loop, and Factorial Subroutines -/

private theorem exec_chanDomSlabPermPrep {w bAB bBC bAC M work d b0 ds pIdx : ℕ}
    {I : ZeroTriangleInstance} {ufMem : ℕ → ℕ} (v : Data 44)
    (hds_ge2 : 2 ≤ ds) (hds_le : ds ≤ d) (hb0_ds : b0 + ds ≤ I.t) (hlt_p : pIdx < ds.factorial)
    (hmat_of_mod : ∀ {m : ℕ → ℕ},
      Modifies (chanSlabFootprint work d I.t) ufMem m → MatrixMem I bAB bBC bAC M m)
    (hv_mod : Modifies (chanSlabFootprint work d I.t) ufMem v.mem)
    (hreg : ChanSlabRegs I.t bAB bBC bAC M work d v)
    (hvB0 : v.regs zB0 = b0) (hvDs : v.regs zDs = ds) (hvPIdx : v.regs zPIdx = pIdx)
    (hdisj : MatrixBasesBefore I.t bAB bBC bAC work)
    (hfit_val : Fits w (8 * M + 4)) (hfit_fact : Fits w ds.factorial)
    (hfit_addr : Fits w (chanStackBase work d I.t + 3 * d * I.t + I.t * I.t + 2 * I.t + 4)) :
    ∃ v₃ pts0, ExecWithin w chanDomSlabPermPrepCode v v₃
        (20 * ds + 10 + (10 * I.t + 12) +
          (90 * (2 * I.t) * (Nat.log 2 (2 * I.t) + 1) + 47 * (2 * I.t) + 56)) ∧
      Modifies (chanSlabFootprint work d I.t) ufMem v₃.mem ∧
      Block.HoldsList work (fyDecode ds pIdx) v₃.mem ∧
      Block.HoldsList (chanLevelBase work d I.t) pts0 v₃.mem ∧
      pts0.Perm (List.range (2 * I.t)) ∧
      pts0.Pairwise (fun p q =>
        domCoordKey I M b0 (fyDecode ds pIdx) 0 p ≤ domCoordKey I M b0 (fyDecode ds pIdx) 0 q) ∧
      v₃.regs zK = 2 * I.t ∧ ∀ i : Fin 44, i.val < 18 → v₃.regs i = v.regs i := by
  set Fsub := chanSlabFootprint work d I.t
  set π := fyDecode ds pIdx
  have hπ_perm : π.Perm (List.range ds) := fyDecode_perm ds pIdx
  have hfit_flat : Fits w (work + 2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t +
      I.t * I.t + 2 * I.t + 4) := hfit_addr
  have h1_d2t : 2 * I.t ≤ d * (2 * I.t) := by
    have := Nat.mul_le_mul_right (2 * I.t) (show 1 ≤ d by omega)
    rwa [Nat.one_mul] at this
  -- Phase 1: Fisher–Yates decode `π = fyDecode ds pIdx` into `work[0..ds)`.
  obtain ⟨v₁, hv1_ex, hv1_mod, hv1_π, hv1_r⟩ :=
    exec_fyDecodeCode v hreg.rWork hreg.rD hvDs hvPIdx hreg.rOne hds_le
      (by fits) (hfit_fact.of_le (le_of_lt hlt_p))
  have hv1_r18 (i : Fin 44) (hi : i.val < 18) : v₁.regs i = v.regs i :=
    hv1_r i (by omega) (fun e => by
      have := congrArg Fin.val e
      dsimp only [zI] at this
      omega)
  -- Phase 2: fill `chanTmpPtsBase` with `[0, ..., 2 * t - 1]` and set `zCoord = 0`.
  have htp_eq : work + (d + d) + (I.t + I.t) + (I.t + I.t) = chanTmpPtsBase work d I.t := by
    wram_omega
  have hfill : ∃ v₂, ExecWithin w (ram[
        zS0 ← zD + zD; zS1 ← zT + zT; zK ← zS1;
        zS2 ← zWork + zS0; zS2 ← zS2 + zS1; zS2 ← zS2 + zS1;
        ⟪fillRangeLoop zS2 zK zI zOne zS3⟫;
        zCoord ← #0 ] : Code .standard 44) v₁ v₂ (10 * I.t + 12) ∧
      Modifies (Block.mk (chanTmpPtsBase work d I.t) (2 * I.t)).footprint v₁.mem v₂.mem ∧
      Block.HoldsList (chanTmpPtsBase work d I.t) (List.range (2 * I.t)) v₂.mem ∧
      v₂.regs zK = 2 * I.t ∧ v₂.regs zCoord = 0 ∧
      ∀ i : Fin 44, i.val < 18 → v₂.regs i = v₁.regs i := by
    refine WP.exists_execWithin ?_
    wram_exec (disch := first | assumption | fits | omega)
      [(hv1_r18 zD (by decide)).trans hreg.rD, (hv1_r18 zT (by decide)).trans hreg.rT,
       (hv1_r18 zWork (by decide)).trans hreg.rWork]
    refine WP.of_spec (exec_fillRangeLoop (base := chanTmpPtsBase work d I.t) (N := 2 * I.t)
      (by decide) _ (by wram_simp [htp_eq]) (by
        wram_simp
        omega)
      (by wram_simp [hv1_r18 zOne (by decide), hreg.rOne])
      (hfit_flat.of_le (by wram_omega))) ?_
    rintro v₂' ⟨hmod2', hhold2', hr2'⟩
    wram_exec
    refine ⟨hmod2', hhold2',
      by
        wram_simp [hr2' zK (by decide) (by decide)]
        omega,
      by wram_simp, fun i hi => ?_⟩
    update_simp [zCoord]
    rw [hr2' i (fun e => absurd (e ▸ hi) (by decide)) (fun e => absurd (e ▸ hi) (by decide))]
    update_simp [zS2, zK, zS1, zS0]
  obtain ⟨v₂, hv2_ex, hv2_mod, hv2_pts, hv2_K, hv2_C, hv2_r18⟩ := hfill
  have hv2_mod_F : Modifies Fsub ufMem v₂.mem := fun a ha => by
    simp only [Fsub, chanSlabFootprint, Block.mem_footprint, Block.Owns] at ha
    have h1 := Modifies.block_iff.mp hv2_mod a (by wram_omega)
    have h2 := Modifies.block_iff.mp hv1_mod a (by dsimp only; omega)
    exact h1.trans (h2.trans (hv_mod a
      (by simpa only [Fsub, chanSlabFootprint, Block.mem_footprint, Block.Owns] using ha)))
  have hv2_π : Block.HoldsList work π v₂.mem := fun q => by
    dsimp only [Block.read]
    have hql : q.val < ds := lt_of_lt_of_eq q.isLt (hπ_perm.length_eq.trans List.length_range)
    rw [Modifies.block_iff.mp hv2_mod _ (by wram_omega)]
    exact hv1_π q
  have hv2_r (i : Fin 44) (hi : i.val < 18) : v₂.regs i = v.regs i :=
    (hv2_r18 i hi).trans (hv1_r18 i hi)
  let l2 {r : Fin 44} (hr : r.val < 18) {val} (hv : v.regs r = val) := (hv2_r r hr).trans hv
  -- Phase 3: compute dominance keys at coordinate `0` and sort into `chanLevelBase`.
  obtain ⟨v₃, hv3_ex, pts0, hv3_mod, hv3_hold, hv3_perm, hv3_pw, hv3_r⟩ :=
    exec_buildCoordKeysAndSortCode (I := I) (M := M) (b0 := b0) (c := 0) (sz := 2 * I.t)
      v₂ rfl (hmat_of_mod hv2_mod_F) hv2_π hπ_perm hb0_ds hds_le (by omega)
      List.length_range le_rfl (fun p hp => List.mem_range.mp hp) hv2_pts hdisj
      (l2 (by decide) hreg.rT) (l2 (by decide) hreg.rAB) (l2 (by decide) hreg.rBC)
      (l2 (by decide) hreg.rM) (l2 (by decide) hreg.rTwoM) (l2 (by decide) hreg.rWork)
      (l2 (by decide) hreg.rD) (l2 (by decide) hvB0) (l2 (by decide) hreg.rZero)
      (l2 (by decide) hreg.rOne) (l2 (by decide) hreg.rTwo) hv2_C hv2_K hfit_val
      (by fits)
  refine ⟨v₃, pts0, (hv1_ex.seq (execWithin_append hv2_ex hv3_ex)).mono (by omega), fun a ha => ?_,
    fun q => ?_, by simpa only [Nat.zero_mul, Nat.add_zero] using hv3_hold, hv3_perm, hv3_pw,
    (hv3_r zK (by decide)).trans hv2_K, fun i hi => (hv3_r i (by omega)).trans (hv2_r i hi)⟩
  · exact (hv3_mod a (by
      simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, chanKeyBase, chanLevelBase,
        Fsub, chanSlabFootprint, not_or] at ha ⊢
      omega)).trans (hv2_mod_F a ha)
  · dsimp only [Block.read]
    have hql : q.val < ds := lt_of_lt_of_eq q.isLt (hπ_perm.length_eq.trans List.length_range)
    rw [hv3_mod _ (by
      simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, chanKeyBase,
        chanLevelBase, not_or]
      omega)]
    exact hv2_π q

private theorem exec_chanDomSlabPermStep {w bAB bBC bAC M work d b0 ds pIdx : ℕ}
    {I : ZeroTriangleInstance} {ufMem : ℕ → ℕ} (v : Data 44)
    (hds_ge2 : 2 ≤ ds) (hds_le : ds ≤ d) (hb0_ds : b0 + ds ≤ I.t) (hlt_p : pIdx < ds.factorial)
    (hmat_of_mod : ∀ {m : ℕ → ℕ},
      Modifies (chanSlabFootprint work d I.t) ufMem m → MatrixMem I bAB bBC bAC M m)
    (hv_mod : Modifies (chanSlabFootprint work d I.t) ufMem v.mem)
    (hreg : ChanSlabRegs I.t bAB bBC bAC M work d v)
    (hvB0 : v.regs zB0 = b0) (hvDs : v.regs zDs = ds) (hvFact : v.regs zFact = ds.factorial)
    (hvPIdx : v.regs zPIdx = pIdx) (hvMC : v.regs zMCoord = ds - 1) (hvans : v.regs zAns ≤ 1)
    (hdisj : MatrixBasesBefore I.t bAB bBC bAC work)
    (hfit_val : Fits w (8 * M + 4)) (hfit_fact : Fits w ds.factorial)
    (hfit_addr : Fits w (chanStackBase work d I.t + 3 * d * I.t + I.t * I.t + 2 * I.t + 4)) :
    ∃ v', ExecWithin w chanDomSlabPermStepCode v v'
        (chanPermStepBound I.t ds - 2 +
          chanDomBSearchCoeff ds *
            (domFramePairs I b0 ds (fyDecode ds pIdx) (List.range (2 * I.t))).card) ∧
      Modifies (chanSlabFootprint work d I.t) ufMem v'.mem ∧
      v'.regs zAns ≤ 1 ∧ v'.regs zPIdx = pIdx + 1 ∧
      (v'.regs zAns = 1 ↔ v.regs zAns = 1 ∨
        ∃ p ∈ domFramePairs I b0 ds (fyDecode ds pIdx) (List.range (2 * I.t)),
          SlabHasHit I b0 ds p.1 p.2) ∧
      ∀ i : Fin 44, i.val < 18 → i ≠ zAns → i ≠ zPIdx → v'.regs i = v.regs i := by
  set Fsub := chanSlabFootprint work d I.t
  set π := fyDecode ds pIdx
  have hπ_perm : π.Perm (List.range ds) := fyDecode_perm ds pIdx
  have h3dt_ge3 : 3 ≤ 3 * d * I.t := by
    have : 1 ≤ d * I.t := Nat.mul_pos (by omega) (by omega)
    rw [Nat.mul_assoc]
    omega
  -- Phase 1: decode `π` and sort the initial coordinate-0 point list.
  obtain ⟨v₃, pts0, hv3_ex, hv3_mod_F, hv3_π, hv3_hold, hv3_perm, hv3_pw, hv3_K, hv3_r⟩ :=
    exec_chanDomSlabPermPrep v hds_ge2 hds_le hb0_ds hlt_p hmat_of_mod hv_mod hreg hvB0 hvDs
      hvPIdx hdisj hfit_val hfit_fact hfit_addr
  -- Phase 2: initialize stack pointer `zSp = 0` and push root frame `(0, 0, 2 * t)`.
  let v₃' := v₃.set zSp 0
  have hv3_sp0 : Exec (B := .standard) w (.op (.const zSp 0)) v₃ v₃' 1 := Exec.const (fits_zero w)
  have hv3_r18 (i : Fin 44) (hi : i.val < 18) : v₃'.regs i = v.regs i := by
    have hne : i ≠ zSp := fun e => by
      have := congrArg Fin.val e
      dsimp only [zSp] at this
      omega
    rw [Data.set_regs, Function.update_of_ne hne, hv3_r i hi]
  obtain ⟨v₄, hv4_ex, hv4_mod, hsm0, hsm1, hsm2, hv4_sp, hv4_r⟩ :=
    exec_domDfsPushCode (rc := zZero) (rl := zZero) (rr := zK) (sp := 0) v₃'
      (by decide) (by decide) (by decide) ((hv3_r18 zT (by decide)).trans hreg.rT)
      ((hv3_r18 zWork (by decide)).trans hreg.rWork) ((hv3_r18 zD (by decide)).trans hreg.rD)
      ((hv3_r18 zOne (by decide)).trans hreg.rOne)
      (by simp only [v₃', Data.set_regs, Function.update_self])
      ((hv3_r18 zZero (by decide)).trans hreg.rZero) ((hv3_r18 zZero (by decide)).trans hreg.rZero)
      (by rw [Data.set_regs, Function.update_of_ne (by decide), hv3_K])
      (by fits : Fits w _)
  have hv4_r18 (i : Fin 44) (hi : i.val < 18) : v₄.regs i = v.regs i :=
    (hv4_r i (by omega) (fun e => by
      have := congrArg Fin.val e
      dsimp only [zSp] at this
      omega)).trans (hv3_r18 i hi)
  have hv4_mod_F : Modifies Fsub ufMem v₄.mem := fun a ha =>
    (Modifies.block_iff.mp hv4_mod a (by
      simp only [Fsub, chanSlabFootprint, Block.mem_footprint, Block.Owns, chanStackBase] at ha ⊢
      omega)).trans (hv3_mod_F a ha)
  have hv4_π : Block.HoldsList work π v₄.mem := fun q => by
    dsimp only [Block.read]
    have hql : q.val < ds := lt_of_lt_of_eq q.isLt (hπ_perm.length_eq.trans List.length_range)
    rw [Modifies.block_iff.mp hv4_mod _ (by wram_omega)]
    exact hv3_π q
  have hv4_pts0 : Block.HoldsList (chanLevelBase work d I.t) pts0 v₄.mem := fun q => by
    dsimp only [Block.read]
    have hql : q.val < 2 * I.t :=
      lt_of_lt_of_eq q.isLt (hv3_perm.length_eq.trans List.length_range)
    have h1_d2t : 2 * I.t ≤ d * (2 * I.t) := by
      have := Nat.mul_le_mul_right (2 * I.t) (show 1 ≤ d by omega)
      rwa [Nat.one_mul] at this
    rw [Modifies.block_iff.mp hv4_mod _ (by wram_omega)]
    exact hv3_hold q
  -- Phase 3: run the dominance DFS loop and increment `zPIdx`.
  let l4 {r : Fin 44} (hr : r.val < 18) {val} (hv : v.regs r = val) := (hv4_r18 r hr).trans hv
  have hv4_ctx : ChanDomCtx I bAB bBC bAC M work d b0 ds π v₄ :=
    ⟨hmat_of_mod hv4_mod_F, hv4_π, l4 (by decide) hreg.rT, l4 (by decide) hreg.rAB,
      l4 (by decide) hreg.rBC, l4 (by decide) hreg.rAC, l4 (by decide) hreg.rM,
      l4 (by decide) hreg.rWork, l4 (by decide) hreg.rD, l4 (by decide) hvB0, l4 (by decide) hvDs,
      l4 (by decide) hvMC, l4 (by decide) hreg.rZero, l4 (by decide) hreg.rOne,
      l4 (by decide) hreg.rTwo, l4 (by decide) hreg.rTwoM, l4 (by decide) hreg.rThreeM,
      (hv4_r18 zAns (by decide)).symm ▸ hvans⟩
  obtain ⟨v₅, hv5_ex, hv5_ctx, hv5_mod, hv5_ans, hv5_r⟩ :=
    exec_domDfsLoopCode v₄ hv4_ctx hπ_perm hb0_ds hds_le hds_ge2 (by omega)
      hv4_pts0 hv3_perm hv3_pw (by simpa using hv4_sp)
      (by simpa using hsm0) (by simpa using hsm1) (by simpa using hsm2) hdisj hfit_val hfit_addr
  let v' := v₅.set zPIdx (pIdx + 1)
  have hv5_pidx : v₅.regs zPIdx = pIdx :=
    (hv5_r zPIdx (by decide) (by decide)).trans (l4 (by decide) hvPIdx)
  have hstep_p1 : Exec (B := .standard) w (.op (.bin .add zPIdx zPIdx zOne)) v₅ v' 1 := by
    simpa only [v', hv5_pidx, hv5_ctx.rOne, BinOp.eval] using
      Exec.bin (w := w) (x := v₅) (f := .add) (d := zPIdx) (i := zPIdx) (j := zOne) (by
        simp only [hv5_pidx, hv5_ctx.rOne, BinOp.eval]
        exact hfit_fact.of_le (by omega))
  have hfull_p := hv3_ex.seq (hv3_sp0.within.seq (hv4_ex.seq (hv5_ex.seq hstep_p1.within)))
  refine ⟨v', hfull_p.mono (by
      dsimp only [chanPermStepBound, chanDomRecCoeff]
      omega),
    fun a ha => ?_,
    by
      rw [Data.set_regs, Function.update_of_ne (by decide)]
      exact hv5_ctx.ans_le,
    by simp only [v', Data.set_regs, Function.update_self],
    by rw [Data.set_regs, Function.update_of_ne (by decide), hv5_ans, hv4_r18 zAns (by decide)],
    fun i hi hneA hneP => by
      rw [Data.set_regs, Function.update_of_ne hneP, hv5_r i hi hneA, hv4_r18 i hi]⟩
  exact (hv5_mod a (by
    simp only [chanDfsFootprint, Fsub, chanSlabFootprint, Block.mem_footprint, Block.Owns,
      chanKeyBase] at ha ⊢
    omega)).trans (hv4_mod_F a ha)

private structure PermLoopInv (I : ZeroTriangleInstance) (work d b0 ds initAns : ℕ)
    (uf : Data 44) (pIdx : ℕ) (v : Data 44) : Prop where
  le : pIdx ≤ ds.factorial
  mod : Modifies (chanSlabFootprint work d I.t) uf.mem v.mem
  regs : ∀ i : Fin 44, i.val < 18 → i ≠ zAns → i ≠ zPIdx → v.regs i = uf.regs i
  rPIdx : v.regs zPIdx = pIdx
  ansLe : v.regs zAns ≤ 1
  ansIff : v.regs zAns = 1 ↔ initAns = 1 ∨
    ∃ j < pIdx, ∃ p ∈ domFramePairs I b0 ds (fyDecode ds j) (List.range (2 * I.t)),
      SlabHasHit I b0 ds p.1 p.2

private theorem exec_chanDomSlabPermLoop {w bAB bBC bAC M work d b0 ds initAns : ℕ}
    {I : ZeroTriangleInstance} (uf : Data 44)
    (hd_eq : d = chanSlabSize I.t) (hds_ge2 : 2 ≤ ds) (hds_le : ds ≤ d) (hb0_ds : b0 + ds ≤ I.t)
    (hmat_of_mod : ∀ {m : ℕ → ℕ},
      Modifies (chanSlabFootprint work d I.t) uf.mem m → MatrixMem I bAB bBC bAC M m)
    (hreg : ChanSlabRegs I.t bAB bBC bAC M work d uf)
    (hB0 : uf.regs zB0 = b0) (hDs : uf.regs zDs = ds) (hFact : uf.regs zFact = ds.factorial)
    (hPIdx : uf.regs zPIdx = 0) (hMC : uf.regs zMCoord = ds - 1)
    (hans : uf.regs zAns ≤ 1) (hans_eq : uf.regs zAns = initAns)
    (hdisj : MatrixBasesBefore I.t bAB bBC bAC work)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work d I.t + 3 * d * I.t + I.t * I.t + 2 * I.t + 4)) :
    ∃ u₁, ExecWithin w chanDomSlabPermLoopCode uf u₁
        (ds.factorial * chanPermStepBound I.t ds +
          chanDomBSearchCoeff ds * (I.t * I.t) + 2) ∧
      Modifies (chanSlabFootprint work d I.t) uf.mem u₁.mem ∧ u₁.regs zAns ≤ 1 ∧
      (u₁.regs zAns = 1 ↔ initAns = 1 ∨
        ∃ a b c : Fin I.t, b0 ≤ b.val ∧ b.val < b0 + ds ∧ I.wAB a b + I.wBC b c + I.wAC a c = 0) ∧
      ∀ i : Fin 44, i.val < 15 → i ≠ zAns → u₁.regs i = uf.regs i := by
  set L := Nat.clog 2 (2 * I.t)
  have hfact_le : ds.factorial ≤ I.t + 2 := by
    have hwork := chanSlabSize_work_le (t := I.t) (by omega : 2 ≤ chanSlabSize I.t)
    have h1 : ds.factorial ≤ (chanSlabSize I.t).factorial := Nat.factorial_le (hd_eq ▸ hds_le)
    have h2 : (chanSlabSize I.t).factorial ≤
        (chanSlabSize I.t).factorial * ((L + 2) ^ chanSlabSize I.t * 2 ^ chanSlabSize I.t) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← Nat.mul_assoc] at h2
    exact h1.trans (h2.trans hwork)
  let μperm (pIdx : ℕ) : ℕ :=
    ∑ j ∈ Finset.Ico pIdx ds.factorial,
      (chanPermStepBound I.t ds + chanDomBSearchCoeff ds *
        (domFramePairs I b0 ds (fyDecode ds j) (List.range (2 * I.t))).card)
  let Pperm := PermLoopInv I work d b0 ds initAns uf
  have hinit_perm : Pperm 0 uf :=
    ⟨Nat.zero_le _, Modifies.refl _ _, fun _ _ _ _ => rfl, hPIdx, hans, by
      rw [hans_eq]
      exact ⟨Or.inl, fun h => h.elim id fun ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)⟩⟩
  obtain ⟨u₁, hu1_loop, ⟨pEnd, hu1_inv⟩, hstop_p⟩ :=
    loop_pot_state_spec (cond := Cond.lt zPIdx zFact) (body := chanDomSlabPermStepCode) Pperm μperm
      (fun pIdx v hv hlt_p => by
      have hv_fact : v.regs zFact = ds.factorial :=
        (hv.regs zFact (by decide) (by decide) (by decide)).trans hFact
      simp only [Cond.holds_lt, hv.rPIdx, hv_fact] at hlt_p
      obtain ⟨v', hv'_ex, hv'_mod, hv'_ans, hv'_pidx, hv'_iff, hv'_r⟩ :=
        exec_chanDomSlabPermStep v hds_ge2 hds_le hb0_ds hlt_p hmat_of_mod hv.mod
          (hreg.of_regs_lt13 fun i hi hne => hv.regs i (by omega) hne (fun e => by
            have := congrArg Fin.val e
            dsimp only [zPIdx] at this
            omega))
          ((hv.regs zB0 (by decide) (by decide) (by decide)).trans hB0)
          ((hv.regs zDs (by decide) (by decide) (by decide)).trans hDs) hv_fact hv.rPIdx
          ((hv.regs zMCoord (by decide) (by decide) (by decide)).trans hMC) hv.ansLe
          hdisj hfit_val (by dsimp only [chanStackBase] at hfit_addr; fits) hfit_addr
      refine ⟨pIdx + 1, v', _, hv'_ex, ⟨by omega, hv'_mod, fun i hi hA hP =>
        (hv'_r i hi hA hP).trans (hv.regs i hi hA hP), hv'_pidx, hv'_ans, ?_⟩, ?_⟩
      · rw [hv'_iff, hv.ansIff]
        refine ⟨?_, ?_⟩
        · rintro ((h0 | ⟨j, hj, p, hp, hhit⟩) | ⟨p, hp, hhit⟩)
          · exact Or.inl h0
          · exact Or.inr ⟨j, by omega, p, hp, hhit⟩
          · exact Or.inr ⟨pIdx, by omega, p, hp, hhit⟩
        · rintro (h0 | ⟨j, hj, p, hp, hhit⟩)
          · exact Or.inl (Or.inl h0)
          · by_cases hje : j = pIdx
            · subst hje
              exact Or.inr ⟨p, hp, hhit⟩
            · exact Or.inl (Or.inr ⟨j, by omega, p, hp, hhit⟩)
      · have hsplit_μ : μperm pIdx =
            (chanPermStepBound I.t ds + chanDomBSearchCoeff ds *
              (domFramePairs I b0 ds (fyDecode ds pIdx) (List.range (2 * I.t))).card) +
              μperm (pIdx + 1) := Finset.sum_eq_sum_Ico_succ_bot hlt_p _
        rw [hsplit_μ]
        dsimp only [chanPermStepBound]
        omega) hinit_perm
  have hpEnd_eq : pEnd = ds.factorial := by
    have hu1_fact : u₁.regs zFact = ds.factorial :=
      (hu1_inv.regs zFact (by decide) (by decide) (by decide)).trans hFact
    have hle := hu1_inv.le
    simp only [Cond.holds_lt, hu1_inv.rPIdx, hu1_fact, not_lt] at hstop_p
    omega
  have hsum_eq : μperm 0 =
      ds.factorial * chanPermStepBound I.t ds + chanDomBSearchCoeff ds * (I.t * I.t) := by
    dsimp only [μperm]
    rw [Nat.Ico_zero_eq_range, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, ← Finset.mul_sum, sum_card_domFramePairs_fyDecode]
  rw [hsum_eq] at hu1_loop
  refine ⟨u₁, hu1_loop, hu1_inv.mod, hu1_inv.ansLe, ?_, fun i hi hne => hu1_inv.regs i (by omega)
    hne (fun e => by
      have := congrArg Fin.val e
      dsimp only [zPIdx] at this
      omega)⟩
  rw [hu1_inv.ansIff, hpEnd_eq]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨_, _, ⟨a, c⟩, _, ⟨b, hlo, hhi, hsum⟩⟩
    exact ⟨a, b, c, hlo, hhi, hsum⟩
  · rintro ⟨a, b, c, hlo, hhi, hsum⟩
    obtain ⟨j, ⟨hj, hmatch⟩, _⟩ := existsUnique_fyDecode_slabPermMatches ds
      (fun k => if hk : b0 + k < I.t then I.wAB a ⟨b0 + k, hk⟩ + I.wBC ⟨b0 + k, hk⟩ c else 0)
    refine ⟨j, hj, (a, c), ?_, ⟨b, hlo, hhi, hsum⟩⟩
    simp only [domFramePairs, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_range]
    have ha_lt := a.isLt
    have hc_lt := c.isLt
    exact ⟨by omega, by omega, hmatch⟩

private structure FactLoopInv (ds : ℕ) (u₀ : Data 44) (k : ℕ) (v : Data 44) : Prop where
  ge1 : 1 ≤ k
  leDs : k ≤ ds
  mem : v.mem = u₀.mem
  rDs : v.regs zDs = ds
  rOne : v.regs zOne = 1
  rFact : v.regs zFact = k.factorial

private theorem exec_computeFactCode {w ds : ℕ} (u₀ : Data 44) (hds : 2 ≤ ds)
    (hu0_ds : u₀.regs zDs = ds) (hu0_1 : u₀.regs zOne = 1) (hfit_fact : Fits w ds.factorial) :
    ∃ uf, ExecWithin w computeFactCode u₀ uf (4 * ds + 8) ∧
      uf.mem = u₀.mem ∧ uf.regs zFact = ds.factorial ∧ uf.regs zMCoord = ds - 1 ∧
      uf.regs zPIdx = 0 ∧ ∀ i : Fin 44, i.val < 15 → uf.regs i = u₀.regs i := by
  have hds_le_fact : ds ≤ ds.factorial := Nat.self_le_factorial ds
  let Pfact := FactLoopInv ds u₀
  have h1 : ∃ uf, ExecWithin w computeFactCode u₀ uf (4 * ds + 8) ∧
      uf.mem = u₀.mem ∧ uf.regs zFact = ds.factorial ∧ uf.regs zMCoord = ds - 1 ∧
      uf.regs zPIdx = 0 := by
    refine WP.exists_execWithin ?_
    unfold computeFactCode
    wram_exec (disch := first | assumption | fits | omega)
    refine WP.of_spec (ExecWithin.loop_count (index := zI) (limit := zDs) (N := ds) (T := 2)
      Pfact (fun _ hv => hv.rDs) (by
        intro v hv hlt_k
        set k := v.regs zI
        have hfk1 : k.factorial * (k + 1) ≤ ds.factorial := by
          rw [Nat.mul_comm, ← Nat.factorial_succ]
          exact Nat.factorial_le (by omega)
        have hge1 := hv.ge1
        wram_exec (disch := first | assumption | fits | omega) [hv.rOne, hv.rFact]
        refine ⟨⟨by omega, by omega, hv.mem, by wram_simp [hv.rDs], by wram_simp [hv.rOne], ?_⟩,
          by
            wram_simp
            rfl⟩
        wram_simp [Nat.factorial_succ, Nat.mul_comm, k])
      (by
        wram_simp
        omega)
      ⟨by wram_simp, by
         wram_simp
         omega,
       rfl, by wram_simp [hu0_ds], by wram_simp [hu0_1], by wram_simp [Nat.factorial_one]⟩) ?_
    rintro v ⟨hv, _⟩
    wram_exec (disch := first | assumption | fits | omega) [hv.rDs, hv.rOne]
    exact ⟨hv.mem, by wram_simp [hv.rFact], by wram_simp, by wram_simp⟩
  obtain ⟨uf, he, hm, hf, hmc, hp⟩ := h1
  refine ⟨uf, he, hm, hf, hmc, hp, fun i hi => he.regs_eq ?_⟩
  simp only [computeFactCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    Fin.ext_iff, zFact, zI, zMCoord, zPIdx]
  omega

/-! ## Single-Slab Dispatch and Verification -/

private theorem exec_chanDomSlabBody {w bAB bBC bAC M work b0 : ℕ}
    {I : ZeroTriangleInstance} {xmem : ℕ → ℕ} (u₀ : Data 44) (hlt_b0 : b0 < I.t)
    (hmat_of_mod : ∀ {m : ℕ → ℕ},
      Modifies (chanSlabFootprint work (chanSlabSize I.t) I.t) xmem m →
      MatrixMem I bAB bBC bAC M m)
    (hu0_mod : Modifies (chanSlabFootprint work (chanSlabSize I.t) I.t) xmem u₀.mem)
    (hu0_reg : ChanSlabRegs I.t bAB bBC bAC M work (chanSlabSize I.t) u₀)
    (hu0_B0 : u₀.regs zB0 = b0) (hu0_ds : u₀.regs zDs = min (chanSlabSize I.t) (I.t - b0))
    (hu0_ans : u₀.regs zAns ≤ 1)
    (hdisj : MatrixBasesBefore I.t bAB bBC bAC work)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work (chanSlabSize I.t) I.t +
      3 * chanSlabSize I.t * I.t + I.t * I.t + 2 * I.t + 12)) :
    ∃ u₁, ExecWithin w (ram[
        if zDs = zOne then [ ⟪chanDomSlab1Code⟫ ] else [
          ⟪computeFactCode⟫; ⟪chanDomSlabPermLoopCode⟫ ] ] : Code .standard 44) u₀ u₁
        (chanSlabStepBound I.t (chanSlabSize I.t) - 10) ∧
      Modifies (chanSlabFootprint work (chanSlabSize I.t) I.t) xmem u₁.mem ∧
      u₁.regs zAns ≤ 1 ∧
      (u₁.regs zAns = 1 ↔ u₀.regs zAns = 1 ∨
        ∃ a b c : Fin I.t, b0 ≤ b.val ∧ b.val < b0 + min (chanSlabSize I.t) (I.t - b0) ∧
          I.wAB a b + I.wBC b c + I.wAC a c = 0) ∧
      ∀ i : Fin 44, i.val < 15 → i ≠ zAns → u₁.regs i = u₀.regs i := by
  set d := chanSlabSize I.t
  set ds := min d (I.t - b0)
  have hd_pos : 1 ≤ d := chanSlabSize_pos I.t
  have hds_le_d : ds ≤ d := Nat.min_le_left _ _
  have hb0_ds : b0 + ds ≤ I.t := by
    dsimp only [ds]
    omega
  have hfit_flat : Fits w (work + 2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t +
      I.t * I.t + 2 * I.t + 12) := hfit_addr
  by_cases hds1 : ds = 1
  · -- Branch 1: `ds = 1`, direct `O(t^2)` scan over `(a, c)`.
    have hdisj_ab := hdisj.ab
    have hdisj_bc := hdisj.bc
    have hdisj_ac := hdisj.ac
    obtain ⟨u₁, hu1_ex, hu1_m, hu1_ans, hu1_iff, hu1_r⟩ :=
      exec_chanDomSlab1Code u₀ (hmat_of_mod hu0_mod) hlt_b0 hu0_reg.rT hu0_reg.rAB
        hu0_reg.rBC hu0_reg.rAC hu0_reg.rM hu0_reg.rThreeM hu0_B0 hu0_reg.rZero hu0_reg.rOne
        hu0_reg.rTwo hu0_ans hfit_val (by fits)
    obtain ⟨n, hn, he⟩ := hu1_ex
    refine ⟨u₁, ⟨n + 1, ?_, Exec.branch_pos (by
        rw [Cond.holds_eq, hu0_ds, hu0_reg.rOne, hds1]) he⟩,
      hu1_m.symm ▸ hu0_mod, hu1_ans, ?_, fun i hi hne => hu1_r i (by omega) hne
        (fun e => absurd (e ▸ hi) (by decide))
        (fun e => absurd (e ▸ hi) (by decide))⟩
    · dsimp only [chanSlabStepBound, d]
      have h44 : 44 * I.t * I.t ≤ I.t * I.t * (40 * (Nat.log 2 (chanSlabSize I.t) + 1) + 1600) := by
        calc 44 * I.t * I.t = I.t * I.t * 44 := by ring
          _ ≤ I.t * I.t * (40 * (Nat.log 2 (chanSlabSize I.t) + 1) + 1600) :=
            Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [hu1_iff]
      refine or_congr_right ⟨fun ⟨a, c, h0⟩ =>
        ⟨a, ⟨b0, hlt_b0⟩, c, le_rfl, by dsimp only; omega, h0⟩,
        fun ⟨a, b, c, hlo, hhi, h0⟩ =>
          ⟨a, c, (show b = ⟨b0, hlt_b0⟩ from Fin.ext (by dsimp only at *; omega)) ▸ h0⟩⟩
  · -- Branch 2: `ds ≥ 2`, compute `ds!` and run the permutation dominance-DFS loop.
    have hds_ge2 : 2 ≤ ds := by
      dsimp only [ds]
      omega
    have hfact_le : ds.factorial ≤ I.t + 2 := by
      have hwork := chanSlabSize_work_le (t := I.t) (by omega : 2 ≤ chanSlabSize I.t)
      have h2 : d.factorial ≤ d.factorial * ((Nat.clog 2 (2 * I.t) + 2) ^ d * 2 ^ d) :=
        Nat.le_mul_of_pos_right _ (by positivity)
      rw [← Nat.mul_assoc] at h2
      exact (Nat.factorial_le hds_le_d).trans (h2.trans hwork)
    obtain ⟨uf, huf_ex, huf_m, huf_fact, huf_mc, huf_pidx, huf_r⟩ :=
      exec_computeFactCode u₀ hds_ge2 hu0_ds hu0_reg.rOne (by fits : Fits w _)
    obtain ⟨u₁, hu1_loop, hu1_mod_uf, hu1_ans, hu1_iff, hu1_r⟩ :=
      exec_chanDomSlabPermLoop (initAns := u₀.regs zAns) uf rfl hds_ge2 hds_le_d hb0_ds
        (fun hm => hmat_of_mod fun a ha =>
          (hm a ha).trans ((congrFun huf_m a).trans (hu0_mod a ha)))
        (hu0_reg.of_regs_lt13 fun i hi _ => huf_r i (by omega))
        ((huf_r zB0 (by decide)).trans hu0_B0) ((huf_r zDs (by decide)).trans hu0_ds)
        huf_fact huf_pidx huf_mc (huf_r zAns (by decide) ▸ hu0_ans) (huf_r zAns (by decide))
        hdisj hfit_val (hfit_addr.of_le (by dsimp only [d]; omega))
    have hcost := chanDomSlab_cost_le (t := I.t) (ds := ds) (by omega) hds_ge2 hds_le_d
    obtain ⟨n, hn, he⟩ := huf_ex.seq hu1_loop
    refine ⟨u₁, ⟨n + 2, by
          dsimp only [chanDomBSearchCoeff] at hn
          dsimp only [chanSlabStepBound, d] at hn hcost ⊢
          omega,
        Exec.branch_neg (by
          rw [Cond.holds_eq, hu0_ds, hu0_reg.rOne]
          exact hds1) he⟩,
      fun a ha => (hu1_mod_uf a ha).trans ((congrFun huf_m a).trans (hu0_mod a ha)),
      hu1_ans, hu1_iff, fun i hi hne => (hu1_r i hi hne).trans (huf_r i hi)⟩

/-- Executing `chanDomSlabStepCode` checks all zero-weight triangles with middle vertex
`b ∈ [b0, b0 + min d (t - b0))`, advances `zB0` by `min d (t - b0)`, and finishes within
`chanSlabStepBound I.t (chanSlabSize I.t) - 4` steps. -/
theorem exec_chanDomSlabStep {w bAB bBC bAC M work b0 : ℕ}
    {I : ZeroTriangleInstance} {xmem : ℕ → ℕ} (s : Data 44) (hlt_b0 : b0 < I.t)
    (hmat_of_mod : ∀ {m : ℕ → ℕ},
      Modifies (chanSlabFootprint work (chanSlabSize I.t) I.t) xmem m →
      MatrixMem I bAB bBC bAC M m)
    (hs_mod : Modifies (chanSlabFootprint work (chanSlabSize I.t) I.t) xmem s.mem)
    (hreg : ChanSlabRegs I.t bAB bBC bAC M work (chanSlabSize I.t) s)
    (hsB0 : s.regs zB0 = b0) (hsans : s.regs zAns ≤ 1)
    (hdisj : MatrixBasesBefore I.t bAB bBC bAC work)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work (chanSlabSize I.t) I.t +
      3 * chanSlabSize I.t * I.t + I.t * I.t + 2 * I.t + 12)) :
    ∃ y, ExecWithin w chanDomSlabStepCode s y (chanSlabStepBound I.t (chanSlabSize I.t) - 4) ∧
      Modifies (chanSlabFootprint work (chanSlabSize I.t) I.t) xmem y.mem ∧
      ChanSlabRegs I.t bAB bBC bAC M work (chanSlabSize I.t) y ∧
      y.regs zB0 = b0 + min (chanSlabSize I.t) (I.t - b0) ∧ y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ s.regs zAns = 1 ∨
        ∃ a b c : Fin I.t, b0 ≤ b.val ∧ b.val < b0 + min (chanSlabSize I.t) (I.t - b0) ∧
          I.wAB a b + I.wBC b c + I.wAC a c = 0) := by
  set d := chanSlabSize I.t
  set ds := min d (I.t - b0)
  have hb0_ds : b0 + ds ≤ I.t := by
    dsimp only [ds]
    omega
  have hfit_flat : Fits w (work + 2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t +
      I.t * I.t + 2 * I.t + 12) := hfit_addr
  -- Phase 1: clamp `zDs = min d (t - b0)`.
  have hcomp_ds : ∃ u₀, ExecWithin w (ram[
        zDs ← zT - zB0;
        if zD < zDs then [ zDs ← zD ] else [ zS0 ← zS0 ] ] : Code .standard 44) s u₀ 4 ∧
      u₀.mem = s.mem ∧ u₀.regs zDs = ds ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zDs → u₀.regs i = s.regs i := by
    refine WP.exists_execWithin ?_
    by_cases hlt : d < I.t - b0
    · wram_exec (disch := first | assumption | fits | omega) [hreg.rT, hsB0, hreg.rD, hlt]
      exact ⟨rfl, by wram_simp [ds, Nat.min_eq_left (le_of_lt hlt)], fun i _ hne => by
        simp only [Data.set_regs, Function.update_of_ne hne]⟩
    · wram_exec (disch := first | assumption | fits | omega) [hreg.rT, hsB0, hreg.rD, hlt]
      exact ⟨rfl, by wram_simp [ds, Nat.min_eq_right (Nat.le_of_not_lt hlt)], fun i hi hne => by
        simp only [Data.set_regs,
          Function.update_of_ne (ne_of_lt_26_le hi (by decide : 26 ≤ zS0.val)),
          Function.update_of_ne hne]⟩
  obtain ⟨u₀, hu0_ex, hu0_m, hu0_ds, hu0_r⟩ := hcomp_ds
  have hu0_reg : ChanSlabRegs I.t bAB bBC bAC M work d u₀ :=
    hreg.of_regs_lt13 fun i hi _ => hu0_r i (by omega) (fun e => by
      have := congrArg Fin.val e
      dsimp only [zDs] at this
      omega)
  -- Phase 2: dispatch to `chanDomSlab1Code` or the permutation loop, then advance `zB0`.
  obtain ⟨u₁, hu1_ex, hu1_mod, hu1_ans, hu1_iff, hu1_r⟩ :=
    exec_chanDomSlabBody u₀ hlt_b0 hmat_of_mod (hu0_m.symm ▸ hs_mod) hu0_reg
      ((hu0_r zB0 (by decide) (by decide)).trans hsB0) hu0_ds
      (hu0_r zAns (by decide) (by decide) ▸ hsans) hdisj hfit_val hfit_addr
  have hu1_b0 : u₁.regs zB0 = b0 :=
    (hu1_r zB0 (by decide) (by decide)).trans ((hu0_r zB0 (by decide) (by decide)).trans hsB0)
  have hu1_ds : u₁.regs zDs = ds := (hu1_r zDs (by decide) (by decide)).trans hu0_ds
  let y := u₁.set zB0 (b0 + ds)
  have hadd_b0 : Exec (B := .standard) w (.op (.bin .add zB0 zB0 zDs)) u₁ y 1 := by
    simpa only [y, hu1_b0, hu1_ds, BinOp.eval] using
      Exec.bin (w := w) (x := u₁) (f := .add) (d := zB0) (i := zB0) (j := zDs) (by
        simp only [hu1_b0, hu1_ds, BinOp.eval]
        fits)
  refine ⟨y, (execWithin_append hu0_ex (hu1_ex.seq hadd_b0.within)).mono
      (by
        dsimp only [chanSlabStepBound, d]
        omega), hu1_mod,
    hreg.of_regs_lt13 fun i hi hne => by
      have hneB : i ≠ zB0 := fun e => by
        have := congrArg Fin.val e
        dsimp only [zB0] at this
        omega
      have hneD : i ≠ zDs := fun e => by
        have := congrArg Fin.val e
        dsimp only [zDs] at this
        omega
      rw [Data.set_regs, Function.update_of_ne hneB, hu1_r i (by omega) hne,
        hu0_r i (by omega) hneD],
    by simp only [y, Data.set_regs, Function.update_self],
    by
      rw [Data.set_regs, Function.update_of_ne (by decide)]
      exact hu1_ans,
    by
      rw [Data.set_regs, Function.update_of_ne (by decide), hu1_iff,
        hu0_r zAns (by decide) (by decide)]⟩

end Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad
