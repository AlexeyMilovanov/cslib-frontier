/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackCompactProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackDictProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackDrainProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackEnterProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochAccessProg
import CslibFrontier.Tactic.WramOmega
import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaAppend
import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport

/-!
# Tests for `LargeBlockPoolProg` and `Fallback*Prog` (`Base`..`Enter`, `Dict`)

Reuses `appendTestLayout` and `appendTestLayout_valid` from
`ResizableSuccinctWhpLargeBlockPoolMetaAppend` together with `runNativeBounded` from
`ResizableSuccinctWhpTestSupport` via plain `import` to test:
1. `BlockPoolSysLayout.Valid` via `Valid.of_ico` on `testSysL` (`w = 14`, metadata `[0, 2294)`,
   direct pair array `[2300, 2412)`).
2. Full operational chain `bpSysInitProg` → `bpAppendProg` (twice) → `bpWriteAtProg` →
   `bpReadAtProg` → `bpPopBktBackProg` → `bpReadAtProg`, checking `BktMetaOtherFrame` preservation
   of caller slot `26 ↦ 13`, out-of-footprint sentinel `2450 ↦ 99` preservation, and exact
   `(q, v)` readbacks.
3. Native Word-RAM `ExecBounded 14` + `¬Code.ReadsWidth` + `y ≠ x` witness for `bpReadAtProg` via
   `runNativeBounded realizesBounded_bpReadAt`, plus direct `FallbackBaseProg` checks
   (`fullBlocks = 1`, `fbOwnerOfProg` full-block and tail branches, native `ExecBounded 14`
   `fbScanProg` hit, scan miss `⟨0, 0, 0⟩`, and post-state sentinel `2450 ↦ 99` preservation).
4. Direct `FallbackSwapProg` checks (`fbTestMem` & `swapTestMem`): `fbFindHeavyBktLoopProg`
   (`tailLen = 64 < M * K = 128` via existential `hex`), `fbFindMatchLoopProg`, native
   `ExecBounded 14` (`¬Code.ReadsWidth`) `fbSwapTailSlotsProg` with memory mutation `y.mem ≠ x.mem`,
   `fbSwapRangeProg`, and post-state sentinel `2450 ↦ 99` preservation.
5. Direct `FallbackPromoteProg` checks (`fbTestS` & `promoS`): `fbPromoteOneBlockProg_noop_spec`
   short-tail no-op (`tailLen = 1 < 128`), `fbPromoteOneBlockProg_spec` promotion (`fullBlocks`
   `0 → 1`, `tailLen` `128 → 64`), native `ExecBounded 14` (`¬Code.ReadsWidth`)
   `fbPromoteOneBlockProg` (`y.mem ≠ x.mem`), and sentinel `2450 ↦ 99`.
6. Direct `FallbackDemoteProg` checks: `fbMaybePromoteProg_spec` (`emptyMem`),
   `fbDemoteBlkProg_noop_spec` (`blk = 1` on `fbTestS`), `fbDemoteBlkProg_framed` + native
   `ExecBounded 14` (`¬Code.ReadsWidth`) `fbDemoteBlkProg` on `fbTestS` (`blk = 0`), and
   `fbDemoteBlkProg_spec` (`ValidWith 128` + `PoolItemsRefines`) on promoted `promoS`.
7. Direct `FallbackDrainProg` checks: native `ExecBounded 14` (`¬Code.ReadsWidth`)
   `fbDeleteSlotProg` deleting the sole tail slot on `drainDelMem` (`nSide: 1 → 0`,
   `y.mem ≠ x.mem`), `fbUndoTopSwapProg` on `BlockPoolState.empty`, and native `ExecBounded 14`
   (`¬Code.ReadsWidth`) `fbUndoTopSwapProg` active `topSwapAct = 1` rollback on `undoTestMem`
   (`hdrBase + 4: 1 → 0`, `PoolItemsRefines` item `(0, 1)` preserved, `y.mem ≠ x.mem`),
   preserving sentinel `2450 ↦ 99`.
8. Direct `FallbackCompactProg` and `FallbackEnterProg` checks (`drainUndoMem` on `testSysL`):
   native `ExecBounded 14` (`¬Code.ReadsWidth`) `fbCompactPureProg` (`sPure = 0`, sentinel
   `2450 ↦ 99`) and `enterFallbackSysProg` (`testSysL` `modeAddr = 2420: 0 → 1`, and active
   `undoTestL`/`undoPool` `nSide = 128`, `bFull = 2`, `topSwapAct = 1`, `modeAddr = 2000: 0 → 1`
   preserving `(0, 1)`, `y.mem ≠ x.mem`, sentinel `2450 ↦ 99`).
9. Direct `FallbackDictProg` checks (`FastEpochLayout.exists_valid_witness`): inhabits
   `FallbackLayout.Valid` (`whpThreshold 1 ≤ N`) and `FallbackLayout.StateInv 0`, and exercises
   `fallbackQueryProg_framedTriple` (miss `⟨0, 0⟩`), `fallbackInsertProg_framedTriple`
   (`nSide: 0 → 1`), and post-insert `fallbackQueryProg_framedTriple` (hit `⟨1, 0⟩`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPool

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open Cslib.DataStructure.HashFamily.WordRAM
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaAppend
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport

private def testSysL : BlockPoolSysLayout :=
  ⟨appendTestLayout, directSlotIo 14 8 4 128 2300⟩

private theorem valid_testSysL : testSysL.Valid 14 := by
  refine BlockPoolSysLayout.Valid.of_ico appendTestLayout_valid
    { hw := by decide
      hwEq := rfl
      hqBits := by decide
      hvBits := by decide
      hsplit := fun _ hs => absurd rfl hs
      hpaged := fun h => absurd rfl h }
    (lo := 0) (hi := 2294)
    ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩
    (Set.disjoint_left.mpr fun a ha₁ ha₂ => by
      simp only [SlotIoLayout.ownedSet, directSlotIo, PageArenaLayout.itemSet, Set.mem_Ico,
        ↓reduceIte] at ha₁ ha₂
      omega)

private theorem inFrontier_testSysL {fr : ℕ} (hfr : 2412 ≤ fr) :
    testSysL.inFrontier fr := by
  refine ⟨fun a ha => ?_, ?_⟩
  · simp only [BlockPoolLayout.footprint, Set.mem_union] at ha
    rcases ha with ((((h | h) | h) | h) | h) | h <;>
      simp only [testSysL, appendTestLayout, BlockPoolLayout.hdrReg, BlockPoolLayout.bktMetaReg,
        BlockPoolLayout.slabOfReg, BlockPoolLayout.tailRingReg, BlockPoolLayout.blkReg,
        BlockPoolLayout.tailOwnerReg, BlockPoolLayout.reg, BlockPoolLayout.endOf,
        BlockPoolLayout.tailRingCap, packedWords, Set.mem_Ico] at h <;> omega
  · simp only [testSysL, SlotIoLayout.inFrontier, directSlotIo, ↓reduceIte]
    have hle : 2300 + packedWords 128 (8 + 4) 14 ≤ 2412 := by decide
    exact hle.trans hfr

private def seedMem : ℕ → ℕ := fun a =>
  if a = 2450 then 99 else writePacked appendTestLayout.bktMetaBase 11 14 (fun _ => 0) 26 13 a

private theorem wellFormed_seedMem : Memory.WellFormed 14 ⟨seedMem, 2500⟩ := by
  refine ⟨by decide, fun a => ?_⟩
  dsimp only [seedMem]
  split_ifs with h
  · decide
  · by_cases ha : a ∈ Set.Ico appendTestLayout.bktMetaBase
        (appendTestLayout.bktMetaBase + packedWords 32 11 14)
    · exact writePacked_lt_two_pow (by decide) (fun _ => by decide) 26 13 a
    · rw [writePacked_outside (by decide) _ (by decide : 26 < 32) 13 ha]
      decide

private theorem fits_testSysL_read (i : Fin 29) :
    Fits 14 (WordEncoding.encode (α := BlockPoolSysLayout × (ℕ × ℕ)) (testSysL, (1, 0)) i) := by
  fin_cases i <;> exact by decide

private theorem step_modifies_chain {s₀ s₁ s₂ s₃ s₄ s₅ : Memory.State}
    (hm₁ : Memory.Modifies testSysL.mp.footprint s₀ s₁)
    (hm₂ : Memory.Modifies testSysL.OwnsAddr s₁ s₂)
    (hm₃ : Memory.Modifies testSysL.OwnsAddr s₂ s₃)
    (hm₄ : Memory.Modifies testSysL.io.ownedSet s₃ s₄)
    (hm₅ : Memory.Modifies testSysL.OwnsAddr s₄ s₅) :
    Memory.Modifies testSysL.OwnsAddr s₀ s₅ :=
  (hm₁.mono Set.subset_union_left).trans
    (hm₂.trans (hm₃.trans ((hm₄.mono Set.subset_union_right).trans hm₅)))

private def chainS₀ : Memory.State := ⟨seedMem, 2500⟩
private def chainS₁ : Memory.State := (Memory.spec 14).clientState chainS₀ (bpSysInitProg testSysL)
private def chainS₂ : Memory.State :=
  (Memory.spec 14).clientState chainS₁ (bpAppendProg (testSysL, (1, (42, 7))))
private def chainS₃ : Memory.State :=
  (Memory.spec 14).clientState chainS₂ (bpAppendProg (testSysL, (1, (99, 3))))
private def chainS₄ : Memory.State :=
  (Memory.spec 14).clientState chainS₃ (bpWriteAtProg (testSysL, (1, (0, (55, 9)))))
private def chainS₅ : Memory.State :=
  (Memory.spec 14).clientState chainS₄ (bpPopBktBackProg (testSysL, 1))

/-- Operational invariant and readback chain across `bpSysInitProg`, two `bpAppendProg` calls,
`bpWriteAtProg`, and `bpPopBktBackProg`. -/
theorem bpSys_chain_facts :
    let bp₀ := BlockPoolState.empty 2 64 2
    let bp₂ := ((bp₀.stepAppend 1).1.stepAppend 1).1
    let bp₃ := (bp₂.stepPopBack 1).1
    chainS₄.frontier = 2500 ∧ testSysL.StateInv bp₂ 0 chainS₄.mem ∧
    chainS₅.frontier = 2500 ∧ Memory.WellFormed 14 chainS₅ ∧
    testSysL.StateInv bp₃ 0 chainS₅.mem ∧
    bp₂.bktCount 1 = 2 ∧ bp₃.bktCount 1 = 1 ∧
    testSysL.BktMetaOtherFrame chainS₀.mem chainS₅.mem ∧
    Memory.Modifies testSysL.OwnsAddr chainS₀ chainS₅ ∧
    testSysL.bpPairAt bp₂ chainS₄.mem 1 0 = (55, 9) ∧
    testSysL.bpPairAt bp₂ chainS₄.mem 1 1 = (99, 3) ∧
    testSysL.bpPairAt bp₃ chainS₅.mem 1 0 = (55, 9) := by
  let bp₀ := BlockPoolState.empty 2 64 2
  let bp₁ := (bp₀.stepAppend 1).1
  let bp₂ := (bp₁.stepAppend 1).1
  let bp₃ := (bp₂.stepPopBack 1).1
  have hio₀ : testSysL.io.StateInvWithSlack chainS₀.mem 0 0 := by
    simp only [testSysL, SlotIoLayout.StateInvWithSlack, directSlotIo, ↓reduceIte]
    decide
  have hft₁ := bpSysInitProg_framedTriple wellFormed_seedMem valid_testSysL
    (inFrontier_testSysL (by decide)) hio₀
  obtain ⟨hw₁, f₁, hinv₁, hbmo₁, _⟩ := hft₁.post
  change testSysL.StateInv bp₀ 0 chainS₁.mem at hinv₁
  have hft₂ := bpAppendProg_framedTriple hw₁ valid_testSysL (f₁ ▸ inFrontier_testSysL (by decide))
    hinv₁ (by simp [testSysL, SlotIoLayout.AppendCap, directSlotIo, bp₀, BlockPoolState.empty])
    (b := 1) (q := 42) (v := 7) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨hw₂, f₂, hinv₂, hbmo₂, _, _, _⟩ := hft₂.post
  obtain ⟨hbal₁, hM₁, hK₁, hms₁, hn₁_eq, hbc₁_eq, _⟩ :=
    (BlockPoolState.empty_balanced (M := 2) (K := 64) (maxSlabs := 2)
      (by decide) (by decide)).stepAppend_spec.{0} (b := 1) (by decide) (by decide)
  have hbc₁ : bp₁.bktCount 1 = 1 := hbc₁_eq.trans (by decide)
  have hns₁ : bp₁.nSide = 1 := by simpa [bp₀, bp₁, BlockPoolState.empty] using hn₁_eq
  obtain ⟨_, _, _, _, _, hbc₂_eq, _⟩ :=
    hbal₁.stepAppend_spec.{0} (b := 1) (hM₁.symm ▸ by decide)
      (hbc₁_eq ▸ hms₁ ▸ hK₁ ▸ by decide)
  have hbc₂ : bp₂.bktCount 1 = 2 := hbc₂_eq.trans (by rw [hbc₁])
  have hcap₃ : testSysL.io.AppendCap chainS₂.mem bp₁.nSide := by
    simp only [testSysL, SlotIoLayout.AppendCap, directSlotIo, ↓reduceIte]
    exact hns₁.symm ▸ by decide
  have hft₃ := bpAppendProg_framedTriple hw₂ valid_testSysL
    ((f₂.trans f₁) ▸ inFrontier_testSysL (by decide)) hinv₂ hcap₃ (b := 1) (q := 99) (v := 3)
    (by decide) (hbc₁.symm ▸ by decide) (hns₁.symm ▸ by decide) (hns₁.symm ▸ by decide)
    (by decide) (by decide)
  obtain ⟨hw₃, f₃, hinv₃, hbmo₃, hnew₃, _, _⟩ := hft₃.post
  have hft₄ := bpWriteAtProg_framedTriple hw₃ valid_testSysL
    ((f₃.trans (f₂.trans f₁)) ▸ inFrontier_testSysL (by decide)) hinv₃
    (b := 1) (loc := 0) (q := 55) (v := 9) (by decide) (hbc₂.symm ▸ by decide)
    (by decide) (by decide)
  obtain ⟨hw₄, f₄, hinv₄, hbmo₄, hup₄, _⟩ := hft₄.post
  have hft₅ := bpPopBktBackProg_framedTriple hw₄ valid_testSysL
    ((f₄.trans (f₃.trans (f₂.trans f₁))) ▸ inFrontier_testSysL (by decide)) hinv₄ (b := 1)
    (by decide) (hbc₂.symm ▸ by decide)
  obtain ⟨hw₅, f₅, hinv₅, hbmo₅, hold₅, _⟩ := hft₅.post
  have hM₂ : bp₂.M = 2 := hinv₃.1.M_eq
  obtain ⟨_, _, _, _, _, _, hbc₃_eq, _⟩ :=
    (hinv₃.2.1).stepPopBack_spec.{0} (b := 1) (hM₂.symm ▸ by decide) (hbc₂.symm ▸ by decide)
  have hbc₃ : bp₃.bktCount 1 = 1 := hbc₃_eq.trans (by rw [hbc₂])
  have hp40 : testSysL.bpPairAt bp₂ chainS₄.mem 1 0 = (55, 9) := by
    simpa [chainS₀, chainS₁, chainS₂, chainS₃, chainS₄] using
      hup₄ 1 (by decide) 0 (hbc₂.symm ▸ by decide)
  have hp41 : testSysL.bpPairAt bp₂ chainS₄.mem 1 1 = (99, 3) := by
    have h1 := hup₄ 1 (by decide) 1 (hbc₂.symm ▸ by decide)
    rw [ite_eq_right (by decide)] at h1
    rw [show (bp₀.stepAppend 1).1.bktCount 1 = 1 from hbc₁] at hnew₃
    exact h1.trans (by simpa [chainS₀, chainS₁, chainS₂, chainS₃] using hnew₃)
  refine ⟨f₄.trans (f₃.trans (f₂.trans f₁)), hinv₄, f₅.trans (f₄.trans (f₃.trans (f₂.trans f₁))),
    hw₅, hinv₅, hbc₂, hbc₃,
    hbmo₁.trans (hbmo₂.trans (hbmo₃.trans (hbmo₄.trans hbmo₅))),
    step_modifies_chain hft₁.modifies hft₂.modifies hft₃.modifies hft₄.modifies hft₅.modifies,
    hp40, hp41, (hold₅ 1 (by decide) 0 (hbc₃.symm ▸ by decide)).trans hp40⟩

/-- End-to-end chain `bpSysInitProg` → `bpAppendProg` (×2) → `bpWriteAtProg` → `bpPopBktBackProg`
with `BktMetaOtherFrame`, out-of-footprint sentinel invariance, exact `bpPairAt` readbacks, and
native `ExecBounded 14` execution of `bpReadAtProg`. -/
theorem bpSys_chain_and_read_native :
    chainS₅.frontier = 2500 ∧
    testSysL.BktMetaOtherFrame chainS₀.mem chainS₅.mem ∧
    testSysL.mp.rdBktMeta chainS₅.mem 26 = 13 ∧
    chainS₅.mem 2450 = 99 ∧
    (Memory.spec 14).clientResult chainS₄ (bpReadAtProg (testSysL, (1, 0))) = (55, 9) ∧
    (Memory.spec 14).clientResult chainS₄ (bpReadAtProg (testSysL, (1, 1))) = (99, 3) ∧
    (Memory.spec 14).clientResult chainS₅ (bpReadAtProg (testSysL, (1, 0))) = (55, 9) ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 29 → Fin r)
      (out : Fin 2 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = chainS₅.mem ∧ x.regs fr = 2500 ∧
      x.regs ∘ src =
        WordEncoding.encode (α := BlockPoolSysLayout × (ℕ × ℕ)) (testSysL, (1, 0)) ∧
      ExecBounded 14 (y.regs fr) c x y
        (C * (memoryCost (bpReadAtProg (testSysL, (1, 0))) (memoryState fr x) + 1)) ∧
      y.regs (out 0) = 55 ∧ y.regs (out 1) = 9 ∧ y ≠ x := by
  let bp₃ := (((BlockPoolState.empty 2 64 2).stepAppend 1).1.stepAppend 1).1.stepPopBack 1 |>.1
  obtain ⟨hfr₄, hinv₄, hfr₅, hw₅, hinv₅, hbc₂, hbc₃, hbmo, hm_all, hp40, hp41, hp50⟩ :=
    bpSys_chain_facts
  have hr40 := bpReadAtProg_framedTriple valid_testSysL
    (hfr₄.symm ▸ inFrontier_testSysL (by decide)) hinv₄ (b := 1) (loc := 0)
    (by decide) (hbc₂.symm ▸ by decide)
  have hr41 := bpReadAtProg_framedTriple valid_testSysL
    (hfr₄.symm ▸ inFrontier_testSysL (by decide)) hinv₄ (b := 1) (loc := 1)
    (by decide) (hbc₂.symm ▸ by decide)
  have hr50 := bpReadAtProg_framedTriple valid_testSysL
    (hfr₅.symm ▸ inFrontier_testSysL (by decide)) hinv₅ (b := 1) (loc := 0)
    (by decide) (hbc₃.symm ▸ by decide)
  have h2450_nout : 2450 ∉ testSysL.OwnsAddr := fun h =>
    absurd ((inFrontier_testSysL (fr := 2412) le_rfl).mem_owned_lt h) (by decide)
  have h2450 : chainS₅.mem 2450 = 99 :=
    (hm_all.2 2450 (by decide) h2450_nout).trans (by simp [chainS₀, seedMem])
  have hsent : testSysL.mp.rdBktMeta chainS₀.mem 26 = 13 := by
    have hne : ∀ a ∈ Set.Ico appendTestLayout.bktMetaBase
        (appendTestLayout.bktMetaBase + packedWords 32 11 14), a ≠ 2450 := fun a ha => by
      simp only [appendTestLayout, Set.mem_Ico] at ha
      have hpw : packedWords 32 11 14 = 28 := by decide
      omega
    have hcongr : testSysL.mp.rdBktMeta chainS₀.mem 26 =
        readPacked appendTestLayout.bktMetaBase 11 14
          (writePacked appendTestLayout.bktMetaBase 11 14 (fun _ => 0) 26 13) 26 :=
      readPacked_congr (by decide) (fun a ha => by simp [chainS₀, seedMem, hne a ha])
        (by decide : 26 < 32)
    exact hcongr.trans (readPacked_writePacked_self _ _ _ _ _ (by decide))
  refine ⟨hfr₅, hbmo, (hbmo 1 (by decide) 10 (by decide) (by decide)).trans hsent, h2450,
    hr40.post.1.trans hp40, hr41.post.1.trans hp41, hr50.post.1.trans hp50, ?_⟩
  have hs₅' : (⟨chainS₅.mem, 2500⟩ : Memory.State) = chainS₅ := Memory.State.ext rfl hfr₅.symm
  have hvh : (Memory.spec 14).ValidHistory ⟨chainS₅.mem, 2500⟩
      ((Memory.spec 14).clientHistory ⟨chainS₅.mem, 2500⟩ (bpReadAtProg (testSysL, (1, 0)))) :=
    hs₅'.symm ▸ hr50.validHistory
  obtain ⟨r, C, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hsrc, hxout, hy, _, hout⟩ :=
    runNativeBounded realizesBounded_bpReadAt (w := 14) (fr := 2500) (d := (testSysL, (1, 0)))
      (xMem := chainS₅.mem) (by decide) hw₅.mem_fits fits_testSysL_read
      ⟨bp₃, valid_testSysL, inFrontier_testSysL (by decide), hinv₅.1, hinv₅.2.1.core, by decide,
        hbc₃.symm ▸ by decide⟩ hvh
  have hms : memoryState fr x = chainS₅ := Memory.State.ext hxmem (hxfr.trans hfr₅.symm)
  have hres : (Memory.spec 14).clientResult chainS₅ (bpReadAtProg (testSysL, (1, 0))) = (55, 9) :=
    hr50.post.1.trans hp50
  have ho0 : y.regs (out 0) = 55 := by
    have h := hout 0
    rw [hms, hres] at h
    exact h.trans (by decide)
  have ho1 : y.regs (out 1) = 9 := by
    have h := hout 1
    rw [hms, hres] at h
    exact h.trans (by decide)
  refine ⟨r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hsrc, hy, ho0, ho1, fun heq => ?_⟩
  have h := congrArg (fun st : Data r => st.regs (out 0)) heq
  rw [ho0, hxout 0] at h
  exact (by decide : (55 : ℕ) ≠ 0) h

private def fbTestBase : ℕ → ℕ := fun a =>
  if a = 2450 then 99 else if a = 0 then 65 else if a = 1 then 1 else 0

private def fbTestMeta : ℕ → ℕ :=
  writePacked appendTestLayout.blkBase 11 14 fbTestBase 1 1

private def fbTestMem : ℕ → ℕ :=
  writePair 2300 8 4 14 fbTestMeta 0 55 9

private def fbTestS : Memory.State := ⟨fbTestMem, 2500⟩

private theorem fbTestMem_facts :
    let fb := extractFallback testSysL.mp fbTestMem
    Memory.WellFormed 14 fbTestS ∧ fbTestMem 2450 = 99 ∧ fb.nSide = 65 ∧ fb.fullBlocks = 1 ∧
    testSysL.io.StateInvWithSlack fbTestMem fb.nSide 0 ∧
    (∀ p < 64, fb.owner p = 1) ∧ fb.owner 64 = 0 ∧
    slotIoPairAt testSysL.io fbTestMem 0 = (55, 9) ∧
    ∀ p < 65, p ≠ 0 → (slotIoPairAt testSysL.io fbTestMem p).1 = 0 := by
  have h112 : packedWords 128 (8 + 4) 14 = 112 := by decide
  have h9 : packedWords (4 * 2) 11 14 = 9 := by decide
  have hio_out : ∀ a, a < 2300 ∨ 2412 ≤ a → fbTestMem a = fbTestMeta a := fun a ha =>
    writePair_outside (n := 128) (by decide) (by decide) fbTestMeta (by omega)
  have hblk_out : ∀ a, a < 673 ∨ 682 ≤ a → fbTestMeta a = fbTestBase a := fun a ha =>
    writePacked_outside (by decide) fbTestBase (N := 4 * 2) (by decide) 1 (by
      simp only [appendTestLayout]
      omega)
  have hz : ∀ a, 682 ≤ a → a < 2412 → fbTestMeta a = 0 := fun a h1 h2 => by
    rw [hblk_out a (Or.inr h1)]
    dsimp only [fbTestBase]
    split_ifs <;> omega
  have hns : (extractFallback testSysL.mp fbTestMem).nSide = 65 :=
    (hio_out 0 (Or.inl (by decide))).trans (hblk_out 0 (Or.inl (by decide)))
  have hfb1 : (extractFallback testSysL.mp fbTestMem).fullBlocks = 1 :=
    (hio_out 1 (Or.inl (by decide))).trans (hblk_out 1 (Or.inl (by decide)))
  have hK : (extractFallback testSysL.mp fbTestMem).K = 64 := rfl
  have hblk1 : testSysL.mp.rdBlkMeta1 fbTestMem 0 = 1 :=
    (readPacked_congr (N := 4 * 2) (by decide) (fun a ha => hio_out a (Or.inl (by
      simp only [testSysL, appendTestLayout] at ha
      omega))) (by decide)).trans (readPacked_writePacked_self _ _ _ _ _ (by decide))
  refine ⟨wellFormed_writePair (cfg := ⟨2300, 8, 4, 14⟩) (s := ⟨fbTestMeta, 2500⟩)
      (d := 0) (q := 55) (v := 9)
      ⟨by decide, writePacked_lt_two_pow (base := appendTestLayout.blkBase) (k := 11) (w := 14)
        (mem := fbTestBase) (by decide) (fun a => by
        dsimp only [fbTestBase]
        split_ifs <;> decide) 1 1⟩ (by decide) (by decide),
    (hio_out 2450 (Or.inr (by decide))).trans (hblk_out 2450 (Or.inr (by decide))), hns, hfb1,
    by
      rw [hns]
      simp only [testSysL, SlotIoLayout.StateInvWithSlack, directSlotIo, ↓reduceIte]
      decide,
    fun p hp => by
      rw [FallbackState.owner, hfb1, hK, Nat.one_mul, ite_eq_left hp, Nat.div_eq_of_lt hp]
      exact (ite_eq_left (h := inferInstance) (e := 0) (by decide : 0 < 2)).trans hblk1,
    by
      rw [FallbackState.owner, hfb1, hK, ite_eq_right (by decide)]
      exact (ite_eq_left (h := inferInstance) (e := 0)
        (by decide : 64 - 1 * 64 < 8 * 2 * 64)).trans (readPacked_zero
        ((hio_out 682 (Or.inl (by decide))).trans (hz 682 (by decide) (by decide)))
        ((hio_out 683 (Or.inl (by decide))).trans (hz 683 (by decide) (by decide)))),
    Prod.ext (pairQuotAt_writePair_self (by decide) fbTestMeta (by decide))
      (pairValAt_writePair_self fbTestMeta (by decide)),
    fun p hp hne => by
      change pairQuotAt 2300 8 4 14 (writePair 2300 8 4 14 fbTestMeta 0 55 9) p = 0
      rw [pairQuotAt_writePair_of_ne (by decide) fbTestMeta hne]
      have hlt := wOffQ_add_one_lt_packedWords (n := 128) (q_bits := 8) (v_bits := 4) (w := 14)
        (d := p) (by decide) (by omega)
      exact readBitSlice_zero (hz _ (by omega) (by omega)) (hz _ (by omega) (by omega))⟩

/-- Concrete native `ExecBounded 14` (`¬ReadsWidth`) witness for `fbOwnerOfProg` (full-block
branch `p = 63 ↦ 1` with `fullBlocks = 1` and tail branch `p = 64 ↦ 0`), `fbScanProg` hit
`(1, 55) ↦ ⟨1, 0, 9⟩` with `y ≠ x`, and post-state sentinel `2450 ↦ 99` across both programs. -/
example :
    (extractFallback testSysL.mp fbTestMem).fullBlocks = 1 ∧
    (Memory.spec 14).clientResult fbTestS (fbOwnerOfProg (testSysL.mp, 63)) = 1 ∧
    (Memory.spec 14).clientResult fbTestS (fbOwnerOfProg (testSysL.mp, 64)) = 0 ∧
    ((Memory.spec 14).clientState fbTestS (fbOwnerOfProg (testSysL.mp, 63))).mem 2450 = 99 ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 29 → Fin r)
      (out : Fin 3 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = fbTestMem ∧ x.regs fr = 2500 ∧
      x.regs ∘ src =
        WordEncoding.encode (α := BlockPoolSysLayout × (ℕ × ℕ)) (testSysL, (1, 55)) ∧
      ExecBounded 14 (y.regs fr) c x y
        (C * (memoryCost (fbScanProg (testSysL, (1, 55))) (memoryState fr x) + 1)) ∧
      y.mem 2450 = 99 ∧
      y.regs (out 0) = 1 ∧ y.regs (out 1) = 0 ∧ y.regs (out 2) = 9 ∧ y ≠ x := by
  obtain ⟨hwf, h2450, hns, hfb1, hio, how_blk, how64, hpair0, hq0⟩ := fbTestMem_facts
  have hfr := inFrontier_testSysL (fr := 2500) (by decide)
  have hfo63 := fbOwnerOfProg_framedTriple (s₀ := fbTestS) (p := 63) valid_testSysL.mp_valid hfr.1
  have hfo64 := fbOwnerOfProg_framedTriple (s₀ := fbTestS) (p := 64) valid_testSysL.mp_valid hfr.1
  have hsc := fbScanProg_framedTriple (s₀ := fbTestS) (bkt := 1) (qU := 55) valid_testSysL hfr hio
  have hfits : ∀ i, Fits 14
      (WordEncoding.encode (α := BlockPoolSysLayout × (ℕ × ℕ)) (testSysL, (1, 55)) i) :=
    fun i => by fin_cases i <;> decide
  obtain ⟨r, C, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hsrc, hxout, hy, hym, hout⟩ :=
    runNativeBounded realizesBounded_fbScan (w := 14) (fr := 2500) (d := (testSysL, (1, 55)))
      (xMem := fbTestMem) (by decide) hwf.mem_fits hfits ⟨valid_testSysL, hfr⟩ hsc.validHistory
  have hms : memoryState fr x = fbTestS := Memory.State.ext hxmem hxfr
  have hst : memoryState fr y = fbTestS := by
    rw [hym, hms]
    exact hsc.post.1
  have hres : (Memory.spec 14).clientResult fbTestS (fbScanProg (testSysL, (1, 55))) =
      ⟨1, 0, 9⟩ := by
    have hpost := hsc.post.2
    set res := (Memory.spec 14).clientResult fbTestS (fbScanProg (testSysL, (1, 55)))
    rcases hpost with ⟨_, hall⟩ | ⟨hf1, hlt, _, hpair⟩
    · exact absurd ⟨how_blk 0 (by decide), congrArg Prod.fst hpair0⟩ (hall 0 (hns.symm ▸ by decide))
    · by_cases hp0 : res.pos = 0
      · have hpair' := hpair0.symm.trans (hp0 ▸ hpair)
        exact (congrArg₂ (FallbackScanResult.mk · · res.val) hf1 hp0).trans
          (congrArg (FallbackScanResult.mk 1 0) (congrArg Prod.snd hpair').symm)
      · exact False.elim ((by decide : (0 : ℕ) ≠ 55)
          ((hq0 res.pos (hns ▸ hlt) hp0).symm.trans (congrArg Prod.fst hpair)))
  have hout' (i : Fin 3) :
      y.regs (out i) = WordEncoding.encode (α := FallbackScanResult) ⟨1, 0, 9⟩ i :=
    (hout i).trans (by rw [hms, hres])
  have ho0 : y.regs (out 0) = 1 := (hout' 0).trans (by decide)
  exact ⟨hfb1, hfo63.post.1.trans (how_blk 63 (by decide)), hfo64.post.1.trans how64,
    (congrArg (fun st => st.mem 2450) hfo63.post.2).trans h2450,
    r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hsrc, hy,
    (congrArg (fun st => st.mem 2450) hst).trans h2450,
    ho0, (hout' 1).trans (by decide), (hout' 2).trans (by decide), fun heq =>
      (by decide : (1 : ℕ) ≠ 0)
        (ho0.symm.trans ((congrArg (fun st : Data r => st.regs (out 0)) heq).trans (hxout 0)))⟩

/-- Concrete `fbScanProg` scan-miss check (`⟨0, 0, 0⟩`) on `fbTestS` for quotient mismatch
`(1, 56)` (`56 ≠ 55`) with post-state sentinel preservation `mem 2450 = 99`. -/
example :
    (Memory.spec 14).clientResult fbTestS (fbScanProg (testSysL, (1, 56))) = ⟨0, 0, 0⟩ ∧
    ((Memory.spec 14).clientState fbTestS (fbScanProg (testSysL, (1, 56)))).mem 2450 = 99 := by
  obtain ⟨_, h2450, hns, _, hio, _, _, hpair0, hq0⟩ := fbTestMem_facts
  have hmiss := fbScanProg_framedTriple (s₀ := fbTestS) (bkt := 1) (qU := 56) valid_testSysL
    (inFrontier_testSysL (fr := 2500) (by decide)) hio
  refine ⟨?_, (congrArg (fun st => st.mem 2450) hmiss.post.1).trans h2450⟩
  have hpost := hmiss.post.2
  set res := (Memory.spec 14).clientResult fbTestS (fbScanProg (testSysL, (1, 56)))
  rcases hpost with ⟨hr0, _⟩ | ⟨_, hlt, _, hpair⟩
  · exact hr0
  · by_cases hp0 : res.pos = 0
    · exact absurd (congrArg Prod.fst (hpair0.symm.trans (hp0 ▸ hpair))) (by decide)
    · exact False.elim ((by decide : (0 : ℕ) ≠ 56)
        ((hq0 res.pos (hns ▸ hlt) hp0).symm.trans (congrArg Prod.fst hpair)))

private def swapTestMeta : ℕ → ℕ :=
  writePacked appendTestLayout.tailOwnerBase 11 14 fbTestMem 2 1

private def swapTestMem : ℕ → ℕ :=
  writePair 2300 8 4 14 swapTestMeta 65 77 5

private def swapTestS : Memory.State := ⟨swapTestMem, 2500⟩

private theorem swapTestMem_facts :
    let ot := (extractFallback testSysL.mp swapTestMem).ownerTail
    Memory.WellFormed 14 swapTestS ∧ swapTestMem 2450 = 99 ∧ ot 0 = 0 ∧ ot 1 = 1 ∧
    testSysL.io.StateInvWithSlack swapTestMem 66 0 ∧
    slotIoPairAt testSysL.io swapTestMem 0 = (55, 9) ∧
    slotIoPairAt testSysL.io swapTestMem 65 = (77, 5) := by
  obtain ⟨hwf, h2450, hns, hfb1, hio65, _, how64, hpair0, _⟩ := fbTestMem_facts
  have h112 : packedWords 128 (8 + 4) 14 = 112 := by decide
  have htail_end : 682 + packedWords 2048 11 14 ≤ 2294 := by decide
  have hio_out : ∀ a, a < 2300 ∨ 2412 ≤ a → swapTestMem a = swapTestMeta a := fun a ha =>
    writePair_outside (n := 128) (by decide) (by decide) swapTestMeta (by omega)
  have htail_out : ∀ a, a < 682 ∨ 2294 ≤ a → swapTestMeta a = fbTestMem a := fun a ha =>
    writePacked_outside (by decide) fbTestMem (N := 2048) (by decide) 1 (by
      simp only [appendTestLayout]
      omega)
  have hp0_m : slotIoPairAt testSysL.io swapTestMeta 0 = (55, 9) := ((testSysL.io.congr_of_outside
    (by decide) hio65 fun a ha => htail_out a (Or.inr (by
      simp only [testSysL, SlotIoLayout.ownedSet, directSlotIo, PageArenaLayout.itemSet,
        Set.mem_Ico, ↓reduceIte] at ha
      omega))).2 0 (hns.symm ▸ by decide)).trans hpair0
  have hot_eq : ∀ i < 4, (extractFallback testSysL.mp swapTestMem).ownerTail i =
      testSysL.mp.rdTailOwnerBkt swapTestMeta i := fun i hi =>
    (ite_eq_left (h := inferInstance) (e := 0) (by omega : i < 8 * 2 * 64)).trans
      (readPacked_congr (N := 2048) (by decide) (fun a ha => hio_out a (Or.inl (by
        simp only [testSysL, appendTestLayout] at ha
        omega))) (by omega))
  have hot0_fb : testSysL.mp.rdTailOwnerBkt fbTestMem 0 = 0 := by
    rw [FallbackState.owner, hfb1] at how64
    change (if 64 < 1 * 64 then _ else
      if 0 < 8 * 2 * 64 then testSysL.mp.rdTailOwnerBkt fbTestMem 0 else 0) = 0 at how64
    rwa [ite_eq_right (by decide), ite_eq_left (by decide)] at how64
  refine ⟨wellFormed_writePair (cfg := ⟨2300, 8, 4, 14⟩) (s := ⟨swapTestMeta, 2500⟩) (d := 65)
    (q := 77) (v := 5) ⟨by decide, writePacked_lt_two_pow (base := appendTestLayout.tailOwnerBase)
      (k := 11) (w := 14) (mem := fbTestMem) (by decide) hwf.mem_fits 2 1⟩ (by decide) (by decide),
    (hio_out 2450 (Or.inr (by decide))).trans ((htail_out 2450 (Or.inr (by decide))).trans h2450),
    (hot_eq 0 (by decide)).trans
      ((readPacked_writePacked_of_ne (by decide) fbTestMem (by decide : 0 ≠ 2) 1).trans hot0_fb),
    (hot_eq 1 (by decide)).trans (readPacked_writePacked_self _ _ _ _ _ (by decide)),
    (ite_eq_left (rfl : testSysL.io.usePaged = 0)).mpr (by decide),
    Prod.ext ((pairQuotAt_writePair_of_ne (by decide) swapTestMeta (by decide : 0 ≠ 65)).trans
      (congrArg Prod.fst hp0_m)) ((pairValAt_writePair_of_ne (by decide) swapTestMeta
        (by decide : 0 ≠ 65)).trans (congrArg Prod.snd hp0_m)),
    Prod.ext (pairQuotAt_writePair_self (by decide) swapTestMeta (by decide))
      (pairValAt_writePair_self swapTestMeta (by decide))⟩

/-- Concrete witness for `fbFindHeavyBktLoopProg` on `fbTestMem` (`tailLen = 64 < M * K = 128`,
exercising the generalized existential `hex` hypothesis) with post-state sentinel `2450 ↦ 99`. -/
example :
    (Memory.spec 14).clientResult fbTestS (fbFindHeavyBktLoopProg (testSysL.mp, 64)) = 0 ∧
    ((Memory.spec 14).clientState fbTestS (fbFindHeavyBktLoopProg (testSysL.mp, 64))).mem 2450 =
      99 := by
  have htail_end : 682 + packedWords 2048 11 14 ≤ 2294 := by decide
  have h682 : appendTestLayout.blkBase + packedWords 8 11 14 = 682 := by decide
  have hot : ∀ i < 64, (extractFallback testSysL.mp fbTestS.mem).ownerTail i = 0 := fun i hi => by
    have hlt := wordOffset_add_one_lt_packedWords (N := 2048) (k := 11) (w := 14) (idx := 2 * i)
      (by decide) (by omega)
    have hz : ∀ a, 682 ≤ a → a < 2300 → fbTestMem a = 0 := fun a h1 h2 => by
      rw [fbTestMem, writePair_outside (n := 128) (by decide) (by decide) fbTestMeta fun ⟨h, _⟩ =>
          absurd h (not_le_of_gt h2), fbTestMeta, writePacked_outside (by decide) fbTestBase
          (N := 8) (by decide) 1 fun ⟨_, h⟩ => absurd (h682 ▸ h) (not_lt_of_ge h1),
        fbTestBase, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    change (if i < 8 * 2 * 64 then readPacked 682 11 14 fbTestMem (2 * i) else 0) = 0
    rw [ite_eq_left (by omega)]
    exact readPacked_zero (hz _ (Nat.le_add_right _ _) (by omega)) (hz _ (by omega) (by omega))
  have hfh := fbFindHeavyBktLoop_spec (mp := testSysL.mp) (w := 14) (tailLen := 64)
    (s₀ := fbTestS) valid_testSysL.mp_valid (inFrontier_testSysL (fr := 2500) (by decide)).1
    (by decide) ⟨0, by decide, (Finset.filter_true_of_mem fun i hi => hot i
      (Finset.mem_range.mp hi)).symm ▸ (by decide : testSysL.mp.K ≤ (Finset.range 64).card)⟩
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) hfh.post.2.2)
  exact ⟨(Finset.mem_filter.mp hi).2.symm.trans (hot i (Finset.mem_range.mp
    (Finset.mem_filter.mp hi).1)), (congrArg (·.mem 2450) hfh.post.1).trans fbTestMem_facts.2.1⟩

/-- Concrete witness for `fbFindMatchLoopProg`, native `ExecBounded 14` (`¬Code.ReadsWidth`)
`fbSwapTailSlotsProg` with memory mutation `y.mem ≠ x.mem`, `fbSwapRangeProg`, and post-state
sentinel `2450 ↦ 99` preservation across all three programs. -/
example :
    let matchArgs : FbFindMatchArgs := ⟨testSysL.mp, 2, 1, 0⟩
    let swapArgs : FbSwapTailArgs := ⟨testSysL, 64, 0, 1⟩
    let rangeArgs : FbSwapRangeArgs := ⟨testSysL, 0, 65, 1⟩
    let sR := (Memory.spec 14).clientState swapTestS (fbSwapRangeProg rangeArgs)
    (Memory.spec 14).clientResult swapTestS (fbFindMatchLoopProg matchArgs) = 1 ∧
    ((Memory.spec 14).clientState swapTestS (fbFindMatchLoopProg matchArgs)).mem 2450 = 99 ∧
    slotIoPairAt testSysL.io sR.mem 0 = (77, 5) ∧
    slotIoPairAt testSysL.io sR.mem 65 = (55, 9) ∧
    sR.mem 2450 = 99 ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 30 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = swapTestMem ∧ x.regs fr = 2500 ∧
      x.regs ∘ src = WordEncoding.encode (α := FbSwapTailArgs) swapArgs ∧
      ExecBounded 14 (y.regs fr) c x y
        (C * (memoryCost (fbSwapTailSlotsProg swapArgs) (memoryState fr x) + 1)) ∧
      (extractFallback testSysL.mp y.mem).ownerTail 0 = 1 ∧
      (extractFallback testSysL.mp y.mem).ownerTail 1 = 0 ∧
      slotIoPairAt testSysL.io y.mem 64 = (77, 5) ∧
      y.mem ≠ x.mem ∧ y.mem 2450 = 99 := by
  obtain ⟨hwf, h2450, hot0, hot1, hio66, hp0, hp65⟩ := swapTestMem_facts
  have hfr := inFrontier_testSysL (fr := 2500) (by decide)
  have h2450_out : 2450 ∉ testSysL.mp.tailOwnerReg ∪ testSysL.io.ownedSet := fun h =>
    let ⟨_, _, _, _, _, hts⟩ := testSysL.mp.reg_sub_fp
    absurd ((inFrontier_testSysL (fr := 2412) le_rfl).mem_owned_lt (h.imp (hts ·) id)) (by decide)
  have hfm := fbFindMatchLoop_spec (args := ⟨testSysL.mp, 2, 1, 0⟩) (s₀ := swapTestS)
    valid_testSysL.mp_valid hfr.1 (by decide) ⟨1, by decide, by decide, hot1⟩
  obtain ⟨hfm_s, _, hfm_lt, hfm_eq⟩ := hfm.post
  have hrng := fbSwapRangeProg_spec (args := ⟨testSysL, 0, 65, 1⟩) (s₀ := swapTestS)
    hwf valid_testSysL hfr hio66 (by decide) (by decide) (Or.inr (Or.inl (by decide)))
  obtain ⟨_, _, _, _, hrng_arr, _⟩ := hrng.post
  let swapArgs : FbSwapTailArgs := ⟨testSysL, 64, 0, 1⟩
  have hsw := fbSwapTailSlotsProg_spec (args := swapArgs) (s₀ := swapTestS)
    hwf valid_testSysL hfr hio66 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, _, _, hsw_fb, _, hsw_arr, _⟩ := hsw.post
  have hfits : ∀ i, Fits 14 (WordEncoding.encode (α := FbSwapTailArgs) swapArgs i) :=
    fun i => by fin_cases i <;> decide
  obtain ⟨r, C, c, fr, src, _, x, y, hnw, _, hxmem, hxfr, hsrc, _, hy, hym, _⟩ :=
    runNativeBounded realizesBounded_fbSwapTailSlots (w := 14) (fr := 2500) (d := swapArgs)
      (xMem := swapTestMem) (by decide) hwf.mem_fits hfits ⟨valid_testSysL, hfr⟩ hsw.validHistory
  have hst := (congrArg Memory.State.mem hym).trans (congrArg
    (fun st => ((Memory.spec 14).clientState st (fbSwapTailSlotsProg swapArgs)).mem)
    (Memory.State.ext hxmem hxfr : memoryState fr x = swapTestS))
  have hy_ot (i : ℕ) : (extractFallback testSysL.mp y.mem).ownerTail i =
      (extractFallback testSysL.mp swapTestMem).ownerTail (Equiv.swap 0 1 i) :=
    (congrArg (fun m => (extractFallback testSysL.mp m).ownerTail i) hst).trans
      ((congrArg (fun fb => fb.ownerTail i) hsw_fb).trans (PhysSwap.apply_eq_swap ⟨0, 1⟩ _ i))
  have hy_ot0 := (hy_ot 0).trans ((congrArg _ (Equiv.swap_apply_left 0 1)).trans hot1)
  exact ⟨(Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hfm_lt)).resolve_right fun h0 =>
      (by decide : (0 : ℕ) ≠ 1) (hot0.symm.trans ((Nat.lt_one_iff.mp h0) ▸ hfm_eq)),
    (congrArg (fun st => st.mem 2450) hfm_s).trans h2450,
    (hrng_arr 0 (by decide)).trans hp65, (hrng_arr 65 (by decide)).trans hp0,
    (hrng.modifies.2 2450 (by decide) fun h => h2450_out (Or.inr h)).trans h2450,
    r, C, c, fr, src, x, y, hnw, hxmem, hxfr, hsrc, hy, hy_ot0,
    (hy_ot 1).trans ((congrArg _ (Equiv.swap_apply_right 0 1)).trans hot0),
    (congrArg (fun m => slotIoPairAt testSysL.io m 64) hst).trans ((hsw_arr 64 (by decide)).trans
      ((PhysSwap.apply_eq_swap ⟨64, 65⟩ _ 64).trans ((Equiv.swap_apply_left 64 65).symm ▸ hp65))),
    fun heq => (by decide : (1 : ℕ) ≠ 0) (hy_ot0.symm.trans ((congrArg (fun m =>
      (extractFallback testSysL.mp m).ownerTail 0) (heq.trans hxmem)).trans hot0)),
    (congrArg (fun m => m 2450) hst).trans
      ((hsw.modifies.2 2450 (by decide) h2450_out).trans h2450)⟩

private def promoBase : ℕ → ℕ :=
  fun a => if a = 2450 then 99 else if a = 0 then 128 else 0

private def writeSeqPairs : ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, m => m
  | n + 1, m => writePair 2300 8 4 14 (writeSeqPairs n m) n n 1

private theorem writeSeqPairs_outside {n a : ℕ} (hn : n ≤ 128) (m : ℕ → ℕ)
    (ha : a < 2300 ∨ 2412 ≤ a) : writeSeqPairs n m a = m a := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hpk : packedWords 128 (8 + 4) 14 = 112 := by decide
    exact (writePair_outside (n := 128) (by decide) (by omega) _ (by omega)).trans (ih (by omega))

private theorem writeSeqPairs_wf {n : ℕ} {m : ℕ → ℕ} (hwf : Memory.WellFormed 14 ⟨m, 2500⟩) :
    Memory.WellFormed 14 ⟨writeSeqPairs n m, 2500⟩ := by
  induction n with
  | zero => exact hwf
  | succ k ih => exact wellFormed_writePair (cfg := ⟨2300, 8, 4, 14⟩) ih (by decide) (by decide)

private theorem writeSeqPairs_pair {n p : ℕ} (hn : n ≤ 128) (hp : p < n) (m : ℕ → ℕ) :
    pairQuotAt 2300 8 4 14 (writeSeqPairs n m) p = p ∧
    pairValAt 2300 8 4 14 (writeSeqPairs n m) p = 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hp) with rfl | hlt
    · exact ⟨pairQuotAt_writePair_self (by decide) _ (by omega),
        pairValAt_writePair_self _ (by decide)⟩
    · have ⟨hq, hv⟩ := ih (by omega) hlt
      exact ⟨(pairQuotAt_writePair_of_ne (by decide) _ (Nat.ne_of_lt hlt)).trans hq,
        (pairValAt_writePair_of_ne (by decide) _ (Nat.ne_of_lt hlt)).trans hv⟩

@[irreducible]
private def promoMem : ℕ → ℕ := writeSeqPairs 128 promoBase

private abbrev promoS : Memory.State := ⟨promoMem, 2500⟩

private theorem promoS_facts :
    let fb := extractFallback testSysL.mp promoMem
    Memory.WellFormed 14 promoS ∧ promoMem 2450 = 99 ∧ fb.nSide = 128 ∧
    fb.fullBlocks = 0 ∧ fb.ValidWith 128 ∧ testSysL.io.StateInvWithSlack promoMem 128 0 ∧
    (∀ p < 128, fb.owner p = 0) ∧
    (∀ p < 128, slotIoPairAt testSysL.io promoMem p = (p, 1)) := by
  have hout : ∀ a, a < 2300 ∨ 2412 ≤ a → promoMem a = promoBase a := fun a ha => by
    unfold promoMem
    exact writeSeqPairs_outside le_rfl promoBase ha
  have hns : (extractFallback testSysL.mp promoMem).nSide = 128 :=
    ((show ∀ m, (extractFallback testSysL.mp m).nSide = m 0 from fun _ => rfl) promoMem).trans
      ((hout 0 (by decide)).trans (by decide))
  have hfb0 : (extractFallback testSysL.mp promoMem).fullBlocks = 0 :=
    ((show ∀ m, (extractFallback testSysL.mp m).fullBlocks = m 1 from fun _ => rfl)
      promoMem).trans ((hout 1 (by decide)).trans (by decide))
  obtain ⟨htoBase, hptr, hw14, h8mk⟩ : testSysL.mp.tailOwnerBase = 682 ∧
      testSysL.mp.ptrBits = 11 ∧ testSysL.mp.w = 14 ∧ 8 * testSysL.mp.M * testSysL.mp.K = 1024 := by
    decide
  have hot_def : ∀ m t, t < 1024 → (extractFallback testSysL.mp m).ownerTail t =
      readPacked testSysL.mp.tailOwnerBase testSysL.mp.ptrBits testSysL.mp.w m (2 * t) :=
    fun _ t ht => ite_eq_left (h8mk ▸ ht)
  have hot0 : ∀ t < 128, (extractFallback testSysL.mp promoMem).ownerTail t = 0 := fun t ht => by
    have hlt := wordOffset_add_one_lt_packedWords (N := 16 * 2 * 64) (k := 11) (w := 14)
      (by decide) (by omega : 2 * t < 16 * 2 * 64)
    unfold packedWords at hlt
    have hm0 := hout (682 + wordOffset 11 14 (2 * t)) (Or.inl (by omega))
    have hm1 := hout (682 + wordOffset 11 14 (2 * t) + 1) (Or.inl (by omega))
    dsimp only [promoBase] at hm0 hm1
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hm0 hm1
    exact (hot_def promoMem t (by omega)).trans (by
      rw [htoBase, hptr, hw14]
      exact readPacked_zero hm0 hm1)
  have how : ∀ p < 128, (extractFallback testSysL.mp promoMem).owner p = 0 := fun p hp => by
    simp only [FallbackState.owner, hfb0, show (extractFallback testSysL.mp promoMem).K = 64
      from rfl, Nat.zero_mul, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    exact hot0 p (hns ▸ hp)
  have hpr : ∀ p < 128, slotIoPairAt testSysL.io promoMem p = (p, 1) := fun p hp => by
    unfold promoMem
    simp only [slotIoPairAt, testSysL, directSlotIo, ↓reduceIte, arenaPairAt]
    exact Prod.ext (writeSeqPairs_pair le_rfl hp promoBase).1
      (writeSeqPairs_pair le_rfl hp promoBase).2
  have hwfPromo : Memory.WellFormed 14 promoS := by
    dsimp only [promoS]
    unfold promoMem
    refine writeSeqPairs_wf ⟨by decide, fun a => ?_⟩
    dsimp only [promoBase]
    split_ifs <;> decide
  exact ⟨hwfPromo, hout 2450 (by decide), hns, hfb0,
    ⟨by simpa only [hfb0, Nat.zero_mul] using Nat.zero_le _,
      by
        simp only [FallbackState.tailLen, hns, hfb0, Nat.zero_mul, Nat.sub_zero]
        exact le_rfl,
      fun _ hb => absurd (hfb0 ▸ hb) (Nat.not_lt_zero _),
      fun t ht => (hot0 t (by
        simpa only [FallbackState.tailLen, hns, hfb0, Nat.zero_mul, Nat.sub_zero] using ht)).symm ▸
        by decide⟩,
    by simpa only [testSysL, SlotIoLayout.StateInvWithSlack, directSlotIo, ↓reduceIte]
      using (by decide : 128 + 0 ≤ 128),
    how, hpr⟩

open Cslib.DataStructure.Dictionary.FeistelQuotient in
private theorem promoS_poolRefines :
    let fb := extractFallback testSysL.mp promoMem
    PoolItemsRefines 256 16 1 (fun _ => 0) 128 fb.owner (slotIoPairAt testSysL.io promoMem)
      (fun u => if u.val % 2 = 0 then some ⟨1, by decide⟩ else none) := by
  obtain ⟨_, _, _, _, _, _, how, hpr⟩ := promoS_facts
  have hbk0 : ∀ u : ℕ, feistelBucket 1 (fun _ => 0) u = u % 2 := fun u => by
    simp only [feistelBucket, keyLow, Nat.zero_mod, Nat.zero_xor, Nat.pow_one]
  refine ⟨fun p hp => by
      rw [how p hp, hpr p hp]
      dsimp only
      refine ⟨by decide, ⟨2 * p, by omega⟩, (hbk0 (2 * p)).trans (by omega), ?_⟩
      simp only [keyQuotient, Nat.pow_one]
      exact Nat.mul_div_right p (by decide),
    fun p₁ hp₁ p₂ hp₂ _ hq => by
      rw [hpr p₁ hp₁, hpr p₂ hp₂] at hq
      exact hq,
    fun u v => ?_⟩
  constructor
  · intro huv
    split_ifs at huv with hu0
    obtain rfl := Option.some.inj huv
    exact ⟨u.val / 2, by omega, (how _ (by omega)).trans ((hbk0 u.val).trans hu0).symm,
      (congrArg Prod.fst (hpr _ (by omega))).trans (by simp only [keyQuotient, Nat.pow_one]),
      congrArg Prod.snd (hpr _ (by omega))⟩
  · rintro ⟨p, hp, hbk, hq, hv⟩
    rw [how p hp, hbk0] at hbk
    rw [hpr p hp] at hq hv
    rw [ite_eq_left (hbk.symm : u.val % 2 = 0), Option.some.injEq]
    dsimp only at hv
    exact Fin.ext hv

/-- Short-tail no-op check (`tailLen = 1 < 128`). -/
example :
    (Memory.spec 14).clientState fbTestS (fbPromoteOneBlockProg testSysL) = fbTestS := by
  obtain ⟨_, _, hns0, hfb0, _, _, _, _⟩ := fbTestMem_facts
  have htl0 : (extractFallback testSysL.mp fbTestMem).tailLen = 1 := by
    simp only [FallbackState.tailLen, hns0, hfb0]
    decide
  exact (fbPromoteOneBlockProg_noop_spec (w := 14) (s₀ := fbTestS)
    (inFrontier_testSysL (fr := 2500) (by decide)).1 (by
      dsimp only [fbTestS]
      rw [htl0]
      decide)).post.2

/-- Concrete promotion witness for `fbPromoteOneBlockProg_spec` (`fullBlocks` `0 → 1`, `tailLen`
`128 → 64`), native `ExecBounded 14` (`¬Code.ReadsWidth`) `fbPromoteOneBlockProg` mutating memory
(`y.mem ≠ x.mem`), and sentinel `2450 ↦ 99` preservation. -/
example :
    let sPro := (Memory.spec 14).clientState promoS (fbPromoteOneBlockProg testSysL)
    (extractFallback testSysL.mp sPro.mem).fullBlocks = 1 ∧
    (extractFallback testSysL.mp sPro.mem).tailLen = 64 ∧ sPro.mem 2450 = 99 ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 27 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = promoMem ∧ x.regs fr = 2500 ∧
      x.regs ∘ src = WordEncoding.encode testSysL ∧
      ExecBounded 14 (y.regs fr) c x y
        (C * (memoryCost (fbPromoteOneBlockProg testSysL) (memoryState fr x) + 1)) ∧
      (extractFallback testSysL.mp y.mem).fullBlocks = 1 ∧ y.mem ≠ x.mem ∧ y.mem 2450 = 99 := by
  have hfr := inFrontier_testSysL (fr := 2500) (by decide)
  obtain ⟨hwf, h2450, hns, hfb, hval, hio, _⟩ := promoS_facts
  have htl : (extractFallback testSysL.mp promoMem).tailLen = 128 := by
    simp only [FallbackState.tailLen, hns, hfb]
    decide
  have hpro := fbPromoteOneBlockProg_spec (s₀ := promoS) hwf valid_testSysL hfr hval
    (by decide) (by
      rw [hfb]
      decide) (hns.symm ▸ hio) (hns.symm ▸ promoS_poolRefines)
    (by
      rw [htl]
      decide)
  obtain ⟨_, _, _, _, hfb', htl', _⟩ := hpro.post
  have hfb1 : (extractFallback testSysL.mp
      ((Memory.spec 14).clientState promoS (fbPromoteOneBlockProg testSysL)).mem).fullBlocks = 1 :=
    hfb'.trans (congrArg (· + 1) hfb)
  have htl1 : (extractFallback testSysL.mp
      ((Memory.spec 14).clientState promoS (fbPromoteOneBlockProg testSysL)).mem).tailLen = 64 :=
    htl'.trans (by
      rw [htl]
      decide)
  have h2450Out : 2450 ∉ testSysL.OwnsAddr := fun h =>
    absurd ((inFrontier_testSysL (fr := 2412) le_rfl).mem_owned_lt h) (by decide)
  obtain ⟨r, C, c, fr, src, _, x, y, hnw, _, hxm, hxf, hsrc, _, hy, hmemEq, _⟩ :=
    runNativeBounded realizesBounded_fbPromoteOneBlock (w := 14) (fr := 2500) (d := testSysL)
      (xMem := promoMem) (by decide) hwf.mem_fits (fun i => by fin_cases i <;> decide)
      ⟨valid_testSysL, hfr⟩ hpro.validHistory
  have hym : y.mem =
      ((Memory.spec 14).clientState promoS (fbPromoteOneBlockProg testSysL)).mem :=
    (congrArg Memory.State.mem hmemEq).trans (congrArg (fun st =>
      ((Memory.spec 14).clientState st (fbPromoteOneBlockProg testSysL)).mem)
      (Memory.State.ext hxm hxf))
  have hne : y.mem ≠ x.mem := fun h => (by decide : (1 : ℕ) ≠ 0)
    (hfb1.symm.trans ((congrArg (fun m => (extractFallback testSysL.mp m).fullBlocks)
      (hym.symm.trans (h.trans hxm))).trans hfb))
  exact ⟨hfb1, htl1, (hpro.modifies.2 2450 (by decide) h2450Out).trans h2450,
    r, C, c, fr, src, x, y, hnw, hxm, hxf, hsrc, hy,
    (congrArg (fun m => (extractFallback testSysL.mp m).fullBlocks) hym).trans hfb1, hne,
    (congrArg (fun m => m 2450) hym).trans
      ((hpro.modifies.2 2450 (by decide) h2450Out).trans h2450)⟩

/-- Direct checks for `fbMaybePromoteProg_spec` (empty no-op with `2450 ↦ 99`) and
`fbDemoteBlkProg_noop_spec` (`blk = 1 ≥ fullBlocks` on `fbTestS`). -/
example :
    let emptyMem : ℕ → ℕ := fun a => if a = 2450 then 99 else 0
    let sMp := (Memory.spec 14).clientState ⟨emptyMem, 2500⟩ (fbMaybePromoteProg testSysL)
    (extractFallback testSysL.mp sMp.mem).fullBlocks = 0 ∧ sMp.mem 2450 = 99 ∧
    (Memory.spec 14).clientState fbTestS (fbDemoteBlkProg (testSysL, 1)) = fbTestS := by
  let emptyMem : ℕ → ℕ := fun a => if a = 2450 then 99 else 0
  have hfr := inFrontier_testSysL (fr := 2500) (by decide)
  have h2450Out : 2450 ∉ testSysL.OwnsAddr := fun h =>
    absurd ((inFrontier_testSysL (fr := 2412) le_rfl).mem_owned_lt h) (by decide)
  have hwfE : Memory.WellFormed 14 ⟨emptyMem, 2500⟩ := ⟨by decide, fun a => by
    dsimp only [emptyMem]
    split_ifs <;> decide⟩
  have hioE : testSysL.io.StateInvWithSlack emptyMem 0 0 := by
    simpa only [testSysL, SlotIoLayout.StateInvWithSlack, directSlotIo, ↓reduceIte]
      using (by decide : 0 + 0 ≤ 128)
  have hmp := fbMaybePromoteProg_spec (U := 1) (V := 1) (bBits := 0) (hBkt := fun _ => 0)
    (s_abs := fun _ => none) hwfE valid_testSysL hfr
    ⟨by decide, by decide, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩ (fun _ => by decide) hioE
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩⟩
  obtain ⟨_, _, _, hnsE, _, _, hvalE', _, _, _, _⟩ := hmp.post
  have hblE : _ * 64 ≤ 0 := hnsE ▸ hvalE'.blocks_le
  obtain ⟨_, _, _, hfb1, _⟩ := fbTestMem_facts
  have hnoop := fbDemoteBlkProg_noop_spec (w := 14) (blk := 1) (s₀ := fbTestS) hfr.1
    (by
      dsimp only [fbTestS]
      rw [hfb1])
  exact ⟨(Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hblE)).resolve_right (by decide),
    (hmp.modifies.2 2450 (by decide) h2450Out).trans rfl, hnoop.post.2⟩

/-- Direct witness for `fbDemoteBlkProg_framed` and native `ExecBounded 14` (`¬Code.ReadsWidth`)
execution of `fbDemoteBlkProg` on `fbTestS` (`blk = 0`, `fullBlocks` `1 → 0`, `ownerTail 0 = 1`,
`slotIoPairAt ... 0 = (55, 9)`, `y.mem ≠ x.mem`, sentinel `2450 ↦ 99`). -/
example :
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 28 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = fbTestMem ∧ x.regs fr = 2500 ∧
      x.regs ∘ src = WordEncoding.encode (α := BlockPoolSysLayout × ℕ) (testSysL, 0) ∧
      ExecBounded 14 (y.regs fr) c x y
        (C * (memoryCost (fbDemoteBlkProg (testSysL, 0)) (memoryState fr x) + 1)) ∧
      (extractFallback testSysL.mp y.mem).fullBlocks = 0 ∧
      (extractFallback testSysL.mp y.mem).ownerTail 0 = 1 ∧
      slotIoPairAt testSysL.io y.mem 0 = (55, 9) ∧
      y.mem ≠ x.mem ∧ y.mem 2450 = 99 := by
  have hfr := inFrontier_testSysL (fr := 2500) (by decide)
  have h2450Out : 2450 ∉ testSysL.OwnsAddr := fun h =>
    absurd ((inFrontier_testSysL (fr := 2412) le_rfl).mem_owned_lt h) (by decide)
  obtain ⟨hwf, h2450, hns, hfb1, hio, howBlk, _, hpair0, _⟩ := fbTestMem_facts
  have htl8 : (extractFallback testSysL.mp fbTestMem).tailLen + 64 ≤ 8 * 2 * 64 := by
    unfold FallbackState.tailLen
    rw [hns, hfb1]
    decide
  have hdm := fbDemoteBlkProg_framed (s₀ := fbTestS) (blk := 0) hwf valid_testSysL hfr
    (hns.symm ▸ hfb1.symm ▸ by decide) (hfb1.symm ▸ by decide) htl8 (hfb1.symm ▸ by decide) hio
  obtain ⟨_, _, _, _, hdmFb, _, hdmLo, _, _, hdmArr, _, _⟩ := hdm.post
  obtain ⟨r, C, c, fr, src, _, x, y, hnw, _, hxm, hxf, hsrc, _, hy, hymEq, _⟩ :=
    runNativeBounded realizesBounded_fbDemoteBlk (w := 14) (fr := 2500) (d := (testSysL, 0))
      (xMem := fbTestMem) (by decide) hwf.mem_fits (fun i => by fin_cases i <;> decide)
      ⟨valid_testSysL, hfr⟩ hdm.validHistory
  have hym : y.mem = ((Memory.spec 14).clientState fbTestS (fbDemoteBlkProg (testSysL, 0))).mem :=
    (congrArg Memory.State.mem hymEq).trans
      (congrArg (fun st => ((Memory.spec 14).clientState st (fbDemoteBlkProg (testSysL, 0))).mem)
        (Memory.State.ext hxm hxf))
  have hyFb : (extractFallback testSysL.mp y.mem).fullBlocks = 0 :=
    (congrArg (fun m => (extractFallback testSysL.mp m).fullBlocks) hym).trans
      (hdmFb.trans (congrArg (· - 1) hfb1))
  have hob0 : (extractFallback testSysL.mp fbTestMem).ownerBlk 0 = 1 := by
    have h0 := howBlk 0 (by decide)
    rw [FallbackState.owner, hfb1, show (extractFallback testSysL.mp fbTestMem).K = 64 from rfl,
      ite_eq_left (by decide : 0 < 1 * 64)] at h0
    exact h0
  have hyP0 : slotIoPairAt testSysL.io y.mem 0 = (55, 9) := by
    have h0 := hdmArr 0 (hns.symm ▸ by decide)
    have hσ0 : swapRangeIdx (0 * testSysL.mp.K) ((1 - 1) * testSysL.mp.K) testSysL.mp.K 0 = 0 := by
      decide
    dsimp only [fbTestS] at h0
    rw [hfb1, hσ0] at h0
    exact (congrArg (fun m => slotIoPairAt testSysL.io m 0) hym).trans (h0.trans hpair0)
  exact ⟨r, C, c, fr, src, x, y, hnw, hxm, hxf, hsrc, hy, hyFb,
    (congrArg (fun m => (extractFallback testSysL.mp m).ownerTail 0) hym).trans
      ((hdmLo 0 (by decide)).trans hob0), hyP0,
    fun h => (by decide : (0 : ℕ) ≠ 1) (hyFb.symm.trans
      ((congrArg (fun m => (extractFallback testSysL.mp m).fullBlocks) (h.trans hxm)).trans hfb1)),
    (congrArg (fun m => m 2450) hym).trans
      ((hdm.modifies.2 2450 (by decide) h2450Out).trans h2450)⟩

/-- End-to-end promotion-then-demotion check using `fbDemoteBlkProg_spec` (`ValidWith 128` +
`PoolItemsRefines` preservation) on `promoS`. -/
example :
    let sPro := (Memory.spec 14).clientState promoS (fbPromoteOneBlockProg testSysL)
    let sDem := (Memory.spec 14).clientState sPro (fbDemoteBlkProg (testSysL, 0))
    (extractFallback testSysL.mp sDem.mem).fullBlocks = 0 ∧
    (extractFallback testSysL.mp sDem.mem).ValidWith 128 ∧
    PoolItemsRefines 256 16 1 (fun _ => 0) 128 (extractFallback testSysL.mp sDem.mem).owner
      (slotIoPairAt testSysL.io sDem.mem)
      (fun u => if u.val % 2 = 0 then some ⟨1, by decide⟩ else none) ∧
    sDem.mem 2450 = 99 := by
  have hfr := inFrontier_testSysL (fr := 2500) (by decide)
  obtain ⟨hwf, h2450, hns, hfb, hval, hio, _⟩ := promoS_facts
  have htl : (extractFallback testSysL.mp promoMem).tailLen = 128 := by
    simp only [FallbackState.tailLen, hns, hfb]
    decide
  have hpro := fbPromoteOneBlockProg_spec (s₀ := promoS) hwf valid_testSysL hfr hval
    (by decide) (by
      rw [hfb]
      decide) (hns.symm ▸ hio) (hns.symm ▸ promoS_poolRefines)
    (by
      rw [htl]
      decide)
  obtain ⟨_, hwf₁, hfr₁, hns₁, hfb₁, htl₁, hval₁, hio₁, href₁, _, _⟩ := hpro.post
  have hfbEq : (extractFallback testSysL.mp
      ((Memory.spec 14).clientState promoS (fbPromoteOneBlockProg testSysL)).mem).fullBlocks = 1 :=
    hfb₁.trans (congrArg (· + 1) hfb)
  have htlPlus : (extractFallback testSysL.mp ((Memory.spec 14).clientState promoS
      (fbPromoteOneBlockProg testSysL)).mem).tailLen + testSysL.mp.K ≤ 128 := by
    rw [htl₁, htl]
    decide
  have hdm := fbDemoteBlkProg_spec (blk := 0) hwf₁ valid_testSysL (hfr₁ ▸ hfr) hval₁ (by decide)
    (by
      rw [hfbEq]
      decide) htlPlus (by
      rw [hfbEq]
      decide) (hns₁.symm ▸ hio₁) (hns₁.symm ▸ href₁)
  obtain ⟨_, _, _, hns₂, hfb₂, hval₂, _, href₂, _, _⟩ := hdm.post
  have h2450Out : 2450 ∉ testSysL.OwnsAddr := fun h =>
    absurd ((inFrontier_testSysL (fr := 2412) le_rfl).mem_owned_lt h) (by decide)
  exact ⟨hfb₂.trans (congrArg (· - 1) hfbEq), hval₂, (hns₁.trans hns).symm ▸ href₂,
    (hdm.modifies.2 2450 (hfr₁ ▸ by decide) h2450Out).trans
      ((hpro.modifies.2 2450 (by decide) h2450Out).trans h2450)⟩

private def drainDelMem : ℕ → ℕ :=
  fun a => if a = 2450 then 99 else if a = 0 then 1 else 0

private def drainUndoMem : ℕ → ℕ :=
  fun a => if a = 2450 then 99 else if a = 2 then 1 else 0

private def undoTestBpL : BlockPoolLayout :=
  { M := 1, K := 64, maxSlabs := 1, maxBlks := 3, bktStride := 16, ptrBits := 14, w := 14,
    hdrBase := 0, bktMetaBase := 8, slabOfBase := 26, tailRingBase := 29,
    blkBase := 431, tailOwnerBase := 445 }

private def undoTestL : BlockPoolSysLayout :=
  ⟨undoTestBpL, directSlotIo 14 8 6 128 1480⟩

private def undoPool : BlockPoolState where
  M := 1
  K := 64
  maxSlabs := 1
  nSide := 128
  q _ := 0
  r _ := 128
  head _ := 0
  actCode _ := 0
  actBlk _ := 0
  slabOf _ _ := 0
  tailRing _ rk := rk
  blkTag _ := 0
  blkMeta1 P := P
  blkMeta2 P := P
  unresLen := 2
  unresStack i := i
  tbHighWater := 3
  freeTbTop := 0
  freeTbStack _ := 0
  tbPhysBlk tb := tb
  tailOwnerBkt _ := 0
  tailOwnerRing t := t
  topSwapAct := 1
  topSwapSrc := 0
  topSwapDst := 1
  topSwapCur := 1

private def undoTestMem (a : ℕ) : ℕ :=
  if a = 0 then 128
  else if a = 1 then 2
  else if a = 2 then 3
  else if a = 4 then 1
  else if a = 6 then 1
  else if a = 7 then 1
  else if a = 9 then 128
  else if 29 ≤ a ∧ a < 413 then a - 29
  else if 413 ≤ a ∧ a < 429 then if (a - 413) % 2 = 1 then (a - 413) / 2 else 0
  else if 431 ≤ a ∧ a < 443 then if (a - 431) % 4 = 0 then 0 else (a - 431) / 4
  else if 445 ≤ a ∧ a < 1469 then if (a - 445) % 2 = 0 then 0 else (a - 445) / 2
  else if 1480 ≤ a ∧ a < 1608 then
    let p := a - 1480
    (if p = 0 then 64 else if p = 64 then 0 else p) + 256
  else if a = 2450 then 99
  else 0

private theorem undoTestMem_lt (a : ℕ) : undoTestMem a < 2 ^ 14 := by
  unfold undoTestMem
  by_cases h1 : a < 10
  · interval_cases a <;> decide
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  by_cases h2 : 29 ≤ a ∧ a < 413
  · rw [ite_eq_left h2]
    omega
  rw [ite_eq_right h2]
  by_cases h3 : 413 ≤ a ∧ a < 429
  · rw [ite_eq_left h3]
    split_ifs <;> omega
  rw [ite_eq_right h3]
  by_cases h4 : 431 ≤ a ∧ a < 443
  · rw [ite_eq_left h4]
    split_ifs <;> omega
  rw [ite_eq_right h4]
  by_cases h5 : 445 ≤ a ∧ a < 1469
  · rw [ite_eq_left h5]
    split_ifs <;> omega
  rw [ite_eq_right h5]
  by_cases h6 : 1480 ≤ a ∧ a < 1608
  · rw [ite_eq_left h6]
    dsimp only
    split_ifs <;> omega
  rw [ite_eq_right h6]
  split_ifs <;> omega

private theorem undoTestL_valid : undoTestL.Valid 14 := by
  have hbp : undoTestBpL.Valid 14 := by
    refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, ?_, ?_⟩
    · dsimp only [undoTestBpL, BlockPoolLayout.endOf, BlockPoolLayout.tailRingCap, packedWords]
      exact undoTestBpL.hdisj_of_le (by decide) (by decide) (by decide) (by decide) (by decide)
    · dsimp only [undoTestBpL, BlockPoolLayout.endOf, BlockPoolLayout.tailRingCap, packedWords]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  refine BlockPoolSysLayout.Valid.of_ico hbp
    { hw := by decide
      hwEq := rfl
      hqBits := by decide
      hvBits := by decide
      hsplit := fun _ hs => absurd rfl hs
      hpaged := fun h => absurd rfl h }
    (lo := 0) (hi := 1471) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (Set.disjoint_left.mpr fun a ha₁ ha₂ => by
      simp only [SlotIoLayout.ownedSet, directSlotIo, PageArenaLayout.itemSet, Set.mem_Ico,
        ↓reduceIte, packedWords] at ha₁ ha₂
      omega)

private theorem undoTestL_inFrontier : undoTestL.inFrontier 2500 := by
  refine ⟨fun a ha => ?_, ?_⟩
  · simp only [BlockPoolLayout.footprint, Set.mem_union] at ha
    rcases ha with ((((h | h) | h) | h) | h) | h <;>
      simp only [undoTestL, undoTestBpL, BlockPoolLayout.hdrReg, BlockPoolLayout.bktMetaReg,
        BlockPoolLayout.slabOfReg, BlockPoolLayout.tailRingReg, BlockPoolLayout.blkReg,
        BlockPoolLayout.tailOwnerReg, BlockPoolLayout.reg, BlockPoolLayout.endOf,
        BlockPoolLayout.tailRingCap, packedWords, Set.mem_Ico] at h <;> omega
  · simp only [undoTestL, SlotIoLayout.inFrontier, directSlotIo, ↓reduceIte]
    decide

private theorem undoPool_coreValid : undoPool.CoreValid := by
  refine ⟨by decide, by decide, fun b hb => ?_, fun _ _ => Nat.zero_lt_succ 2, rfl,
    fun _ hi => ⟨hi, rfl, rfl⟩, fun _ hP _ => ⟨hP, rfl⟩,
    fun _ _ _ hvp => absurd hvp (Nat.not_lt_zero _), fun _ _ h => absurd h Nat.zero_ne_one,
    fun _ _ h => absurd rfl h, fun _ _ h => absurd h (by decide : (0 : ℕ) ≠ 2),
    ⟨fun _ hP _ => ⟨Nat.lt_of_le_of_lt hP (by decide : undoPool.bFull < 3), rfl⟩,
      fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _),
      by decide, by decide⟩,
    le_rfl, fun _ => by decide, fun b hb k _ hk => ?_, fun P hP off hoff hlim _ => ?_⟩
  · obtain rfl := Nat.lt_one_iff.mp hb
    decide
  · obtain rfl := Nat.lt_one_iff.mp hb
    dsimp only [undoPool, BlockPoolState.bFull, BlockPoolState.actCur] at hk ⊢
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : k < 384)]
    refine ⟨by omega, by omega, rfl, Or.inl ⟨rfl, Or.inl (by omega)⟩, rfl, rfl⟩
  · have hP2 : P < 2 := hlim.elim id fun h => absurd h (Nat.not_lt_zero _)
    dsimp only [undoPool, BlockPoolState.actCur, circOffset] at hoff ⊢
    rw [ite_eq_left (rfl : (0 : ℕ) = 0), ite_eq_right (by decide : 6 * 64 ≠ 0),
      Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by decide, by omega, by omega, by omega, rfl⟩

private theorem undoTest_rd (base idx : ℕ) :
    readPacked base undoTestBpL.ptrBits undoTestBpL.w undoTestMem idx =
      undoTestMem (base + idx) := by
  change readPacked base 14 14 undoTestMem idx = undoTestMem (base + idx)
  have hwo : wordOffset 14 14 idx = idx := by
    unfold wordOffset
    rw [Nat.mul_div_cancel _ (by decide), Nat.mul_comm _ 14, Nat.div_add_mod]
  have hbo : bitOffset 14 14 idx = 0 := by
    unfold bitOffset
    rw [Nat.mul_mod_left]
  rw [readPacked, hwo, hbo, readBitSlice]
  simp only [Nat.sub_zero, min_self, Nat.sub_self, Nat.pow_zero, Nat.shiftRight_zero,
    Nat.and_zero, Nat.zero_shiftLeft, Nat.xor_zero, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (undoTestMem_lt _)]

private theorem undoPool_liveTail_lt {t : ℕ} (ht : undoPool.LiveTail t) : t < 128 := by
  obtain ⟨b, hb, k, -, hk, hEq⟩ := ht
  dsimp only [undoPool, BlockPoolState.actCur] at hb hk hEq
  obtain rfl := Nat.lt_one_iff.mp hb
  rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : k < 384)] at hEq
  omega

private theorem undoTestMem_445 {x : ℕ} (hx : x < 1024) :
    undoTestMem (445 + x) = if x % 2 = 0 then 0 else x / 2 := by
  unfold undoTestMem
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

private theorem undoTest_rep : BlockPoolRep undoTestBpL undoPool undoTestMem := by
  refine
    { M_eq := rfl, K_eq := rfl, maxSlabs_eq := rfl, nSide_lt := by decide, nSide_fits := by decide,
      hdr_nSide := rfl, hdr_unresLen := rfl, hdr_tbHighWater := rfl, hdr_freeTbTop := rfl,
      hdr_topSwapAct := rfl, hdr_topSwapSrc := rfl, hdr_topSwapDst := rfl, hdr_topSwapCur := rfl,
      bkt_q := fun b hb => ?_, bkt_r := fun b hb => ?_, bkt_head := fun b hb => ?_,
      bkt_actCode := fun b hb => ?_, bkt_actBlk := fun _ _ h => absurd rfl h,
      bkt_slabOf := fun _ _ _ hvp => absurd hvp (Nat.not_lt_zero _),
      bkt_tailRing := fun b hb k _ hk => ?_,
      blkTag := fun P hP => ?_, blkMeta1 := fun P hP => ?_, blkMeta2 := fun P hP => ?_,
      unresStack := fun i hi => ?_, freeTbStack := fun _ hi => absurd hi (Nat.not_lt_zero _),
      tbPhysBlk := fun P hP _ => ?_, tailOwnerBkt := fun t ht => ?_,
      tailOwnerRing := fun t ht => ?_ }
  · rw [Nat.lt_one_iff.mp hb, BlockPoolLayout.rdBktMeta, undoTest_rd]
    decide
  · rw [Nat.lt_one_iff.mp hb, BlockPoolLayout.rdBktMeta, undoTest_rd]
    decide
  · rw [Nat.lt_one_iff.mp hb, BlockPoolLayout.rdBktMeta, undoTest_rd]
    decide
  · rw [Nat.lt_one_iff.mp hb, BlockPoolLayout.rdBktMeta, undoTest_rd]
    decide
  · obtain rfl := Nat.lt_one_iff.mp hb
    rw [BlockPoolLayout.rdTailRing, undoTest_rd]
    dsimp only [undoPool, undoTestBpL] at hk ⊢
    rw [Nat.zero_add, Nat.zero_add, show 6 * 64 = 384 from rfl,
      Nat.mod_eq_of_lt (by omega : k < 384)]
    unfold undoTestMem
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]
    exact Nat.add_sub_cancel_left 29 k
  · have hP2 : P ≤ 2 := hP
    rw [BlockPoolLayout.rdBlkTag, undoTest_rd]
    interval_cases P <;> decide
  · have hP2 : P < 2 := hP
    rw [BlockPoolLayout.rdBlkMeta1, undoTest_rd]
    interval_cases P <;> decide
  · have hP2 : P ≤ 2 := hP
    rw [BlockPoolLayout.rdBlkMeta2, undoTest_rd]
    interval_cases P <;> decide
  · have hi2 : i < 2 := hi
    rw [BlockPoolLayout.rdUnresStack, undoTest_rd]
    interval_cases i <;> decide
  · have hP2 : P ≤ 2 := hP
    rw [BlockPoolLayout.rdTbPhysBlk, undoTest_rd]
    interval_cases P <;> decide
  · have ht' := undoPool_liveTail_lt ht
    rw [BlockPoolLayout.rdTailOwnerBkt, undoTest_rd,
      show undoTestBpL.tailOwnerBase = 445 from rfl,
      undoTestMem_445 (by omega : 2 * t < 1024), Nat.mul_mod_right, ite_eq_left rfl]
    rfl
  · have ht' := undoPool_liveTail_lt ht
    rw [BlockPoolLayout.rdTailOwnerRing, undoTest_rd,
      show undoTestBpL.tailOwnerBase = 445 from rfl,
      undoTestMem_445 (by omega : 2 * t + 1 < 1024), Nat.mul_add_mod, ite_eq_right (by decide),
      Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by decide), Nat.add_zero]
    rfl

private theorem undoTest_pair {p : ℕ} (hp : p < 128) :
    slotIoPairAt undoTestL.io undoTestMem p =
      (if p = 0 then 64 else if p = 64 then 0 else p, 1) := by
  have hwq : wOffQ 8 6 14 p = p ∧ bOffQ 8 6 14 p = 0 := by
    have h1 := wOffQ_mul_add_bOffQ (q_bits := 8) (v_bits := 6) (w := 14) (d := p)
    have h2 : bOffQ 8 6 14 p < 14 := bOffQ_lt (by decide)
    omega
  have hwv : wOffV 8 6 14 p = p ∧ bOffV 8 6 14 p = 8 := by
    have h1 := wOffV_mul_add_bOffV (q_bits := 8) (v_bits := 6) (w := 14) (d := p)
    have h2 : bOffV 8 6 14 p < 14 := bOffV_lt (by decide)
    omega
  have hmem : undoTestMem (1480 + p) = (if p = 0 then 64 else if p = 64 then 0 else p) + 256 := by
    unfold undoTestMem
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩,
      Nat.add_sub_cancel_left]
  simp only [slotIoPairAt, undoTestL, directSlotIo, ↓reduceIte, arenaPairAt, pairQuotAt,
    pairValAt, hwq.1, hwq.2, hwv.1, hwv.2, readBitSlice, hmem]
  rw [show min 8 (14 - 0) = 8 from rfl, show (8 : ℕ) - 8 = 0 from rfl,
    show min 6 (14 - 8) = 6 from rfl, show (6 : ℕ) - 6 = 0 from rfl,
    Nat.pow_zero, Nat.sub_self, Nat.and_zero, Nat.zero_shiftLeft, Nat.xor_zero,
    Nat.shiftRight_zero, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]
  refine Prod.ext ?_ ?_
  · rw [show (2 : ℕ) ^ 8 = 256 from rfl, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by split_ifs <;> omega)]
  · rw [show (2 : ℕ) ^ 8 = 256 from rfl, show (2 : ℕ) ^ 6 = 64 from rfl,
      Nat.add_div_right _ (by decide), Nat.div_eq_of_lt (by split_ifs <;> omega), Nat.zero_add]
    dsimp only
    decide

private theorem undoTest_refines :
    PoolItemsRefines 128 2 0 (fun _ => 0) 128 (fun p => (undoPool.ownerOf p).1)
      (slotIoPairAt undoTestL.io undoTestMem) (fun _ => some ⟨1, by decide⟩) := by
  have how : ∀ p, (undoPool.ownerOf p).1 = 0 := fun p => by
    unfold BlockPoolState.ownerOf BlockPoolState.ownerOfTail
    dsimp only [undoPool]
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  refine ⟨fun p hp => ⟨(congrArg Prod.snd (undoTest_pair hp)).symm ▸ (by decide : 1 < 2),
      ⟨if p = 0 then 64 else if p = 64 then 0 else p, by split_ifs <;> omega⟩,
      by simp only [how, Dictionary.FeistelQuotient.feistelBucket,
        Dictionary.FeistelQuotient.keyLow, Nat.pow_zero, Nat.mod_one, Nat.zero_xor], ?_⟩,
    fun p₁ h1 p₂ h2 _ he2 => ?_, fun u v => ?_⟩
  · rw [congrArg Prod.fst (undoTest_pair hp)]
    simp only [Dictionary.FeistelQuotient.keyQuotient, Nat.pow_zero, Nat.div_one]
  · rw [congrArg Prod.fst (undoTest_pair h1), congrArg Prod.fst (undoTest_pair h2)] at he2
    split_ifs at he2 <;> omega
  · fin_cases v
    · refine ⟨fun h => absurd h (by decide), fun ⟨p, hp, _, _, h2⟩ => ?_⟩
      rw [congrArg Prod.snd (undoTest_pair hp)] at h2
      dsimp only at h2
      exact absurd h2 (by decide)
    · let q : ℕ := if u.val = 0 then 64 else if u.val = 64 then 0 else u.val
      have hq : q < 128 := by
        dsimp only [q]
        split_ifs <;> omega
      refine ⟨fun _ => ⟨q, hq, by simp only [how, Dictionary.FeistelQuotient.feistelBucket,
          Dictionary.FeistelQuotient.keyLow, Nat.pow_zero, Nat.mod_one, Nat.zero_xor],
        ?_, congrArg Prod.snd (undoTest_pair hq)⟩, fun _ => rfl⟩
      rw [congrArg Prod.fst (undoTest_pair hq)]
      simp only [Dictionary.FeistelQuotient.keyQuotient, Nat.pow_zero, Nat.div_one, q]
      by_cases h0 : u.val = 0
      · rw [h0]
        decide
      by_cases h64 : u.val = 64
      · rw [h64]
        decide
      simp only [h0, h64, ↓reduceIte]

private theorem drain_io (m : ℕ → ℕ) {n : ℕ} (hn : n ≤ 128) :
    testSysL.io.StateInvWithSlack m n 0 := by
  simp only [testSysL, SlotIoLayout.StateInvWithSlack, directSlotIo, ↓reduceIte]
  exact hn

private theorem drain_fits (k c : ℕ) (hc : c < 2 ^ 14) (a : ℕ) :
    (if a = 2450 then 99 else if a = k then c else 0) < 2 ^ 14 := by
  split_ifs <;> omega

/-- End-to-end native `ExecBounded 14` (`¬Code.ReadsWidth`) witness for `fbDeleteSlotProg`
deleting the sole live tail slot (`nSide: 1 → 0`, `y.mem ≠ x.mem`, sentinel `2450 ↦ 99`). -/
example :
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 28 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = drainDelMem ∧ x.regs fr = 2500 ∧
      x.regs ∘ src = WordEncoding.encode (α := BlockPoolSysLayout × ℕ) (testSysL, 0) ∧
      ExecBounded 14 (y.regs fr) c x y
        (C * (memoryCost (fbDeleteSlotProg (testSysL, 0)) (memoryState fr x) + 1)) ∧
      (extractFallback testSysL.mp y.mem).nSide = 0 ∧
      y.mem ≠ x.mem ∧ y.mem 2450 = 99 := by
  have hfr := inFrontier_testSysL (fr := 2500) (by decide)
  have h2450Out : 2450 ∉ testSysL.OwnsAddr :=
    fun h => absurd ((inFrontier_testSysL (fr := 2412) le_rfl).mem_owned_lt h) (by decide)
  have hwf : Memory.WellFormed 14 ⟨drainDelMem, 2500⟩ := ⟨by decide, drain_fits 0 1 (by decide)⟩
  have how0 : (extractFallback testSysL.mp drainDelMem).ownerTail 0 = 0 := readPacked_zero rfl rfl
  have hpair0 : slotIoPairAt testSysL.io drainDelMem 0 = (0, 0) :=
    Prod.ext (readBitSlice_zero rfl rfl) (readBitSlice_zero rfl rfl)
  have hfb0 : Dictionary.FeistelQuotient.feistelBucket 0 (fun _ => 0) 0 = 0 := by decide
  have href : PoolItemsRefines 1 1 0 (fun _ => 0) 1
      (extractFallback testSysL.mp drainDelMem).owner (slotIoPairAt testSysL.io drainDelMem)
      (fun _ => some 0) :=
    ⟨fun p hp => (Nat.lt_one_iff.mp hp).symm ▸ ⟨(congrArg Prod.snd hpair0).symm ▸
      Nat.zero_lt_one, 0, hfb0.trans how0.symm, (congrArg Prod.fst hpair0).symm⟩,
     fun p₁ h1 p₂ h2 _ _ => (Nat.lt_one_iff.mp h1).trans (Nat.lt_one_iff.mp h2).symm,
     fun u v => by
       obtain rfl := Fin.eq_zero u
       obtain rfl := Fin.eq_zero v
       exact ⟨fun _ => ⟨0, by decide, how0.trans hfb0.symm, congrArg Prod.fst hpair0,
         congrArg Prod.snd hpair0⟩, fun _ => rfl⟩⟩
  have hdel := fbDeleteSlotProg_spec (s₀ := ⟨drainDelMem, 2500⟩) (hitP := 0)
    hwf valid_testSysL hfr
    ⟨by decide, by decide, fun _ h => absurd h (Nat.not_lt_zero _),
      fun t ht => (Nat.lt_one_iff.mp ht).symm ▸ how0.symm ▸ (by decide : 0 < 2)⟩
    (fun h => absurd h (by decide)) (drain_io drainDelMem (by decide)) href
    (by decide) ⟨0, Nat.zero_lt_one⟩ (how0.trans hfb0.symm) (congrArg Prod.fst hpair0)
  dsimp only at hdel
  obtain ⟨r, C, c, fr, src, _, x, y, hnw, _, hxm, hxf, hsrc, _, hy, hymEq, _⟩ :=
    runNativeBounded realizesBounded_fbDeleteSlot (w := 14) (fr := 2500) (d := (testSysL, 0))
      (xMem := drainDelMem) (by decide) hwf.mem_fits (fun i => by fin_cases i <;> decide)
      ⟨valid_testSysL, hfr⟩ hdel.validHistory
  have hym : y.mem =
      ((Memory.spec 14).clientState ⟨drainDelMem, 2500⟩ (fbDeleteSlotProg (testSysL, 0))).mem :=
    (congrArg Memory.State.mem hymEq).trans
      (congrArg (fun st => ((Memory.spec 14).clientState st (fbDeleteSlotProg (testSysL, 0))).mem)
        (Memory.State.ext hxm hxf))
  obtain ⟨_, _, _, hns', _, _, _, _⟩ := hdel.post
  have hyNs := (congrArg (fun m => (extractFallback testSysL.mp m).nSide) hym).trans hns'
  exact ⟨r, C, c, fr, src, x, y, hnw, hxm, hxf, hsrc, hy, hyNs,
    fun h => (by decide : (0 : ℕ) ≠ 1) (hyNs.symm.trans
      (congrArg (fun m => (extractFallback testSysL.mp m).nSide) (h.trans hxm))),
    (congrArg (fun m => m 2450) hym).trans (hdel.modifies.2 2450 (by decide) h2450Out)⟩

private theorem emptyUndo_rep :
    BlockPoolRep testSysL.mp (BlockPoolState.empty 2 64 2) drainUndoMem :=
  BlockPoolRep.of_zero valid_testSysL.mp_valid (fun a ha hne => by
    have hlt := (inFrontier_testSysL (fr := 2412) le_rfl).mem_owned_lt (Or.inl ha)
    dsimp only [drainUndoMem]
    rw [ite_eq_right (by omega), ite_eq_right (show a ≠ 2 from hne)]) rfl

private theorem undoTest_io : undoTestL.io.StateInvWithSlack undoTestMem 128 0 := by
  simp only [undoTestL, SlotIoLayout.StateInvWithSlack, directSlotIo, ↓reduceIte]
  decide

private theorem undoTest_not_owns {a : ℕ} (ha : 1610 ≤ a) : a ∉ undoTestL.OwnsAddr := fun hm => by
  simp only [BlockPoolSysLayout.OwnsAddr, BlockPoolLayout.footprint, BlockPoolLayout.hdrReg,
    BlockPoolLayout.bktMetaReg, BlockPoolLayout.slabOfReg, BlockPoolLayout.tailRingReg,
    BlockPoolLayout.blkReg, BlockPoolLayout.tailOwnerReg, BlockPoolLayout.reg,
    BlockPoolLayout.endOf, BlockPoolLayout.tailRingCap, SlotIoLayout.ownedSet, directSlotIo,
    PageArenaLayout.itemSet, undoTestL, undoTestBpL, packedWords, Set.mem_union, Set.mem_Ico,
    ↓reduceIte] at hm
  omega

/-- End-to-end check for `fbUndoTopSwapProg` on idle `BlockPoolState.empty` together with a
native `ExecBounded 14` (`¬Code.ReadsWidth`) rollback witness on active `topSwapAct = 1` state
`undoPool` (`hdrBase + 4: 1 → 0`, `PoolItemsRefines` item `(0, 1)` preserved, `y.mem ≠ x.mem`,
sentinel `2450 ↦ 99`). -/
example :
    ((Memory.spec 14).clientState ⟨drainUndoMem, 2500⟩
      (fbUndoTopSwapProg testSysL)).mem 2450 = 99 ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 27 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = undoTestMem ∧ x.regs fr = 2500 ∧
      x.regs ∘ src = WordEncoding.encode (α := BlockPoolSysLayout) undoTestL ∧
      ExecBounded 14 (y.regs fr) c x y
        (C * (memoryCost (fbUndoTopSwapProg undoTestL) (memoryState fr x) + 1)) ∧
      y.mem 4 = 0 ∧ (∃ p < 128, slotIoPairAt undoTestL.io y.mem p = (0, 1)) ∧
      y.mem ≠ x.mem ∧ y.mem 2450 = 99 := by
  have h2450Test : 2450 ∉ testSysL.OwnsAddr :=
    fun h => absurd ((inFrontier_testSysL (fr := 2412) le_rfl).mem_owned_lt h) (by decide)
  have hun0 := fbUndoTopSwapProg_spec (U := 1) (V := 1) (bBits := 0) (hBkt := fun _ => 0)
    (s_abs := fun _ => none) (s₀ := ⟨drainUndoMem, 2500⟩)
    ⟨by decide, drain_fits 2 1 (by decide)⟩ valid_testSysL
    (inFrontier_testSysL (fr := 2500) (by decide))
    (BlockPoolState.empty_coreValid (by decide) (by decide)) emptyUndo_rep
    (drain_io drainUndoMem (by decide)) (PoolItemsRefines.empty 1 1 0 _ _ _)
  have hwfU : Memory.WellFormed 14 ⟨undoTestMem, 2500⟩ := ⟨by decide, undoTestMem_lt⟩
  have hun1 := fbUndoTopSwapProg_spec (U := 128) (V := 2) (bBits := 0) (slack := 0)
    (hBkt := fun _ => 0) (s_abs := fun _ => some ⟨1, by decide⟩) (s₀ := ⟨undoTestMem, 2500⟩)
    hwfU undoTestL_valid undoTestL_inFrontier undoPool_coreValid undoTest_rep
    undoTest_io undoTest_refines
  obtain ⟨r, C, c, fr, src, _, x, y, hnw, _, hxm, hxf, hsrc, _, hy, hymEq, _⟩ :=
    runNativeBounded realizesBounded_fbUndoTopSwap (w := 14) (fr := 2500) (d := undoTestL)
      (xMem := undoTestMem) (by decide) hwfU.mem_fits (fun i => by fin_cases i <;> decide)
      ⟨undoTestL_valid, undoTestL_inFrontier⟩ hun1.validHistory
  have hym : y.mem =
      ((Memory.spec 14).clientState ⟨undoTestMem, 2500⟩ (fbUndoTopSwapProg undoTestL)).mem :=
    (congrArg Memory.State.mem hymEq).trans
      (congrArg (fun st => ((Memory.spec 14).clientState st (fbUndoTopSwapProg undoTestL)).mem)
        (Memory.State.ext hxm hxf))
  obtain ⟨_, _, _, _, hrep', _, href', _⟩ := hun1.post
  have hy4 : y.mem 4 = 0 := (congrArg (fun m => m 4) hym).trans hrep'.hdr_topSwapAct
  obtain ⟨p, hp, _, hq, hv⟩ := (href'.models ⟨0, by decide⟩ ⟨1, by decide⟩).mp rfl
  have hyP : slotIoPairAt undoTestL.io y.mem p = (0, 1) :=
    Prod.ext ((congrArg (fun m => (slotIoPairAt undoTestL.io m p).1) hym).trans hq)
      ((congrArg (fun m => (slotIoPairAt undoTestL.io m p).2) hym).trans hv)
  exact ⟨hun0.modifies.2 2450 (by decide) h2450Test, r, C, c, fr, src, x, y, hnw, hxm, hxf, hsrc,
    hy, hy4, ⟨p, hp, hyP⟩, fun h => (by decide : (0 : ℕ) ≠ 1) (hy4.symm.trans
      (congrArg (fun m => m 4) (h.trans hxm))),
    (congrArg (fun m => m 2450) hym).trans
      (hun1.modifies.2 2450 (by decide) (undoTest_not_owns (by decide)))⟩

/-- Native `ExecBounded 14` (`¬Code.ReadsWidth`) witness for `fbCompactPureProg` on `testSysL`
(`empty` pool, `sPure = 0`, sentinel `2450 ↦ 99` preserved). -/
example :
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 27 → Fin r)
      (out : Fin 1 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = drainUndoMem ∧ x.regs fr = 2500 ∧
      x.regs ∘ src = WordEncoding.encode (α := BlockPoolSysLayout) testSysL ∧
      ExecBounded 14 (y.regs fr) c x y
        (C * (memoryCost (fbCompactPureProg testSysL) ⟨drainUndoMem, 2500⟩ + 1)) ∧
      y.regs (out 0) = 0 ∧ y.mem 2450 = 99 := by
  have hwf : Memory.WellFormed 14 ⟨drainUndoMem, 2500⟩ :=
    ⟨by decide, drain_fits 2 1 (by decide)⟩
  have hfr := inFrontier_testSysL (fr := 2500) (by decide)
  have hcp := fbCompactPureProg_spec (U := 1) (V := 1) (bBits := 0) (slack := 0)
    (hBkt := fun _ => 0) (s_abs := fun _ => none) (L := testSysL)
    (bp := BlockPoolState.empty 2 64 2) (s₀ := ⟨drainUndoMem, 2500⟩) hwf valid_testSysL hfr
    (BlockPoolState.empty_coreValid (by decide) (by decide)) emptyUndo_rep
    (drain_io drainUndoMem (by decide)) (PoolItemsRefines.empty 1 1 0 _ _ _)
  obtain ⟨r, C, c, fr, src, out, x, y, hnw, _, hxm, hxf, hsrc, _, hy, hymEq, hres⟩ :=
    runNativeBounded realizesBounded_fbCompactPure (w := 14) (fr := 2500) (d := testSysL)
      (xMem := drainUndoMem) (by decide) hwf.mem_fits (fun i => by fin_cases i <;> decide)
      ⟨valid_testSysL, hfr⟩ hcp.validHistory
  have hst : memoryState fr x = ⟨drainUndoMem, 2500⟩ := Memory.State.ext hxm hxf
  obtain ⟨_, hc, _⟩ := hcp.post
  have hs0 : (Memory.spec 14).clientResult ⟨drainUndoMem, 2500⟩ (fbCompactPureProg testSysL) = 0 :=
    Nat.eq_zero_of_le_zero hc.sPure_le
  let ⟨_, _, _, _, hblk_fp, _⟩ := testSysL.mp.reg_sub_fp
  have h2450 : 2450 ∉ (testSysL.mp.blkReg ∪ testSysL.io.ownedSet) := fun hm =>
    absurd ((inFrontier_testSysL (fr := 2412) le_rfl).mem_owned_lt
      (hm.elim (fun hb => Or.inl (hblk_fp hb)) Or.inr)) (by decide)
  exact ⟨r, C, c, fr, src, out, x, y, hnw, hxm, hxf, hsrc, hst ▸ hy,
    (hres 0).trans (congrArg (fun n => WordEncoding.encode n 0) (hst ▸ hs0)),
    (congrArg (fun st => st.mem 2450) (hymEq.trans (congrArg (fun st =>
      (Memory.spec 14).clientState st (fbCompactPureProg testSysL)) hst))).trans
      (hcp.modifies.2 2450 (by decide) h2450)⟩

/-- Native `ExecBounded 14` (`¬Code.ReadsWidth`) witness for `enterFallbackSysProg` on `testSysL`
(`empty` pool, `modeAddr = 2420: 0 → 1`, `FallbackState.Valid`, `y.mem ≠ x.mem`,
sentinel `2450 ↦ 99` preserved). -/
example :
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 28 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = drainUndoMem ∧ x.regs fr = 2500 ∧
      x.regs ∘ src = WordEncoding.encode (α := BlockPoolSysLayout × ℕ) (testSysL, 2420) ∧
      ExecBounded 14 (y.regs fr) c x y
        (C * (memoryCost (enterFallbackSysProg (testSysL, 2420)) ⟨drainUndoMem, 2500⟩ + 1)) ∧
      y.mem 2420 = 1 ∧ (extractFallback testSysL.mp y.mem).nSide = 0 ∧
      (extractFallback testSysL.mp y.mem).Valid ∧ y.mem ≠ x.mem ∧ y.mem 2450 = 99 := by
  have hwf : Memory.WellFormed 14 ⟨drainUndoMem, 2500⟩ :=
    ⟨by decide, drain_fits 2 1 (by decide)⟩
  have hfr := inFrontier_testSysL (fr := 2500) (by decide)
  have hlt : ∀ a ∈ testSysL.OwnsAddr, a < 2412 :=
    fun _ ha => (inFrontier_testSysL (fr := 2412) le_rfl).mem_owned_lt ha
  have hen := enterFallbackSysProg_framedTriple (U := 1) (V := 1) (bBits := 0) (slack := 0)
    (hBkt := fun _ => 0) (s_abs := fun _ => none) (L := testSysL) (modeAddr := 2420)
    (bp := BlockPoolState.empty 2 64 2) (s₀ := ⟨drainUndoMem, 2500⟩) hwf valid_testSysL hfr
    (by decide) (fun h => absurd (hlt 2420 h) (by decide))
    (BlockPoolState.empty_coreValid (by decide) (by decide)) emptyUndo_rep
    (drain_io drainUndoMem (by decide)) (PoolItemsRefines.empty 1 1 0 _ _ _)
  obtain ⟨r, C, c, fr, src, _, x, y, hnw, _, hxm, hxf, hsrc, _, hy, hymEq, _⟩ :=
    runNativeBounded realizesBounded_enterFallbackSys (w := 14) (fr := 2500) (d := (testSysL, 2420))
      (xMem := drainUndoMem) (by decide) hwf.mem_fits (fun i => by fin_cases i <;> decide)
      ⟨valid_testSysL, hfr, by decide⟩ hen.validHistory
  have hst : memoryState fr x = ⟨drainUndoMem, 2500⟩ := Memory.State.ext hxm hxf
  have hym : y.mem = ((Memory.spec 14).clientState ⟨drainUndoMem, 2500⟩
      (enterFallbackSysProg (testSysL, 2420))).mem :=
    (congrArg Memory.State.mem hymEq).trans (congrArg (fun st =>
      ((Memory.spec 14).clientState st (enterFallbackSysProg (testSysL, 2420))).mem) hst)
  obtain ⟨_, _, hm2420, hns, hval, _, _, _⟩ := hen.post
  have hy2420 : y.mem 2420 = 1 := (congrArg (fun m => m 2420) hym).trans hm2420
  have h2450 : 2450 ∉ ({2420} ∪ testSysL.OwnsAddr) := fun h => h.elim
    (fun h1 => (by decide : 2450 ≠ 2420) (Set.mem_singleton_iff.mp h1))
    (fun h2 => absurd (hlt 2450 h2) (by decide))
  exact ⟨r, C, c, fr, src, x, y, hnw, hxm, hxf, hsrc, hst ▸ hy, hy2420,
    (congrArg (fun m => (extractFallback testSysL.mp m).nSide) hym).trans hns,
    (congrArg (fun m => (extractFallback testSysL.mp m).Valid) hym).mpr hval,
    fun heq => (by decide : (1 : ℕ) ≠ 0)
      (hy2420.symm.trans (congrArg (fun m => m 2420) (heq.trans hxm))),
    (congrArg (fun m => m 2450) hym).trans (hen.modifies.2 2450 (by decide) h2450)⟩

/-- Non-trivial `enterFallbackSysProg` witness on active `undoTestL` / `undoPool` / `undoTestMem`
(`nSide = 128`, `bFull = 2`, `topSwapAct = 1`, `modeAddr = 2000: 0 → 1`): exercises swap undo,
compaction, and two-pass reconstruction together with native `ExecBounded 14` (`¬Code.ReadsWidth`),
`FallbackState.Valid`, `PoolItemsRefines` item `(0, 1)` preserved, and sentinel `2450 ↦ 99`. -/
example :
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 28 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = undoTestMem ∧ x.regs fr = 2500 ∧
      x.regs ∘ src = WordEncoding.encode (α := BlockPoolSysLayout × ℕ) (undoTestL, 2000) ∧
      ExecBounded 14 (y.regs fr) c x y
        (C * (memoryCost (enterFallbackSysProg (undoTestL, 2000)) ⟨undoTestMem, 2500⟩ + 1)) ∧
      y.mem 2000 = 1 ∧ (extractFallback undoTestL.mp y.mem).nSide = 128 ∧
      (extractFallback undoTestL.mp y.mem).Valid ∧
      (∃ p < 128, slotIoPairAt undoTestL.io y.mem p = (0, 1)) ∧
      y.mem ≠ x.mem ∧ y.mem 2450 = 99 := by
  have hwf : Memory.WellFormed 14 ⟨undoTestMem, 2500⟩ := ⟨by decide, undoTestMem_lt⟩
  have hhen := enterFallbackSysProg_framedTriple (U := 128) (V := 2) (bBits := 0) (slack := 0)
    (hBkt := fun _ => 0) (s_abs := fun _ => some ⟨1, by decide⟩) (L := undoTestL)
    (modeAddr := 2000) (bp := undoPool) (s₀ := ⟨undoTestMem, 2500⟩) hwf undoTestL_valid
    undoTestL_inFrontier (by decide) (undoTest_not_owns (by decide)) undoPool_coreValid
    undoTest_rep undoTest_io undoTest_refines
  obtain ⟨r, C, c, fr, src, _, x, y, hnw, _, hxm, hxf, hsrc, _, hy, hymEq, _⟩ :=
    runNativeBounded realizesBounded_enterFallbackSys (w := 14) (fr := 2500)
      (d := (undoTestL, 2000)) (xMem := undoTestMem) (by decide) hwf.mem_fits
      (fun i => by fin_cases i <;> decide) ⟨undoTestL_valid, undoTestL_inFrontier, by decide⟩
      hhen.validHistory
  have hst : memoryState fr x = ⟨undoTestMem, 2500⟩ := Memory.State.ext hxm hxf
  have hym : y.mem = ((Memory.spec 14).clientState ⟨undoTestMem, 2500⟩
      (enterFallbackSysProg (undoTestL, 2000))).mem :=
    (congrArg Memory.State.mem hymEq).trans (congrArg (fun st =>
      ((Memory.spec 14).clientState st (enterFallbackSysProg (undoTestL, 2000))).mem) hst)
  obtain ⟨_, _, hm2000, hns, hval, _, href', _⟩ := hhen.post
  have hy2000 : y.mem 2000 = 1 := (congrArg (fun m => m 2000) hym).trans hm2000
  obtain ⟨p, hp, _, hq, hv⟩ := (href'.models ⟨0, by decide⟩ ⟨1, by decide⟩).mp rfl
  exact ⟨r, C, c, fr, src, x, y, hnw, hxm, hxf, hsrc, hst ▸ hy, hy2000,
    (congrArg (fun m => (extractFallback undoTestL.mp m).nSide) hym).trans hns,
    (congrArg (fun m => (extractFallback undoTestL.mp m).Valid) hym).mpr hval,
    ⟨p, hp, Prod.ext ((congrArg (fun m => (slotIoPairAt undoTestL.io m p).1) hym).trans hq)
      ((congrArg (fun m => (slotIoPairAt undoTestL.io m p).2) hym).trans hv)⟩,
    fun heq => (by decide : (1 : ℕ) ≠ 0)
      (hy2000.symm.trans (congrArg (fun m => m 2000) (heq.trans hxm))),
    (congrArg (fun m => m 2450) hym).trans
      (hhen.modifies.2 2450 (by decide) fun h =>
        h.elim (fun hs => absurd hs (by decide)) (undoTest_not_owns (by decide)))⟩

/-- Non-vacuous `#3167` threshold witness (`whpThreshold 1 ≤ N`) inhabiting
`FallbackLayout.Valid` and `FallbackLayout.StateInv 0` via `FastEpochLayout.exists_valid_witness`,
and exercising `fallbackQueryProg_framedTriple` (miss `⟨0, 0⟩`), `fallbackInsertProg_framedTriple`
(`nSide: 0 → 1`), and post-insert `fallbackQueryProg_framedTriple` (hit `⟨1, 0⟩`). -/
example :
    ∃ (w : ℕ) (fl : FallbackLayout) (θ : BktSeed fl.c fl.U fl.N) (s₀ s₁ : Memory.State)
      (u : Fin fl.U) (v : Fin fl.V),
      fl.Valid w ∧ fl.StateInv 0 θ s₀.mem (fun _ => none) ∧
      Memory.FramedTriple w s₀ (fallbackQueryProg ⟨fl.toCtx, u.val⟩)
        (22 * (extractFallback fl.sysL.mp s₀.mem).nSide +
          2 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 2) ∅ (fun r t => t = s₀ ∧ r = ⟨0, 0⟩) ∧
      (extractFallback fl.sysL.mp s₁.mem).nSide = 1 ∧
      fl.StateInv 0 θ s₁.mem (Function.update (fun _ => none) u (some v)) ∧
      Memory.FramedTriple w s₁ (fallbackQueryProg ⟨fl.toCtx, u.val⟩)
        (22 * (extractFallback fl.sysL.mp s₁.mem).nSide +
          2 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 2) ∅
        (fun r t => t = s₁ ∧ r = ⟨1, v.val⟩) := by
  obtain ⟨w, fe, frW, _, _, hup, _, _, hv⟩ := FastEpochLayout.exists_valid_witness
  let fl := fe.fbL
  let m₀ : ℕ → ℕ := fun a => if a = fl.metaBase then fl.N else if a = fl.metaBase + 1 then 1 else 0
  let s₀ : Memory.State := ⟨m₀, frW⟩
  let θ := BitPackedDoubleTabulation.extractSeed fl.bktHashBase fl.sysL.mp.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) m₀
  have hwf₀ : Memory.WellFormed w s₀ := ⟨hv.fits_frontier, fun a => by
    dsimp only [s₀, m₀]
    split_ifs
    · exact hv.fb_valid.N_le_U.trans_lt hv.fb_valid.fits_U
    · exact Nat.one_lt_two_pow (Nat.lt_of_lt_of_le (by decide) hv.w_ge_eleven).ne'
    · exact Nat.two_pow_pos w⟩
  have hup' : fl.sysL.io.usePaged = 0 := hup
  have hmf := (offEpochEnd_eq_epochMetaWordsWhp hv.thresh_le).symm ▸ hv.meta_frontier
  have hfrFb : fl.inFrontier frW := by
    dsimp only [fl, FallbackLayout.inFrontier, FastEpochLayout.fbL, FallbackLayout.N,
      FastEpochLayout.sysL, FastEpochLayout.mp, epochBpMetaLayout, FastEpochLayout.bktHashBase]
    refine ⟨by wram_omega, ?_, hv.sys_inFrontier⟩
    rw [hv.nCap_eq]
    wram_omega
  have ⟨hns0, hfb0, hmode, hbk0⟩ : (extractFallback fl.sysL.mp m₀).nSide = 0 ∧
      (extractFallback fl.sysL.mp m₀).fullBlocks = 0 ∧ m₀ (fl.metaBase + 1) = 1 ∧
      m₀ fl.bktHashBase = 0 := by
    dsimp only [extractFallback, m₀, fl, FastEpochLayout.fbL, FastEpochLayout.sysL,
      FastEpochLayout.mp, epochBpMetaLayout, FastEpochLayout.bktHashBase, offBktHash]
    exact ⟨(ite_eq_right (by omega)).trans (ite_eq_right (by omega)),
      (ite_eq_right (by omega)).trans (ite_eq_right (by omega)),
      (ite_eq_right (by omega)).trans (ite_eq_left rfl),
      (ite_eq_right (by omega)).trans (ite_eq_right (by omega))⟩
  have hinv₀ : fl.StateInv 0 θ m₀ (fun _ => none) :=
    { hdr_N := ite_eq_left rfl, mode_eq := hmode
      seed_bkt := BitPackedDoubleTabulation.seedRep_extractSeed (hbk0.symm ▸ Nat.two_pow_pos _)
      fb_valid :=
        ⟨((congrArg (· * _) hfb0).trans (Nat.zero_mul _)).le.trans (Nat.zero_le _),
         (Nat.sub_le _ _).trans (hns0.symm ▸ Nat.zero_le _),
         fun _ h => absurd h (hfb0.symm ▸ Nat.not_lt_zero _),
         fun _ h => absurd (Nat.lt_of_lt_of_le h (Nat.sub_le _ _)) (hns0.symm ▸ Nat.not_lt_zero _)⟩
      nSide_le := hns0.symm ▸ Nat.zero_le _
      io_inv := by
        rw [SlotIoLayout.StateInvWithSlack, ite_eq_left hup', hns0]
        exact Nat.zero_le _
      refines := hns0.symm ▸ PoolItemsRefines.empty _ _ _ _ _ _ }
  let u₀ : Fin fl.U := ⟨0, (whpThreshold_pos fe.c).trans_le (hv.thresh_le.trans hv.N_le_U)⟩
  let v₀ : Fin fl.V := ⟨0, hv.V_pos⟩
  have hfl : fl.Valid w := hv.fb_valid
  obtain ⟨_, t₁, -, -, _, _, _, hfr₁, hns₁, hinv₁, _⟩ :=
    (fallbackInsertProg_framedTriple hwf₀ hfl hfrFb hinv₀ u₀ v₀ fun _ => by
      rw [SlotIoLayout.AppendCap, ite_eq_left hup']
      change (extractFallback fl.sysL.mp m₀).nSide + 1 ≤ fl.N
      rw [hns0, zero_add]
      exact (whpThreshold_pos fe.c).trans_le hfl.thresh_le).exists_eq
  have hinv₁' : fl.StateInv 0 θ t₁.mem (Function.update (fun _ => none) u₀ (some v₀)) := by
    rwa [ite_eq_left (Or.inr (Or.inl hup'))] at hinv₁
  have hq₀ := fallbackQueryProg_framedTriple (s₀ := s₀) (s_abs := fun _ => none)
    hfl hfrFb hinv₀ u₀
  have hq₁ := fallbackQueryProg_framedTriple (s₀ := t₁) hfl
    (hfr₁.symm ▸ (hfrFb : fl.inFrontier s₀.frontier)) hinv₁' u₀
  exact ⟨w, fl, θ, s₀, t₁, u₀, v₀, hfl, hinv₀, hq₀,
    hns₁.trans ((ite_eq_left rfl).trans (congrArg (· + 1) hns0)),
    hinv₁', by simpa only [Function.update_self] using hq₁⟩

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPool
