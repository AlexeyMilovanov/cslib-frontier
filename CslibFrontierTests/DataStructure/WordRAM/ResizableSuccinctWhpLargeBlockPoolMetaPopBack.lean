/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Append
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.PopBack
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Queries
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.Tactic.Realize

/-!
# Tests for `LargeBlockPoolMetaProg.PopBack`

Exercises `prepPopBktBackMetaProg` and `commitPopBktBackMetaProg` over a concrete `bktStride = 16`
`BlockPoolLayout` (`popTestLayout`, `w = 14`), verifying unconditional ground-term validity,
end-to-end framed client execution (`initMetaProg` → `rawPostAppendMetaProg` →
`prepPopBktBackMetaProg` → `commitPopBktBackMetaProg`), `BktMetaOtherFrame` preservation of
caller-owned bucket slots (`26 ↦ 13`), and `RealizesBounded .exact` composition.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaPopBack

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-- 2-bucket SOSA-stride ground-term `BlockPoolLayout` (`bktStride = 16`, `w = 14`). -/
@[expose] def popTestLayout : BlockPoolLayout :=
  { M := 2, K := 64, bktStride := 16, maxSlabs := 2, maxBlks := 4, ptrBits := 11, w := 14,
    hdrBase := 0, bktMetaBase := 16, slabOfBase := 64, tailRingBase := 80,
    blkBase := 1472, tailOwnerBase := 1504 }

/-- Unconditional ground-term `BlockPoolLayout.Valid 14` proof for `popTestLayout`. -/
theorem popTestLayout_valid : popTestLayout.Valid 14 := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_, ?_⟩
  · dsimp only [popTestLayout, BlockPoolLayout.endOf, BlockPoolLayout.tailRingCap, packedWords]
    exact popTestLayout.hdisj_of_le (by decide) (by decide) (by decide) (by decide) (by decide)
  · dsimp only [popTestLayout, BlockPoolLayout.endOf, BlockPoolLayout.tailRingCap, packedWords]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Verify `popTestLayout.inFrontier fr` whenever `3116 ≤ fr`. -/
theorem popTestLayout_inFrontier {fr : ℕ} (hfr : 3116 ≤ fr) :
    popTestLayout.inFrontier fr := by
  intro a ha
  simp only [BlockPoolLayout.footprint, Set.mem_union] at ha
  have hlt : ∀ {lo hi}, a ∈ Set.Ico lo hi → hi ≤ 3116 → a < fr := fun h hh =>
    (Set.mem_Ico.mp h).2.trans_le (hh.trans hfr)
  rcases ha with ((((h | h) | h) | h) | h) | h
  · exact hlt h (by decide : popTestLayout.hdrBase + 8 ≤ 3116)
  · exact hlt h (by decide : popTestLayout.endOf popTestLayout.bktMetaBase
      (popTestLayout.bktStride * popTestLayout.M) ≤ 3116)
  · exact hlt h (by decide : popTestLayout.endOf popTestLayout.slabOfBase
      (popTestLayout.M * popTestLayout.maxSlabs) ≤ 3116)
  · exact hlt h (by decide : popTestLayout.endOf popTestLayout.tailRingBase
      popTestLayout.tailRingCap ≤ 3116)
  · exact hlt h (by decide : popTestLayout.endOf popTestLayout.blkBase
      (4 * popTestLayout.maxBlks) ≤ 3116)
  · exact hlt h (by decide : popTestLayout.endOf popTestLayout.tailOwnerBase
      (16 * popTestLayout.M * popTestLayout.K) ≤ 3116)

/-- Ground-term initial state seeding caller sentinel `26 ↦ 13` in bucket `1` (`frontier 3500`). -/
@[expose] def popTestInitState : Memory.State :=
  ⟨writePacked popTestLayout.bktMetaBase 11 14 (fun _ => 0) 26 13, 3500⟩

/-- Initial `initMetaProg` step over `popTestInitState`, preserving caller sentinel `26 ↦ 13`. -/
theorem pop_init_step :
    let s₁ := (Memory.spec 14).clientState popTestInitState (initMetaProg popTestLayout)
    Memory.WellFormed 14 s₁ ∧ s₁.frontier = 3500 ∧
    BlockPoolRep popTestLayout (BlockPoolState.empty 2 64 2) s₁.mem ∧
    popTestLayout.BktMetaOtherFrame popTestInitState.mem s₁.mem ∧
    popTestLayout.rdBktMeta s₁.mem 26 = 13 := by
  have hwf : Memory.WellFormed 14 popTestInitState := ⟨by decide, fun a => by
    dsimp only [popTestInitState]
    by_cases ha : a ∈ Set.Ico popTestLayout.bktMetaBase
        (popTestLayout.bktMetaBase + packedWords 32 11 14)
    · exact writePacked_lt_two_pow (by decide) (fun _ => by decide) 26 13 a
    · rw [writePacked_outside (by decide) _ (by decide : 26 < 32) 13 ha]
      decide⟩
  obtain ⟨hw1, ft1, hrep1, hbo1⟩ := (framedTriple_iff_realization.mp
    (initMetaProg_framedTriple hwf popTestLayout_valid
      (popTestLayout_inFrontier (by decide : 3116 ≤ popTestInitState.frontier)))).2.2.2
  have hsent : popTestLayout.rdBktMeta popTestInitState.mem 26 = 13 :=
    readPacked_writePacked_self _ _ _ _ _ (by decide)
  dsimp only
  rw [clientState_width 14 (initMetaProg popTestLayout)]
  exact ⟨hw1, ft1, hrep1, hbo1,
    (hbo1 1 (by decide) 10 (by decide) (by decide)).trans hsent⟩

private theorem rawPostAppend_bal_step {bp : BlockPoolState} {b : ℕ} (hbal : bp.Balanced)
    (hb : b < bp.M) (hcap : bp.bktCount b < bp.maxSlabs * bp.K)
    (hhb : (bp.rawPostAppend b).BktHyst b 0) :
    (bp.rawPostAppend b).Balanced ∧ (bp.rawPostAppend b).bktCount b = bp.bktCount b + 1 ∧
      (bp.rawPostAppend b).nSide = bp.nSide + 1 ∧
      ∀ b' ≠ b, (bp.rawPostAppend b).bktCount b' = bp.bktCount b' := by
  have hstep := hbal.rawPostAppend_spec (b := b) hb hcap
  refine ⟨{ core := hstep.1.core
            bktCount_le := hstep.1.bktCount_le
            hyst := fun b' hb' => by
              by_cases he : b' = b
              · subst he; exact hhb
              · exact hstep.1.hyst_other b' hb' he
            low_blk := hstep.1.low_blk
            low_swap := hstep.1.low_swap
            debt_le := hstep.2.2.2.2.2.2.2.1 }, hstep.2.2.2.2.2.1, hstep.2.2.2.2.1,
    hstep.2.2.2.2.2.2.1⟩

private theorem rawPostAppend_1_bal :
    ((BlockPoolState.empty 2 64 2).rawPostAppend 1).Balanced ∧
    ((BlockPoolState.empty 2 64 2).rawPostAppend 1).bktCount 1 = 1 ∧
    ((BlockPoolState.empty 2 64 2).rawPostAppend 1).nSide = 1 := by
  have hbal0 := BlockPoolState.empty_balanced (M := 2) (K := 64) (maxSlabs := 2)
    (by decide) (by decide)
  obtain ⟨hbal, hcnt, hns, _⟩ := rawPostAppend_bal_step hbal0 (b := 1) (by decide) (by decide) (by
    unfold BlockPoolState.BktHyst BlockPoolState.rawPostAppend BlockPoolState.rem
      BlockPoolState.bindTailSlot BlockPoolState.empty Function.update
    dsimp only
    decide)
  exact ⟨hbal, by simpa [BlockPoolState.bktCount, BlockPoolState.empty] using hcnt,
    by simpa [BlockPoolState.empty] using hns⟩

/-- Seed caller sentinel `26 ↦ 13` in bucket `1`, run `initMetaProg` → `rawPostAppendMetaProg` →
`prepPopBktBackMetaProg` → `commitPopBktBackMetaProg`, and verify `BlockPoolRep`,
`BktMetaOtherFrame`, and post-pop queries (`nSide = 0`, `bktCount 1 = 0`). -/
theorem init_append_popBack_framed_client :
    let s₁ := (Memory.spec 14).clientState popTestInitState (initMetaProg popTestLayout)
    let s₂ := (Memory.spec 14).clientState s₁ (rawPostAppendMetaProg (popTestLayout, 1))
    let s₃ := (Memory.spec 14).clientState s₂ (prepPopBktBackMetaProg (popTestLayout, 1))
    let s₄ := (Memory.spec 14).clientState s₃ (commitPopBktBackMetaProg (popTestLayout, 1))
    let bp₂ := (BlockPoolState.empty 2 64 2).rawPostAppend 1
    let bp₃ := (bp₂.prepPopBktBack 1).1
    let bp₄ := bp₃.commitPopBktBack 1
    s₄.frontier = 3500 ∧ BlockPoolRep popTestLayout bp₄ s₄.mem ∧
    popTestLayout.BktMetaOtherFrame popTestInitState.mem s₄.mem ∧
    popTestLayout.rdBktMeta s₄.mem 26 = 13 ∧
    (Memory.spec 14).clientResult s₄ (readNSideProg popTestLayout) = 0 ∧
    (Memory.spec 14).clientResult s₄ (readBktCountProg (popTestLayout, 1)) = 0 := by
  obtain ⟨hw1, f1, hrep1, hbo1, hsent⟩ := pop_init_step
  have hbal0 := BlockPoolState.empty_balanced (M := 2) (K := 64) (maxSlabs := 2)
    (by decide) (by decide)
  have hfr1 := f1.symm ▸ popTestLayout_inFrontier (fr := 3500) (by decide)
  obtain ⟨hw2, f2, hrep2, hbo2⟩ := (framedTriple_iff_realization.mp
    (rawPostAppendMetaProg_framedTriple hw1 popTestLayout_valid hfr1 hrep1 hbal0
      (b := 1) (by decide) (by decide) (by decide) (by decide))).2.2.2
  obtain ⟨hbal2, hcnt2, hns2⟩ := rawPostAppend_1_bal
  have hfr2 := f2.symm ▸ hfr1
  obtain ⟨_, ft3, hw3, hrep3, hbo3⟩ := (framedTriple_iff_realization.mp
    (prepPopBktBackMetaProg_framedTriple popTestLayout_valid hw2 hfr2 hrep2 hbal2
      (b := 1) (by decide) (hcnt2 ▸ by decide))).2.2.2
  have hprep := hbal2.prepPopBktBack_spec.{0} (b := 1) (by decide) (hcnt2 ▸ by decide)
  have hfr3 := ft3.symm ▸ hfr2
  obtain ⟨_, ft4, _, hrep4, hbo4⟩ := (framedTriple_iff_realization.mp
    (commitPopBktBackMetaProg_framedTriple popTestLayout_valid hw3 hfr3 hrep3 hprep.1
      (b := 1) (by decide) ((hprep.2.2.2.2.2.1 1) ▸ hcnt2 ▸ by decide))).2.2.2
  have hcom := hprep.1.commitPopBktBack_spec (b := 1) (by decide)
    ((hprep.2.2.2.2.2.1 1) ▸ hcnt2 ▸ by decide) hprep.2.2.2.2.2.2.2.1
  have hfr4 := ft4.symm ▸ hfr3
  have hns := (framedTriple_iff_realization.mp (readNSideProg_framedTriple (w := 14)
    ((ft4.trans (ft3.trans (f2.trans f1))) ▸ (by decide : popTestLayout.hdrBase < 3500)))).2.2.2.1
  have hrc := (framedTriple_iff_realization.mp (readBktCountProg_framedTriple
    popTestLayout_valid hfr4 hrep4 (b := 1) (by decide))).2.2.2.1
  have hbo14 := (hbo2.trans hbo3).trans hbo4
  dsimp only
  rw [clientState_width 14 (commitPopBktBackMetaProg (popTestLayout, 1)),
    clientState_width 14 (prepPopBktBackMetaProg (popTestLayout, 1)),
    clientState_width 14 (rawPostAppendMetaProg (popTestLayout, 1))]
  refine ⟨ft4.trans (ft3.trans (f2.trans f1)), hrep4, hbo1.trans hbo14,
    (hbo14 1 (by decide) 10 (by decide) (by decide)).trans hsent,
    (clientResult_width 14 _ _).trans (hns.trans (hrep4.hdr_nSide.trans
      (hcom.2.2.2.2.1.trans (congrArg (· - 1) (hprep.2.2.2.2.1.trans hns2))))),
    (clientResult_width 14 _ _).trans (hrc.trans
      (hcom.2.2.2.2.2.1.trans (congrArg (· - 1) ((hprep.2.2.2.2.2.1 1).trans hcnt2))))⟩

/-- Composed two-stage pop-back client performing `prepPopBktBackMetaProg` then
`commitPopBktBackMetaProg`. -/
@[expose] def prepThenCommitPopProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, b) =>
    prepPopBktBackMetaProg (L, b) >>= fun _ => commitPopBktBackMetaProg (L, b)

/-- End-to-end `RealizesBounded .exact` (`work = 0`) composition for `prepThenCommitPopProg`. -/
theorem realizesBounded_prepThenCommitPop :
    RealizesBounded .exact prepThenCommitPopProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := Unit))
      PrepPopBktBackMetaPre (fun _ _ => 0) := by
  have hp := realizesBounded_prepPopBktBackMeta
  have hc := realizesBounded_commitPopBktBackMeta
  realize
  · exact h
  · rcases d with ⟨L, b⟩
    obtain ⟨bp, hval, hfr, hrep, hbal, hb, hcnt⟩ := h
    obtain ⟨_, ft, _, hrep', _⟩ := (framedTriple_iff_realization.mp
      (prepPopBktBackMetaProg_framedTriple hval hmem hfr hrep hbal hb hcnt)).2.2.2
    have hsp := hbal.prepPopBktBack_spec.{0} (hrep.M_eq ▸ hb) hcnt
    exact ⟨(bp.prepPopBktBack b).1, hval, ft.symm ▸ hfr, hrep', hsp.1,
      hb, (hsp.2.2.2.2.2.1 b) ▸ hcnt⟩

/-- Concrete instance where `CommitPopBktBackMetaPre` holds even though bucket `1`'s last slot
(`toPhys 1 0 = 0`) is not at `nSide - 1` (`1`). -/
example :
    let s₁ := (Memory.spec 14).clientState popTestInitState (initMetaProg popTestLayout)
    let s₂ := (Memory.spec 14).clientState s₁ (rawPostAppendMetaProg (popTestLayout, 1))
    let s₃ := (Memory.spec 14).clientState s₂ (rawPostAppendMetaProg (popTestLayout, 0))
    let bp₂ := (BlockPoolState.empty 2 64 2).rawPostAppend 1
    let bp₃ := bp₂.rawPostAppend 0
    CommitPopBktBackMetaPre 14 (popTestLayout, 1) s₃ ∧
      bp₃.toPhys 1 (bp₃.bktCount 1 - 1) ≠ bp₃.nSide - 1 := by
  obtain ⟨hw1, f1, hrep1, _, _⟩ := pop_init_step
  have hbal0 := BlockPoolState.empty_balanced (M := 2) (K := 64) (maxSlabs := 2)
    (by decide) (by decide)
  have hfr1 := f1.symm ▸ popTestLayout_inFrontier (fr := 3500) (by decide)
  obtain ⟨hw2, f2, hrep2, _⟩ := (framedTriple_iff_realization.mp
    (rawPostAppendMetaProg_framedTriple hw1 popTestLayout_valid hfr1 hrep1 hbal0
      (b := 1) (by decide) (by decide) (by decide) (by decide))).2.2.2
  obtain ⟨hbal2, hcnt2, _⟩ := rawPostAppend_1_bal
  have hfr2 := f2.symm ▸ hfr1
  set bp₂ := (BlockPoolState.empty 2 64 2).rawPostAppend 1
  have hcap0 : bp₂.bktCount 0 < bp₂.maxSlabs * bp₂.K := by decide
  obtain ⟨_, f3, hrep3, _⟩ := (framedTriple_iff_realization.mp
    (rawPostAppendMetaProg_framedTriple hw2 popTestLayout_valid hfr2 hrep2 hbal2
      (b := 0) (by decide) (by decide) (by decide) (by decide))).2.2.2
  have hact : (bp₂.rawPostAppend 0).actCode 0 = 0 := by decide
  have hr0 : (bp₂.rawPostAppend 0).r 0 < 5 * (bp₂.rawPostAppend 0).K := by decide
  have hq0 : (bp₂.rawPostAppend 0).q 0 = 0 := by decide
  obtain ⟨hbal3, _, _, hother3⟩ := rawPostAppend_bal_step hbal2 (b := 0) (by decide) hcap0
    (by simp [BlockPoolState.BktHyst, hact, hr0, hq0])
  have hcnt3 : 0 < (bp₂.rawPostAppend 0).bktCount 1 := by
    rw [hother3 1 (by decide), hcnt2]
    decide
  dsimp only
  rw [clientState_width 14 (rawPostAppendMetaProg (popTestLayout, 0)),
    clientState_width 14 (rawPostAppendMetaProg (popTestLayout, 1))]
  refine ⟨⟨bp₂.rawPostAppend 0, popTestLayout_valid, f3.symm ▸ hfr2, hrep3, hbal3,
    by decide, hcnt3⟩, ?_⟩
  decide

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaPopBack
