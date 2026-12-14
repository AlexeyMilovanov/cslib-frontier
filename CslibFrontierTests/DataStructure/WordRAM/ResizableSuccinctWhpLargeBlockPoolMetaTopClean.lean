/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg
public import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaPopBack
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontierTests.DataStructure.ResizableSuccinctWhpBlockPool
import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/- Tests for `LargeBlockPoolMetaProg.OwnerOf` and `LargeBlockPoolMetaProg.TopClean`. -/

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaTopClean

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open CslibFrontierTests.DataStructure.ResizableSuccinctWhpBlockPool
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaPopBack
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport

private theorem append1_topClean_facts :
    let bp₂ := (BlockPoolState.empty 2 64 2).rawPostAppend 1
    bp₂.CoreValid ∧ (∀ b < bp₂.M, bp₂.bktCount b ≤ bp₂.maxSlabs * bp₂.K) ∧
    bp₂.nSide = 1 ∧ bp₂.bktCount 1 = 1 ∧ bp₂.ownerOf 0 = (1, 0) ∧
    bp₂.topCleanOne = (bp₂, none) := by
  have hbal0 := BlockPoolState.empty_balanced (M := 2) (K := 64) (maxSlabs := 2)
    (by decide) (by decide)
  have hstep := hbal0.rawPostAppend_spec (b := 1) (by decide) (by decide)
  have hns : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).nSide = 1 := by
    simpa [BlockPoolState.empty] using hstep.2.2.2.2.1
  have hcnt : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).bktCount 1 = 1 := by
    simpa [BlockPoolState.bktCount, BlockPoolState.empty] using hstep.2.2.2.2.2.1
  have hown : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).ownerOf 0 = (1, 0) := by
    unfold BlockPoolState.ownerOf BlockPoolState.rawPostAppend BlockPoolState.bindTailSlot
      BlockPoolState.empty BlockPoolState.effBlk BlockPoolState.rem
    decide
  have htc : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).topCleanOne =
      ((BlockPoolState.empty 2 64 2).rawPostAppend 1, none) := by
    unfold BlockPoolState.topCleanOne BlockPoolState.bFull
    have hK : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).K = 64 := rfl
    rw [hns, hK, ite_eq_left (by decide)]
  exact ⟨hstep.1.core, hstep.1.bktCount_le, hns, hcnt, hown, htc⟩

private theorem append1_mem_facts :
    let s₁ := (Memory.spec 14).clientState popTestInitState (initMetaProg popTestLayout)
    let s₂ := (Memory.spec 14).clientState s₁ (rawPostAppendMetaProg (popTestLayout, 1))
    Memory.WellFormed 14 s₂ ∧ popTestLayout.inFrontier s₂.frontier ∧
    BlockPoolRep popTestLayout ((BlockPoolState.empty 2 64 2).rawPostAppend 1) s₂.mem ∧
    popTestLayout.BktMetaOtherFrame popTestInitState.mem s₂.mem ∧
    popTestLayout.rdBktMeta s₂.mem 26 = 13 ∧ s₂.frontier = 3500 := by
  obtain ⟨hw1, f1, hrep1, hbo1, hsent⟩ := pop_init_step
  have hbal0 := BlockPoolState.empty_balanced (M := 2) (K := 64) (maxSlabs := 2)
    (by decide) (by decide)
  have hfr1 := f1.symm ▸ popTestLayout_inFrontier (fr := 3500) (by decide)
  obtain ⟨hw2, f2, hrep2, hbo2⟩ := (framedTriple_iff_realization.mp
    (rawPostAppendMetaProg_framedTriple hw1 popTestLayout_valid hfr1 hrep1 hbal0
      (b := 1) (by decide) (by decide) (by decide) (by decide))).2.2.2
  rw [← clientState_width 14 (rawPostAppendMetaProg (popTestLayout, 1))] at hw2 f2 hrep2 hbo2
  exact ⟨hw2, f2.symm ▸ hfr1, hrep2, hbo1.trans hbo2,
    (hbo2 1 (by decide) 10 (by decide) (by decide)).trans hsent, f2.trans f1⟩

/-- Framed client test for `ownerOfProg` and `topCleanOneMetaProg` after appending one item. -/
public theorem init_append_ownerOf_topClean_framed_client :
    let s₁ := (Memory.spec 14).clientState popTestInitState (initMetaProg popTestLayout)
    let s₂ := (Memory.spec 14).clientState s₁ (rawPostAppendMetaProg (popTestLayout, 1))
    let s₃ := (Memory.spec 14).clientState s₂ (topCleanOneMetaProg popTestLayout)
    let bp₂ := (BlockPoolState.empty 2 64 2).rawPostAppend 1
    (Memory.spec 14).clientResult s₂ (ownerOfProg (popTestLayout, 0)) = (1, 0) ∧
    (Memory.spec 14).clientResult s₂ (topCleanOneMetaProg popTestLayout) = (0, (0, 0)) ∧
    s₃.frontier = 3500 ∧ BlockPoolRep popTestLayout bp₂.topCleanOne.1 s₃.mem ∧
    popTestLayout.BktMetaOtherFrame popTestInitState.mem s₃.mem ∧
    popTestLayout.rdBktMeta s₃.mem 26 = 13 ∧
    (Memory.spec 14).clientResult s₃ (readNSideProg popTestLayout) = 1 ∧
    (Memory.spec 14).clientResult s₃ (readBktCountProg (popTestLayout, 1)) = 1 := by
  obtain ⟨hw2, hfr2, hrep2, hbo12, hsent2, f12⟩ := append1_mem_facts
  obtain ⟨hcv2, hcap2, hns2, hcnt2, hown2, htc_eq⟩ := append1_topClean_facts
  have hown_r := (framedTriple_iff_realization.mp (ownerOfProg_framedTriple popTestLayout_valid
    hfr2 hrep2 hcv2 (p := 0) (hns2 ▸ by decide))).2.2.2.1
  obtain ⟨hr3, ft3, _, hrep3, hbo3⟩ := (framedTriple_iff_realization.mp
    (topCleanOneMetaProg_framedTriple popTestLayout_valid hw2 hfr2 hrep2 hcv2 hcap2)).2.2.2
  have hfr3 := ft3.symm ▸ hfr2
  have hns := (framedTriple_iff_realization.mp (readNSideProg_framedTriple (w := 14)
    ((ft3.trans f12) ▸ (by decide : popTestLayout.hdrBase < 3500)))).2.2.2.1
  have hrc := (framedTriple_iff_realization.mp (readBktCountProg_framedTriple
    popTestLayout_valid hfr3 hrep3 (b := 1) (by decide))).2.2.2.1
  dsimp only
  rw [clientState_width 14 (topCleanOneMetaProg popTestLayout),
    clientResult_width 14 (ownerOfProg (popTestLayout, 0)),
    clientResult_width 14 (topCleanOneMetaProg popTestLayout)]
  refine ⟨hown_r.trans hown2,
    (hr3.trans (congrArg (fun p => encOptSwap p.2) htc_eq)).trans rfl,
    ft3.trans f12, hrep3, hbo12.trans hbo3,
    (hbo3 1 (by decide) 10 (by decide) (by decide)).trans hsent2,
    (clientResult_width 14 _ _).trans
      (hns.trans (hrep3.hdr_nSide.trans ((congrArg (fun p => p.1.nSide) htc_eq).trans hns2))),
    (clientResult_width 14 _ _).trans
      (hrc.trans ((congrArg (fun p => p.1.bktCount 1) htc_eq).trans hcnt2))⟩

/-- Composed client performing `topCleanOneMetaProg` then `readBktCountProg`. -/
@[expose] public def topCleanThenCountProg : BlockPoolLayout × ℕ → Memory.Prog ((ℕ × (ℕ × ℕ)) × ℕ)
  | (L, b) => do
    let r ← topCleanOneMetaProg L
    let c ← readBktCountProg (L, b)
    pure (r, c)

/-- End-to-end `RealizesBounded .exact` composition for `topCleanThenCountProg`. -/
public theorem realizesBounded_topCleanThenCount :
    RealizesBounded .exact topCleanThenCountProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := (ℕ × (ℕ × ℕ)) × ℕ))
      (fun w (L, b) s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
        bp.CoreValid ∧ (∀ b' < bp.M, bp.bktCount b' ≤ bp.maxSlabs * bp.K) ∧ b < L.M)
      (fun _ _ => 0) := by
  have ht := realizesBounded_topCleanOneMeta
  have hc := realizesBounded_readBktCount
  realize
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, hcap, hb_lt⟩ := h
    obtain ⟨_, ft, _, hrep', _⟩ := (framedTriple_iff_realization.mp
      (topCleanOneMetaProg_framedTriple hval hmem hfr hrep hcv hcap)).2.2.2
    have htc := hcv.topCleanOne_spec.{0} fun b' hb' hcK =>
      hcv.prom_q_lt_of_bktCount_le hb' (hcap b' hb') (Or.inr hcK)
    rcases hst : bp.topCleanOne with ⟨bp', osw⟩
    rw [hst] at htc hrep'
    first
    | exact ⟨bp, hval, hfr, hrep, hcv, hcap⟩
    | exact ⟨bp', hval, ft.symm ▸ hfr, hrep', htc.coreValid, hb_lt⟩

private theorem native_ownerOf_hd :
    ∀ i : Fin 14, Fits 14 (WordEncoding.encode (popTestLayout, 0) i) := fun i => by
  fin_cases i
  all_goals exact by decide

/-- Native `ExecBounded 14` + `¬Code.ReadsWidth` + `y ≠ x` witness for `realizesBounded_ownerOf`. -/
public theorem native_ownerOf_exec_witness :
    let s₁ := (Memory.spec 14).clientState popTestInitState (initMetaProg popTestLayout)
    let s₂ := (Memory.spec 14).clientState s₁ (rawPostAppendMetaProg (popTestLayout, 1))
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 14 → Fin r) (out : Fin 2 → Fin r)
      (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = s₂.mem ∧ x.regs fr = s₂.frontier ∧
      x.regs ∘ src = WordEncoding.encode (popTestLayout, 0) ∧
      ExecBounded 14 (y.regs fr) c x y
        (C * (memoryCost (ownerOfProg (popTestLayout, 0)) (memoryState fr x) + 1)) ∧
      memoryState fr y =
        (Memory.spec 14).clientState (memoryState fr x) (ownerOfProg (popTestLayout, 0)) ∧
      y.regs (out 0) = 1 ∧ y.regs (out 1) = 0 ∧ y ≠ x := by
  obtain ⟨hw2, hfr2, hrep2, _⟩ := append1_mem_facts
  obtain ⟨hcv2, _, hns2, _, hown2, _⟩ := append1_topClean_facts
  have hft := ownerOfProg_framedTriple popTestLayout_valid hfr2 hrep2 hcv2 (p := 0)
    (hns2 ▸ by decide)
  obtain ⟨r, C, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hxin, hxout, hy, hm, hout⟩ :=
    runNativeBounded realizesBounded_ownerOf hw2.frontier_fits hw2.mem_fits native_ownerOf_hd
      ⟨_, popTestLayout_valid, hfr2, hrep2, hcv2, hns2 ▸ by decide⟩
      (framedTriple_iff_realization.mp hft).1
  have hr := (framedTriple_iff_realization.mp hft).2.2.2.1
  rw [clientResult_width 14, (Memory.State.ext hxmem hxfr : memoryState fr x = _)] at hout
  have ho0 : y.regs (out 0) = 1 := by
    rw [hout 0, hr, hown2]
    rfl
  exact ⟨r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hxin, hy, hm, ho0, by
      rw [hout 1, hr, hown2]
      rfl,
    fun heq => Nat.one_ne_zero
      ((ho0.symm.trans (congrArg (fun st : Data r => st.regs (out 0)) heq)).trans (hxout 0))⟩

private def topSwapTestLayout : BlockPoolLayout :=
  { M := 2, K := 64, bktStride := 16, maxSlabs := 6, maxBlks := 7, ptrBits := 12, w := 12,
    hdrBase := 0, bktMetaBase := 8, slabOfBase := 42, tailRingBase := 56,
    blkBase := 858, tailOwnerBase := 888 }

private theorem topSwapTestLayout_valid : topSwapTestLayout.Valid 12 := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_, ?_⟩
  · dsimp only [topSwapTestLayout, BlockPoolLayout.hdrReg, BlockPoolLayout.bktMetaReg,
      BlockPoolLayout.slabOfReg, BlockPoolLayout.tailRingReg, BlockPoolLayout.blkReg,
      BlockPoolLayout.tailOwnerReg, BlockPoolLayout.reg, BlockPoolLayout.endOf,
      BlockPoolLayout.tailRingCap, packedWords]
    exact List.pairwise_map.mpr ((by decide : List.Pairwise (fun x y => x.2 ≤ y.1)
      [(0, 8), (8, 42), (42, 56), (56, 858), (858, 888), (888, 2938)]).imp
      fun {x y} hxy => (Set.disjoint_left.mpr fun _ hx₁ hx₂ => by
        have h₁ := (Set.mem_Ico.mp hx₁).2
        have h₂ := (Set.mem_Ico.mp hx₂).1
        omega : Disjoint (Set.Ico x.1 x.2) (Set.Ico y.1 y.2)))
  · dsimp only [topSwapTestLayout, BlockPoolLayout.endOf, BlockPoolLayout.tailRingCap, packedWords]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem topSwapTestLayout_inFrontier : topSwapTestLayout.inFrontier 3000 := by
  intro a ha
  simp only [BlockPoolLayout.footprint, Set.mem_union] at ha
  have hlt : ∀ {lo hi}, a ∈ Set.Ico lo hi → hi ≤ 2938 → a < 3000 := fun h hh =>
    (Set.mem_Ico.mp h).2.trans_le (hh.trans (by decide))
  rcases ha with ((((h | h) | h) | h) | h) | h
  · exact hlt h (by decide : topSwapTestLayout.hdrBase + 8 ≤ 2938)
  · exact hlt h (by decide : topSwapTestLayout.endOf topSwapTestLayout.bktMetaBase
      (topSwapTestLayout.bktStride * topSwapTestLayout.M) ≤ 2938)
  · exact hlt h (by decide : topSwapTestLayout.endOf topSwapTestLayout.slabOfBase
      (topSwapTestLayout.M * topSwapTestLayout.maxSlabs) ≤ 2938)
  · exact hlt h (by decide : topSwapTestLayout.endOf topSwapTestLayout.tailRingBase
      topSwapTestLayout.tailRingCap ≤ 2938)
  · exact hlt h (by decide : topSwapTestLayout.endOf topSwapTestLayout.blkBase
      (4 * topSwapTestLayout.maxBlks) ≤ 2938)
  · exact hlt h (by decide : topSwapTestLayout.endOf topSwapTestLayout.tailOwnerBase
      (16 * topSwapTestLayout.M * topSwapTestLayout.K) ≤ 2938)

private def topSwapTestMem (a : ℕ) : ℕ :=
  if a < 8 then
    match a with
    | 0 => topSwapPool.nSide
    | 1 => topSwapPool.unresLen
    | 2 => topSwapPool.tbHighWater
    | 3 => topSwapPool.freeTbTop
    | 4 => topSwapPool.topSwapAct
    | 5 => topSwapPool.topSwapSrc
    | 6 => topSwapPool.topSwapDst
    | _ => topSwapPool.topSwapCur
  else if 8 ≤ a ∧ a < 40 then
    let idx := a - 8
    let b := idx / 16
    let s := idx % 16
    if s = 0 then topSwapPool.q b
    else if s = 1 then topSwapPool.r b
    else if s = 2 then topSwapPool.head b
    else if s = 3 then topSwapPool.actCode b
    else if s = 4 then topSwapPool.actBlk b
    else if s = 13 ∧ b = 0 then 13
    else 0
  else if 42 ≤ a ∧ a < 54 then
    topSwapPool.slabOf ((a - 42) / 6) ((a - 42) % 6)
  else if 56 ≤ a ∧ a < 824 then
    topSwapPool.tailRing ((a - 56) / 384) ((a - 56) % 384)
  else if 824 ≤ a ∧ a < 856 then
    if (a - 824) % 2 = 0 then topSwapPool.freeTbStack ((a - 824) / 2)
    else topSwapPool.tbPhysBlk ((a - 824) / 2)
  else if 858 ≤ a ∧ a < 886 then
    let P := (a - 858) / 4
    let off := (a - 858) % 4
    if off = 0 then topSwapPool.blkTag P
    else if off = 1 then topSwapPool.blkMeta1 P
    else if off = 2 then topSwapPool.blkMeta2 P
    else topSwapPool.unresStack P
  else if 888 ≤ a ∧ a < 2936 then
    let t := (a - 888) / 2
    if (a - 888) % 2 = 0 then topSwapPool.tailOwnerBkt t else topSwapPool.tailOwnerRing t
  else 0

private def topSwapTestState : Memory.State := ⟨topSwapTestMem, 3000⟩

private theorem topSwapPool_bounds :
    (∀ b < 2, topSwapPool.q b < 4096 ∧ topSwapPool.r b < 4096 ∧ topSwapPool.head b < 4096 ∧
      topSwapPool.actCode b < 4096 ∧ topSwapPool.actBlk b < 4096) ∧
    (∀ b vp, topSwapPool.slabOf b vp < 4096) ∧
    (∀ b rk, topSwapPool.tailRing b rk < 4096) ∧
    (∀ i < 16, topSwapPool.freeTbStack i < 4096) ∧
    (∀ tb < 16, topSwapPool.tbPhysBlk tb < 4096) ∧
    (∀ P < 7, topSwapPool.blkTag P < 4096 ∧ topSwapPool.blkMeta1 P < 4096 ∧
      topSwapPool.blkMeta2 P < 4096 ∧ topSwapPool.unresStack P < 4096) ∧
    (∀ t, topSwapPool.tailOwnerBkt t < 4096 ∧ topSwapPool.tailOwnerRing t < 4096) := by
  have hc : ∀ m k, circOffset 384 m k < 384 := fun m k => by
    unfold circOffset
    rw [ite_eq_right (by decide)]
    exact Nat.mod_lt _ (by decide)
  refine ⟨fun b hb => by
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      all_goals decide,
    fun _ _ => by
      dsimp only [topSwapPool, mkWrapPool]
      decide,
    fun b rk => ?_,
    fun i hi => by
      dsimp only [topSwapPool, mkWrapPool]
      omega,
    fun tb htb => by
      dsimp only [topSwapPool, mkWrapPool]
      split_ifs
      all_goals omega,
    fun P hP => by
      dsimp only [topSwapPool, mkWrapPool]
      refine ⟨?_, ?_, ?_, ?_⟩
      all_goals
        split_ifs
        all_goals omega,
    fun t => by
      dsimp only [topSwapPool, mkWrapPool]
      refine ⟨?_, ?_⟩
      all_goals
        split_ifs
        all_goals omega⟩
  dsimp only [topSwapPool, mkWrapPool]
  split_ifs
  · exact Nat.lt_trans (hc 300 rk) (by decide)
  · have := hc 350 rk
    omega
  · decide

private theorem topSwapTestMem_lt (a : ℕ) : topSwapTestMem a < 2 ^ 12 := by
  have hb := topSwapPool_bounds
  unfold topSwapTestMem
  by_cases h0 : a < 8
  · rw [ite_eq_left h0]
    interval_cases a
    all_goals decide
  rw [ite_eq_right h0]
  by_cases h1 : 8 ≤ a ∧ a < 40
  · rw [ite_eq_left h1]
    dsimp only
    have hbk := hb.1 ((a - 8) / 16) (by omega)
    split_ifs
    all_goals omega
  rw [ite_eq_right h1]
  by_cases h2 : 42 ≤ a ∧ a < 54
  · rw [ite_eq_left h2]
    exact hb.2.1 _ _
  rw [ite_eq_right h2]
  by_cases h3 : 56 ≤ a ∧ a < 824
  · rw [ite_eq_left h3]
    exact hb.2.2.1 _ _
  rw [ite_eq_right h3]
  by_cases h4 : 824 ≤ a ∧ a < 856
  · rw [ite_eq_left h4]
    split_ifs
    · exact hb.2.2.2.1 _ (by omega)
    · exact hb.2.2.2.2.1 _ (by omega)
  rw [ite_eq_right h4]
  by_cases h5 : 858 ≤ a ∧ a < 886
  · rw [ite_eq_left h5]
    dsimp only
    have hbk := hb.2.2.2.2.2.1 ((a - 858) / 4) (by omega)
    split_ifs
    all_goals omega
  rw [ite_eq_right h5]
  by_cases h6 : 888 ≤ a ∧ a < 2936
  · rw [ite_eq_left h6]
    dsimp only
    have hto := hb.2.2.2.2.2.2 ((a - 888) / 2)
    split_ifs
    all_goals omega
  rw [ite_eq_right h6]
  decide

private theorem topSwapTestState_wf : Memory.WellFormed 12 topSwapTestState :=
  ⟨by decide, fun a => topSwapTestMem_lt a⟩

private theorem rd_ts (base idx : ℕ) :
    readPacked base topSwapTestLayout.ptrBits topSwapTestLayout.w topSwapTestState.mem idx =
      topSwapTestMem (base + idx) := by
  have hwo : wordOffset 12 12 idx = idx := by
    unfold wordOffset
    rw [Nat.mul_div_cancel _ (by decide), Nat.mul_comm _ 12, Nat.div_add_mod]
  have hbo : bitOffset 12 12 idx = 0 := by
    unfold bitOffset
    rw [Nat.mul_mod_left]
  change readPacked base 12 12 topSwapTestMem idx = topSwapTestMem (base + idx)
  rw [readPacked, hwo, hbo, readBitSlice]
  simp only [Nat.sub_zero, min_self, Nat.sub_self, Nat.pow_zero, Nat.shiftRight_zero,
    Nat.and_zero, Nat.zero_shiftLeft, Nat.xor_zero, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (topSwapTestMem_lt _)]

private theorem topSwap_blk_rep :
    (∀ P ≤ topSwapPool.bFull,
      topSwapTestLayout.rdBlkTag topSwapTestState.mem P = topSwapPool.blkTag P) ∧
    (∀ P < topSwapPool.bFull,
      topSwapTestLayout.rdBlkMeta1 topSwapTestState.mem P = topSwapPool.blkMeta1 P) ∧
    (∀ P ≤ topSwapPool.bFull,
      topSwapTestLayout.rdBlkMeta2 topSwapTestState.mem P = topSwapPool.blkMeta2 P) ∧
    (∀ i < topSwapPool.unresLen,
      topSwapTestLayout.rdUnresStack topSwapTestState.mem i = topSwapPool.unresStack i) ∧
    (∀ P ≤ topSwapPool.bFull, (topSwapPool.blkTag P = 0 ∨ topSwapPool.blkTag P = 2) →
      topSwapTestLayout.rdTbPhysBlk topSwapTestState.mem (topSwapPool.blkMeta2 P) =
        topSwapPool.tbPhysBlk (topSwapPool.blkMeta2 P)) := by
  refine ⟨fun P hP => ?_, fun P hP => ?_, fun P hP => ?_, fun i hi => ?_, fun P hP _ => ?_⟩
  · have hP7 : P ≤ 6 := hP
    rw [BlockPoolLayout.rdBlkTag, rd_ts]
    interval_cases P
    all_goals decide
  · have hP7 : P < 6 := hP
    rw [BlockPoolLayout.rdBlkMeta1, rd_ts]
    interval_cases P
    all_goals decide
  · have hP7 : P ≤ 6 := hP
    rw [BlockPoolLayout.rdBlkMeta2, rd_ts]
    interval_cases P
    all_goals decide
  · have hi7 : i < 5 := hi
    rw [BlockPoolLayout.rdUnresStack, rd_ts]
    interval_cases i
    all_goals decide
  · have hP7 : P ≤ 6 := hP
    rw [BlockPoolLayout.rdTbPhysBlk, rd_ts]
    interval_cases P
    all_goals decide

private theorem topSwap_tail_rep :
    (∀ b < topSwapTestLayout.M, ∀ vp < topSwapPool.q b,
      topSwapTestLayout.rdSlabOf topSwapTestState.mem b vp = topSwapPool.slabOf b vp) ∧
    (∀ b < topSwapTestLayout.M, ∀ k, topSwapPool.actCur b ≤ k → k < topSwapPool.r b →
      topSwapTestLayout.rdTailRing topSwapTestState.mem b
        ((topSwapPool.head b + k) % (6 * topSwapTestLayout.K)) =
        topSwapPool.tailRing b ((topSwapPool.head b + k) % (6 * topSwapTestLayout.K))) ∧
    (∀ t, topSwapPool.LiveTail t →
      topSwapTestLayout.rdTailOwnerBkt topSwapTestState.mem t = topSwapPool.tailOwnerBkt t) ∧
    (∀ t, topSwapPool.LiveTail t →
      topSwapTestLayout.rdTailOwnerRing topSwapTestState.mem t = topSwapPool.tailOwnerRing t) := by
  refine ⟨fun b hb vp hvp => ?_, fun b hb k _ hk => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [BlockPoolLayout.rdSlabOf, rd_ts]
    have hvp6 : vp < 6 := hvp.trans_le (topSwapPool_coreValid.bkt_bounds b hb).1
    have hb2 : b < 2 := hb
    change topSwapTestMem (42 + (b * 6 + vp)) = topSwapPool.slabOf b vp
    unfold topSwapTestMem
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left, Nat.mul_comm b 6, Nat.mul_add_div (by decide),
      Nat.mul_add_mod, Nat.div_eq_of_lt hvp6, Nat.add_zero, Nat.mod_eq_of_lt hvp6]
  · rw [BlockPoolLayout.rdTailRing, rd_ts]
    have hlt : (topSwapPool.head b + k) % 384 < 384 := Nat.mod_lt _ (by decide)
    have hb2 : b < 2 := hb
    change topSwapTestMem (56 + (b * 384 + (topSwapPool.head b + k) % 384)) =
      topSwapPool.tailRing b ((topSwapPool.head b + k) % 384)
    unfold topSwapTestMem
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel_left, Nat.mul_comm b 384,
      Nat.mul_add_div (by decide), Nat.mul_add_mod, Nat.div_eq_of_lt hlt, Nat.add_zero,
      Nat.mod_eq_of_lt hlt]
  · have ht' : t < 1024 := topSwapPool_coreValid.liveTail_lt ht
    rw [BlockPoolLayout.rdTailOwnerBkt, rd_ts]
    change topSwapTestMem (888 + 2 * t) = topSwapPool.tailOwnerBkt t
    unfold topSwapTestMem
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel_left, Nat.mul_div_right _ (by decide),
      Nat.mul_mod_right, ite_eq_left rfl]
  · have ht' : t < 1024 := topSwapPool_coreValid.liveTail_lt ht
    rw [BlockPoolLayout.rdTailOwnerRing, rd_ts]
    change topSwapTestMem (888 + (2 * t + 1)) = topSwapPool.tailOwnerRing t
    unfold topSwapTestMem
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel_left,
      show 2 * t + 1 = 2 * t + 1 from rfl, Nat.mul_add_div (by decide),
      Nat.mul_add_mod, ite_eq_right (by decide)]
    simp only [show (1 : ℕ) / 2 = 0 from rfl, Nat.add_zero]

private theorem topSwapTestState_rep :
    BlockPoolRep topSwapTestLayout topSwapPool topSwapTestState.mem := by
  have hbm : ∀ b < 2, ∀ j < 5,
      topSwapTestLayout.rdBktMeta topSwapTestState.mem (16 * b + j) =
        topSwapTestMem (8 + (16 * b + j)) := fun b hb j hj => by
    rw [BlockPoolLayout.rdBktMeta, rd_ts]
    rfl
  have hbk := topSwap_blk_rep
  have htl := topSwap_tail_rep
  exact
    { M_eq := rfl, K_eq := rfl, maxSlabs_eq := rfl,
      nSide_lt := by decide, nSide_fits := by decide,
      hdr_nSide := rfl, hdr_unresLen := rfl, hdr_tbHighWater := rfl, hdr_freeTbTop := rfl,
      hdr_topSwapAct := rfl, hdr_topSwapSrc := rfl, hdr_topSwapDst := rfl, hdr_topSwapCur := rfl,
      bkt_q := fun b hb => by
        dsimp only [topSwapTestLayout] at hb
        rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
        all_goals
          rw [show topSwapTestLayout.bktStride = 16 from rfl, hbm _ (by decide) 0 (by decide)]
          decide,
      bkt_r := fun b hb => by
        dsimp only [topSwapTestLayout] at hb
        rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
        all_goals
          rw [show topSwapTestLayout.bktStride = 16 from rfl, hbm _ (by decide) 1 (by decide)]
          decide,
      bkt_head := fun b hb => by
        dsimp only [topSwapTestLayout] at hb
        rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
        all_goals
          rw [show topSwapTestLayout.bktStride = 16 from rfl, hbm _ (by decide) 2 (by decide)]
          decide,
      bkt_actCode := fun b hb => by
        dsimp only [topSwapTestLayout] at hb
        rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
        all_goals
          rw [show topSwapTestLayout.bktStride = 16 from rfl, hbm _ (by decide) 3 (by decide)]
          decide,
      bkt_actBlk := fun b hb _ => by
        dsimp only [topSwapTestLayout] at hb
        rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
        all_goals
          rw [show topSwapTestLayout.bktStride = 16 from rfl, hbm _ (by decide) 4 (by decide)]
          decide,
      bkt_slabOf := htl.1, bkt_tailRing := htl.2.1,
      blkTag := hbk.1, blkMeta1 := hbk.2.1, blkMeta2 := hbk.2.2.1,
      unresStack := hbk.2.2.2.1,
      freeTbStack := fun i hi => absurd hi (by
        dsimp only [topSwapPool, mkWrapPool]
        omega),
      tbPhysBlk := hbk.2.2.2.2, tailOwnerBkt := htl.2.2.1, tailOwnerRing := htl.2.2.2 }

private theorem topSwap_client_facts :
    let s' := (Memory.spec 12).clientState topSwapTestState
      (topCleanOneMetaProg topSwapTestLayout)
    (Memory.spec 12).clientResult topSwapTestState (ownerOfProg (topSwapTestLayout, 266)) =
      (0, 74) ∧
    (Memory.spec 12).clientResult topSwapTestState (ownerOfProg (topSwapTestLayout, 281)) =
      (0, 25) ∧
    (Memory.spec 12).clientResult topSwapTestState (topCleanOneMetaProg topSwapTestLayout) =
      (1, (276, 20)) ∧
    s'.frontier = 3000 ∧ s'.mem 7 = 21 ∧
    BlockPoolRep topSwapTestLayout topSwapPool.topCleanOne.1 s'.mem ∧
    topSwapTestLayout.BktMetaOtherFrame topSwapTestState.mem s'.mem ∧
    topSwapTestLayout.rdBktMeta s'.mem 13 = 13 := by
  have hrep := topSwapTestState_rep
  have hfr := topSwapTestLayout_inFrontier
  have hcap : ∀ b < topSwapPool.M,
      topSwapPool.bktCount b ≤ topSwapPool.maxSlabs * topSwapPool.K := fun b hb => by
    dsimp only [topSwapPool, mkWrapPool] at hb
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    all_goals decide
  have ho1 := (framedTriple_iff_realization.mp (ownerOfProg_framedTriple topSwapTestLayout_valid
    hfr hrep topSwapPool_coreValid (p := 266) (by decide))).2.2.2.1
  have ho2 := (framedTriple_iff_realization.mp (ownerOfProg_framedTriple topSwapTestLayout_valid
    hfr hrep topSwapPool_coreValid (p := 281) (by decide))).2.2.2.1
  obtain ⟨hr, ft, _, hrep', hbo⟩ := (framedTriple_iff_realization.mp
    (topCleanOneMetaProg_framedTriple topSwapTestLayout_valid topSwapTestState_wf
      hfr hrep topSwapPool_coreValid hcap)).2.2.2
  have hsent : topSwapTestLayout.rdBktMeta topSwapTestState.mem 13 = 13 := by
    rw [BlockPoolLayout.rdBktMeta, rd_ts]
    decide
  dsimp only
  rw [clientState_width 12 (topCleanOneMetaProg topSwapTestLayout),
    clientResult_width 12 (ownerOfProg (topSwapTestLayout, 266)),
    clientResult_width 12 (ownerOfProg (topSwapTestLayout, 281)),
    clientResult_width 12 (topCleanOneMetaProg topSwapTestLayout)]
  refine ⟨ho1.trans (by decide), ho2.trans (by decide),
    hr.trans (by decide), ft, hrep'.hdr_topSwapCur.trans (by decide), hrep', hbo,
    (hbo 0 (by decide) 13 (by decide) (by decide)).trans hsent⟩

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaTopClean
