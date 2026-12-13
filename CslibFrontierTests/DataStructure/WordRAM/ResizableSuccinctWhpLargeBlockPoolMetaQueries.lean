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
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Layout
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Queries
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Client Tests for `LargeBlockPoolMetaProg` (`Layout` and `Queries`)

Exercises:
1. Unconditional ground-term `BlockPoolLayout.Valid` witnesses for both tight SODA (`bktStride = 5`,
   `w = 11`) and SOSA (`bktStride = 16`, `w = 13`) regimes, `Valid.fits_encode`, and
   `epochMetaWordsWhp` tail-ring budget compatibility (`6 * M * K + 16 * M ≤ 8 * M * K`).
2. `initMetaProg` + `BktMetaOtherFrame` preservation of SOSA caller slots (`5..15`, B+-tree
   sentinels `10..15`).
3. Non-empty `CoreValid` 1-item execution checks for `readNSideProg`, `readBktCountProg`, and
   `toPhysProg`.
4. End-to-end `RealizesBounded .exact` (`work = 0`) composition via `realize`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaQueries

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

/-- Tight SODA-stride ground-term `BlockPoolLayout` (`bktStride = 5`, `w = 11`). -/
@[expose] def tightSodaLayout : BlockPoolLayout :=
  { M := 1, K := 64, maxSlabs := 1, maxBlks := 1, bktStride := 5, ptrBits := 9, w := 11,
    hdrBase := 0, bktMetaBase := 8, slabOfBase := 15, tailRingBase := 18,
    blkBase := 348, tailOwnerBase := 354 }

/-- Tight SODA-stride witness satisfies all 14 `BlockPoolLayout.Valid 11` fields. -/
theorem tightSodaLayout_valid : tightSodaLayout.Valid 11 := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_, ?_⟩
  · dsimp only [tightSodaLayout, BlockPoolLayout.endOf, BlockPoolLayout.tailRingCap, packedWords]
    exact tightSodaLayout.hdisj_of_le (by decide) (by decide) (by decide) (by decide) (by decide)
  · dsimp only [tightSodaLayout, BlockPoolLayout.endOf, BlockPoolLayout.tailRingCap, packedWords]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Every encoded word of `tightSodaLayout` fits in `11` bits. -/
theorem tightSodaLayout_fits_encode : ∀ i, Fits 11 (encBlockPoolLayout tightSodaLayout i) :=
  tightSodaLayout_valid.fits_encode

/-- SOSA-stride ground-term `BlockPoolLayout` (`bktStride = 16`, `w = 13`). -/
@[expose] def sosaStrideLayout : BlockPoolLayout :=
  { M := 1, K := 64, maxSlabs := 2, maxBlks := 2, bktStride := 16, ptrBits := 10, w := 13,
    hdrBase := 0, bktMetaBase := 8, slabOfBase := 23, tailRingBase := 27,
    blkBase := 337, tailOwnerBase := 346 }

/-- SOSA-stride witness satisfies `BlockPoolLayout.Valid 13`. -/
theorem sosaStrideLayout_valid : sosaStrideLayout.Valid 13 := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_, ?_⟩
  · dsimp only [sosaStrideLayout, BlockPoolLayout.endOf, BlockPoolLayout.tailRingCap, packedWords]
    exact sosaStrideLayout.hdisj_of_le (by decide) (by decide) (by decide) (by decide) (by decide)
  · dsimp only [sosaStrideLayout, BlockPoolLayout.endOf, BlockPoolLayout.tailRingCap, packedWords]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- SOSA tail-ring capacity `6 * M * K + 16 * M` fits inside `epochMetaWordsWhp`'s
`packedWords (8 * M * K) ptrB w` budget for every `(M, K, ptrB, w)` with `64 ≤ K`. -/
theorem sosa_tailRing_budget_fits {M K ptrB w : ℕ} (hK : 64 ≤ K) :
    packedWords (6 * M * K + 16 * M) ptrB w ≤ packedWords (8 * M * K) ptrB w := by
  have hcap : 6 * M * K + 16 * M ≤ 8 * M * K := by
    have : 16 * M ≤ 2 * M * K := by nlinarith
    linarith
  unfold packedWords
  exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.add_le_add_right (Nat.mul_le_mul_right ptrB hcap) w) 1)) 2

private theorem fp_lt_of_bounds {L : BlockPoolLayout} {fr : ℕ}
    (h0 : L.hdrBase + 8 ≤ fr) (h1 : L.endOf L.bktMetaBase (L.bktStride * L.M) ≤ fr)
    (h2 : L.endOf L.slabOfBase (L.M * L.maxSlabs) ≤ fr)
    (h3 : L.endOf L.tailRingBase L.tailRingCap ≤ fr)
    (h4 : L.endOf L.blkBase (4 * L.maxBlks) ≤ fr)
    (h5 : L.endOf L.tailOwnerBase (16 * L.M * L.K) ≤ fr) :
    L.inFrontier fr := by
  intro a ha
  simp only [BlockPoolLayout.footprint, Set.mem_union] at ha
  rcases ha with ((((h | h) | h) | h) | h) | h
  · exact (Set.mem_Ico.mp h).2.trans_le h0
  · exact (Set.mem_Ico.mp h).2.trans_le h1
  · exact (Set.mem_Ico.mp h).2.trans_le h2
  · exact (Set.mem_Ico.mp h).2.trans_le h3
  · exact (Set.mem_Ico.mp h).2.trans_le h4
  · exact (Set.mem_Ico.mp h).2.trans_le h5

/-- Seed `sosaStrideLayout`'s B+-tree caller slots `5..15` with sentinel value `13`, run
`initMetaProg`, and verify `BlockPoolRep`, `BktMetaOtherFrame`, and sentinel preservation. -/
theorem initMeta_sosa_sentinel_pres :
    let s₀ : Memory.State :=
      ⟨writePacked sosaStrideLayout.bktMetaBase 10 13 (fun _ => 0) 10 13, 2000⟩
    let t := (Memory.spec 13).clientState s₀ (initMetaProg sosaStrideLayout)
    t.frontier = 2000 ∧
    BlockPoolRep sosaStrideLayout (BlockPoolState.empty 1 64 2) t.mem ∧
    sosaStrideLayout.BktMetaOtherFrame s₀.mem t.mem ∧
    sosaStrideLayout.rdBktMeta t.mem (16 * 0 + 10) = 13 := by
  let s₀ : Memory.State :=
    ⟨writePacked sosaStrideLayout.bktMetaBase 10 13 (fun _ => 0) 10 13, 2000⟩
  have hwf : Memory.WellFormed 13 s₀ := ⟨by decide, fun a => by
    dsimp only [s₀]
    by_cases ha : a ∈ Set.Ico sosaStrideLayout.bktMetaBase
        (sosaStrideLayout.bktMetaBase + packedWords 16 10 13)
    · exact writePacked_lt_two_pow (by decide) (fun _ => by decide) 10 13 a
    · rw [writePacked_outside (by decide) _ (by decide : 10 < 16) 13 ha]
      decide⟩
  have hfr : sosaStrideLayout.inFrontier s₀.frontier :=
    fp_lt_of_bounds (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, ft, hrep, hbm⟩ := (framedTriple_iff_realization.mp
    (initMetaProg_framedTriple hwf sosaStrideLayout_valid hfr)).2.2.2
  dsimp only
  rw [clientState_width 13]
  refine ⟨ft, hrep, hbm, ?_⟩
  refine (hbm 0 (by decide) 10 (by decide) (by decide)).trans ?_
  exact readPacked_writePacked_self _ _ _ _ _ (by decide)

/-- 1-item `BlockPoolState` built from `empty 1 64 1` via `rawPostAppend 0`. -/
@[expose] def oneItemState : BlockPoolState :=
  (BlockPoolState.empty 1 64 1).rawPostAppend 0

/-- Packed memory array realizing `oneItemState` under `tightSodaLayout`. -/
@[expose] def oneItemMem : ℕ → ℕ :=
  Function.update (Function.update (writePacked 8 9 11 (fun _ => 0) 1 1) 0 1) 2 1

private theorem oneItemMem_outside {a : ℕ} (ha : a ∉ Set.Ico 8 (8 + packedWords 5 9 11))
    (ha0 : a ≠ 0) (ha2 : a ≠ 2) : oneItemMem a = 0 := by
  unfold oneItemMem
  rw [Function.update_of_ne ha2, Function.update_of_ne ha0,
    writePacked_outside (by decide) _ (by decide : 1 < 5) 1 ha]

private theorem oneItem_core_and_coords :
    oneItemState.CoreValid ∧ oneItemState.nSide = 1 ∧ oneItemState.bktCount 0 = 1 ∧
    oneItemState.toPhys 0 0 = 0 := by
  have hspec := (BlockPoolState.empty_balanced (M := 1) (K := 64) (maxSlabs := 1)
    (by decide) (by decide)).rawPostAppend_spec (b := 0) (by decide) (by decide)
  have htp : oneItemState.toPhys 0 0 = 0 := by
    simpa [oneItemState, BlockPoolState.bktCount, BlockPoolState.empty] using
      hspec.2.2.2.2.2.2.2.2.1
  exact ⟨hspec.1.core, by simpa [oneItemState, BlockPoolState.empty] using hspec.2.2.2.2.1,
    by simpa [oneItemState, BlockPoolState.bktCount, BlockPoolState.empty] using hspec.2.2.2.2.2.1,
    htp⟩

private theorem oneItem_bkt_eq {j : ℕ} (hj : j < 5) :
    readPacked 8 9 11 oneItemMem j = if j = 1 then 1 else 0 := by
  have hpw5 : packedWords 5 9 11 = 7 := by decide
  have hbm_disj : Disjoint (Set.Ico 8 15) {0, 2} :=
    Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ => by
      simp only [Set.mem_Ico, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      omega
  rw [readPacked_congr (mem₂ := writePacked 8 9 11 (fun _ => 0) 1 1) (by decide : 0 < 11)
    (fun a ⟨ha1, ha2⟩ => by
      have ha_bm : a ∈ Set.Ico 8 15 := ⟨ha1, by simpa [hpw5] using ha2⟩
      have hne := Set.disjoint_left.mp hbm_disj ha_bm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
      simp [oneItemMem, hne.1, hne.2]) hj]
  split_ifs with hj1
  · subst hj1
    exact readPacked_writePacked_self 8 9 11 _ 1 (by decide)
  · rw [readPacked_writePacked_of_ne (by decide) _ hj1]
    exact readPacked_zero (mem := fun _ => 0) rfl rfl

private theorem oneItem_hz_reg {base N idx : ℕ} (hb : 15 ≤ base) (hidx : idx < N) :
    readPacked base 9 11 oneItemMem idx = 0 := by
  have hpw5 : packedWords 5 9 11 = 7 := by decide
  have hlt := wordOffset_add_one_lt_packedWords (N := N) (k := 9) (by decide : 0 < 11) hidx
  have hnot : ∀ a, 15 ≤ a → a ∉ Set.Ico 8 (8 + packedWords 5 9 11) := fun a ha hm => by
    simp only [Set.mem_Ico, hpw5] at hm
    omega
  exact readPacked_zero (oneItemMem_outside (hnot _ (by omega)) (by omega) (by omega))
    (oneItemMem_outside (hnot _ (by omega)) (by omega) (by omega))

private theorem oneItem_state_facts :
    oneItemState.q 0 = 0 ∧ oneItemState.r 0 = 1 ∧ oneItemState.head 0 = 0 ∧
    oneItemState.actCode 0 = 0 ∧ oneItemState.bFull = 0 ∧
    oneItemState.nSide = 1 ∧ oneItemState.tbHighWater = 1 ∧
    oneItemState.unresLen = 0 ∧ oneItemState.freeTbTop = 0 ∧
    (∀ b, b < oneItemState.M → b = 0) ∧
    (∀ t, oneItemState.LiveTail t → t = 0) := by
  have hlt : (BlockPoolState.empty 1 64 1).rem + 1 < (BlockPoolState.empty 1 64 1).K := by
    decide
  have hraw : oneItemState =
      let bp := BlockPoolState.empty 1 64 1
      let bp₁ := bp.bindTailSlot 0 ((bp.head 0 + bp.r 0) % (6 * bp.K))
        (bp.blkMeta2 bp.bFull * bp.K + bp.rem)
      { bp₁ with nSide := bp.nSide + 1, r := Function.update bp.r 0 (bp.r 0 + 1) } := by
    unfold oneItemState BlockPoolState.rawPostAppend
    exact ite_eq_left hlt
  have hs : oneItemState.q 0 = 0 ∧ oneItemState.r 0 = 1 ∧ oneItemState.head 0 = 0 ∧
      oneItemState.actCode 0 = 0 ∧ oneItemState.bFull = 0 ∧
      oneItemState.nSide = 1 ∧ oneItemState.tbHighWater = 1 ∧
      oneItemState.unresLen = 0 ∧ oneItemState.freeTbTop = 0 ∧ oneItemState.M = 1 := by
    simp [hraw, BlockPoolState.bFull, BlockPoolState.bindTailSlot, BlockPoolState.empty]
  refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, fun b hb => by omega, ?_⟩
  intro t ⟨b, hb, k, _, hk, htr⟩
  obtain rfl : b = 0 := by omega
  obtain rfl : k = 0 := by omega
  simpa [hraw, BlockPoolState.bindTailSlot, BlockPoolState.empty, BlockPoolState.rem, hs.2.2.1]
    using htr.symm

private theorem oneItem_bkt_rep {b : ℕ} (hb : b < tightSodaLayout.M) :
    tightSodaLayout.rdBktMeta oneItemMem (tightSodaLayout.bktStride * b) = oneItemState.q b ∧
    tightSodaLayout.rdBktMeta oneItemMem (tightSodaLayout.bktStride * b + 1) =
      oneItemState.r b ∧
    tightSodaLayout.rdBktMeta oneItemMem (tightSodaLayout.bktStride * b + 2) =
      oneItemState.head b ∧
    tightSodaLayout.rdBktMeta oneItemMem (tightSodaLayout.bktStride * b + 3) =
      oneItemState.actCode b := by
  obtain ⟨hq0, hr1, hhd0, hac0, _, _, _, _, _, hbM, _⟩ := oneItem_state_facts
  obtain rfl : b = 0 := hbM _ hb
  rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add, Nat.zero_add]
  have hm : ∀ {j}, j < 5 → tightSodaLayout.rdBktMeta oneItemMem j = if j = 1 then 1 else 0 :=
    oneItem_bkt_eq
  exact ⟨(hm (j := 0) (by decide)).trans hq0.symm, (hm (j := 1) (by decide)).trans hr1.symm,
    (hm (j := 2) (by decide)).trans hhd0.symm, (hm (j := 3) (by decide)).trans hac0.symm⟩

private theorem oneItem_rep : BlockPoolRep tightSodaLayout oneItemState oneItemMem := by
  obtain ⟨hq0, _, _, hac0, hbf0, hns1, htb1, hunres, hfree, hbM, hlt⟩ := oneItem_state_facts
  have hpw5 : packedWords 5 9 11 = 7 := by decide
  have hh : ∀ j < 8, j ≠ 0 → j ≠ 2 → oneItemMem j = 0 := fun j _ h0 h2 =>
    oneItemMem_outside (fun hm => by
      simp only [Set.mem_Ico, hpw5] at hm
      omega) h0 h2
  have hb0 : ∀ {b}, b < tightSodaLayout.M → b = 0 := fun hb => hbM _ hb
  exact
    { M_eq := rfl, K_eq := rfl, maxSlabs_eq := rfl, nSide_lt := by decide, nSide_fits := by decide
      hdr_nSide := by simp [oneItemMem, tightSodaLayout, hns1]
      hdr_unresLen := hh 1 (by decide) (by decide) (by decide)
      hdr_tbHighWater := by simp [oneItemMem, tightSodaLayout, htb1]
      hdr_freeTbTop := hh 3 (by decide) (by decide) (by decide)
      hdr_topSwapAct := hh 4 (by decide) (by decide) (by decide)
      hdr_topSwapSrc := hh 5 (by decide) (by decide) (by decide)
      hdr_topSwapDst := hh 6 (by decide) (by decide) (by decide)
      hdr_topSwapCur := hh 7 (by decide) (by decide) (by decide)
      bkt_q := fun _ hb => (oneItem_bkt_rep hb).1
      bkt_r := fun _ hb => (oneItem_bkt_rep hb).2.1
      bkt_head := fun _ hb => (oneItem_bkt_rep hb).2.2.1
      bkt_actCode := fun _ hb => (oneItem_bkt_rep hb).2.2.2
      bkt_actBlk := fun b hb h => hb0 hb ▸ absurd hac0 h
      bkt_slabOf := fun b hb _ hvp => (by
        rw [hb0 hb, hq0] at hvp
        omega : False).elim
      bkt_tailRing := fun b hb k _ hk => by
        obtain rfl := hb0 hb
        obtain rfl : k = 0 := by omega
        exact oneItem_hz_reg (by decide) (by decide : 0 * (6 * 64) + (0 + 0) % (6 * 64) < 384 + 16)
      blkTag := fun P hP => (by
        rw [hbf0] at hP
        omega : P = 0) ▸ oneItem_hz_reg (by decide) (by decide : 0 < 4)
      blkMeta1 := fun P hP => (by
        rw [hbf0] at hP
        omega : False).elim
      blkMeta2 := fun P hP => (by
        rw [hbf0] at hP
        omega : P = 0) ▸ oneItem_hz_reg (by decide) (by decide : 2 < 4)
      unresStack := fun _ h => absurd (hunres ▸ h) (Nat.not_lt_zero _)
      freeTbStack := fun _ h => absurd (hfree ▸ h) (Nat.not_lt_zero _)
      tbPhysBlk := fun P hP _ => (by
        rw [hbf0] at hP
        omega : P = 0) ▸ oneItem_hz_reg (by decide) (by decide : 6 * 1 * 64 + 1 < 400)
      tailOwnerBkt := fun t ht => (hlt t ht) ▸ oneItem_hz_reg (by decide) (by decide : 0 < 1024)
      tailOwnerRing := fun t ht => (hlt t ht) ▸ oneItem_hz_reg (by decide) (by decide : 1 < 1024) }

/-- Live 1-item execution witness exercising `readNSideProg`, `readBktCountProg`, and
`toPhysProg` on `tightSodaLayout`. -/
theorem live_oneItem_queries :
    let s : Memory.State := ⟨oneItemMem, 1200⟩
    (Memory.spec 11).clientResult s (readNSideProg tightSodaLayout) = 1 ∧
    (Memory.spec 11).clientResult s (readBktCountProg (tightSodaLayout, 0)) = 1 ∧
    (Memory.spec 11).clientResult s (toPhysProg (tightSodaLayout, (0, 0))) = 0 := by
  let s : Memory.State := ⟨oneItemMem, 1200⟩
  have hfr : tightSodaLayout.inFrontier s.frontier :=
    fp_lt_of_bounds (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hcv, _, hbc, htp⟩ := oneItem_core_and_coords
  have hns := (framedTriple_iff_realization.mp (readNSideProg_framedTriple (w := 11)
    (by decide : tightSodaLayout.hdrBase < s.frontier))).2.2.2.1
  have hrc := (framedTriple_iff_realization.mp (readBktCountProg_framedTriple tightSodaLayout_valid
    hfr oneItem_rep (b := 0) (by decide))).2.2.2.1
  have hbc0 : 0 < oneItemState.bktCount 0 := by
    rw [hbc]
    decide
  have hrtp := (framedTriple_iff_realization.mp (toPhysProg_framedTriple tightSodaLayout_valid hfr
    oneItem_rep hcv (by decide) hbc0)).2.2.2.1
  exact ⟨by simpa [clientResult_width 11, s, oneItemMem, tightSodaLayout] using hns,
    (clientResult_width 11 _ _).trans (hrc.trans hbc),
    (clientResult_width 11 _ _).trans (hrtp.trans htp)⟩

/-- Composed metadata query pairing `readBktCountProg` and `toPhysProg` for `RealizesBounded`
testing. -/
@[expose] def queryBktAndPhysProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (L, (b, loc)) => do
    let cnt ← readBktCountProg (L, b)
    let p ← toPhysProg (L, (b, loc))
    pure (cnt, p)

/-- Parameter-free `RealizesBounded .exact` (`work = 0`) witness for `queryBktAndPhysProg`. -/
theorem realizesBounded_queryBktAndPhys :
    RealizesBounded .exact queryBktAndPhysProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) ToPhysPre (fun _ _ => 0) := by
  have hrc := realizesBounded_readBktCount
  have htp := realizesBounded_toPhys
  realize
  all_goals
    rcases d with ⟨L, ⟨b, loc⟩⟩
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hloc⟩ := h
    have hft1 := framedTriple_iff_realization.mp
      (readBktCountProg_framedTriple hval hfr hrep hb)
    have hft2 := framedTriple_iff_realization.mp
      (toPhysProg_framedTriple hval hfr hrep hcv hb hloc)
    first
    | exact ⟨bp, hval, hfr, hrep, hcv, hb⟩
    | (rw [hft1.2.2.2.2]
       exact ⟨bp, hval, hfr, hrep, hcv, hb, hloc⟩)

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaQueries
