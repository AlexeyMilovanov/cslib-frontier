/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeMetaProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.Params
public import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame

/-!
# Concrete Behavioral and Native Word-RAM Tests for Large-Epoch Hashing Primitives

Exercises `LargeMetaProg` via plain imports:
1. Non-vacuous instantiation of `largeEpoch_param_bounds` (all 13 packed-array table entry-count
   bounds, all 7 layout entry bit-widths, and `Nat.log 2 N < w`), recording representative bounds
   at `N = whpThreshold 1`, `w = bMinWhp 1 + 1`.
2. Concrete small `FeistelHashLayout` (`w = 16`, `w₀ = 8`, `rBits = 2`, `cTab = 1`, `dTab = 1`,
   `bChar = 2`, `bBits = 2`) with non-zero stored seed words verifying:
   - `evalSaltedBoundedProg_framedTriple` at non-zero salt `salt = 1` (`s_max = 2`, output `1`),
     `feistelSplitBoundedProg_framedTriple` (`53 ↦ (3, 13)`), and
     `feistelReconBoundedProg_framedTriple` (`(3, 13) ↦ 53`) at a state with
     `¬Fits 16 s.frontier` (confirming the read-only `FramedTriple` specs require neither
     `Fits L.w s.frontier` nor `EvalSaltedBoundedPre`), preserving sentinel `mem 0 = 1234`, plus
     unconditional `memoryCost_evalSaltedBoundedProg`.
   - Frontier-independence of `EvalSaltedBoundedPre` (witnessed at `s.frontier = 0`).
3. Native compiled Word-RAM `ExecBounded` + `¬ReadsWidth` + `[.halt]`-rejection (`y ≠ x`)
   plain-import witnesses for all three public `RealizesBounded .exact` certificates in
   `LargeMetaProg` (`evalSaltedBoundedProg`, `feistelSplitBoundedProg`, `feistelReconBoundedProg`).
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeMeta

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open Cslib.DataStructure.HashFamily.WordRAM
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport

/-- Bottom-table word offset for the concrete small `FeistelHashLayout` test fixture. -/
abbrev feistelOb : ℕ := BitPackedDoubleTabulation.offBot 16 1 1 2

/-- Concrete small 16-bit `FeistelHashLayout` (`w₀ = 8`, `rBits = 2`, `cTab = 1`, `dTab = 1`,
`bChar = 2`, `bBits = 2`). -/
abbrev feistelL : FeistelHashLayout := ⟨1, feistelOb, 16, 8, 2, 1, 1, 2, 2⟩

/-- Concrete memory storing non-zero seed words `3`, `58446`, `156` and sentinel `mem 0 = 1234`. -/
abbrev feistelMem : ℕ → ℕ := fun a =>
  if a = 0 then 1234 else if a = 1 then 3 else if a = 2 then 58446 else
  if a = 1 + feistelOb then 156 else 0

private abbrev feistelFr : ℕ := 1 + BitPackedDoubleTabulation.space 16 1 1 2 2

private abbrev feistelS : Memory.State := ⟨feistelMem, feistelFr⟩

/-- Concrete initial memory state with frontier `2 ^ 16 + 100` exceeding `2 ^ feistelL.w`,
exercising the read-only `FramedTriple` specs without `Fits feistelL.w s.frontier`. -/
abbrev feistelSUnfit : Memory.State := ⟨feistelMem, 2 ^ 16 + 100⟩

private abbrev feistelTheta : BitPackedDoubleTabulation.Seed 8 1 1 2 2 :=
  { alpha := ⟨3, by decide⟩
    top := fun i j ch => ⟨readPacked 2 2 16 feistelMem ((j.val * 2 + i.val) * 4 + ch.val),
      readPacked_lt ..⟩
    bot := fun j ch => ⟨readPacked (1 + feistelOb) 2 16 feistelMem (j.val * 4 + ch.val),
      readPacked_lt ..⟩ }

private theorem feistel_hmem_fit : ∀ a, Fits 16 (feistelMem a) := fun a => by
  dsimp only [feistelMem]
  split_ifs <;> decide

private theorem feistel_hrep (fr : ℕ) :
    BitPackedDoubleTabulation.SeedRep 1 16 8 1 1 2 2 feistelTheta
      (⟨feistelMem, fr⟩ : Memory.State).mem :=
  ⟨rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

private theorem feistel_hsalt_pre (fr : ℕ) :
    EvalSaltedBoundedPre 16 (feistelL, (1, 53)) ⟨feistelMem, fr⟩ :=
  ⟨rfl, by decide, by decide, by decide, by decide, rfl,
    (by decide : feistelMem 1 < 2 ^ 7),
    by decide, by decide, by decide, by decide, by decide⟩

private theorem feistel_hq_pre (fr : ℕ) :
    EvalSaltedBoundedPre 16 (feistelL, (0, 13)) ⟨feistelMem, fr⟩ :=
  ⟨rfl, by decide, by decide, by decide, by decide, rfl,
    (by decide : feistelMem 1 < 2 ^ 7),
    by decide, by decide, by decide, by decide, by decide⟩

/-- Non-vacuous witness for `largeEpoch_param_bounds` (all 13 table entry-count bounds, all 7
layout entry bit-widths, and `Nat.log 2 N < w`), recording representative bounds at `c = 1`,
`N = whpThreshold 1`, `w = bMinWhp 1 + 1`. -/
theorem test_largeMeta_paramBounds :
    let N := whpThreshold 1
    globalPtrBits N ≤ bMinWhp 1 + 1 ∧
    16 * numBucketsWhp N ≤ N ∧
    numBucketsWhp N * maxSlabsPerBktWhp N ≤ N ∧
    totalBTreeNodesWhp N ≤ N ∧
    16 * maxTailWhp N ≤ N := by
  intro N
  have hfit : Fits (bMinWhp 1 + 1) N := by
    change whpThreshold 1 < 2 ^ (bMinWhp 1 + 1)
    rw [whpThreshold_eq]
    exact Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
  obtain ⟨hptr_w, _, _, _, _, _, _, _, _, _, h16M, hslabBkt, _, _, htail, hbt, _, _, _, _, _⟩ :=
    largeEpoch_param_bounds (c := 1) (w := bMinWhp 1 + 1) (N := N) le_rfl hfit
  exact ⟨hptr_w, h16M, hslabBkt, hbt, htail⟩

private theorem evalSalted_feistel_eq :
    (BitPackedDoubleTabulation.evalSalted 256 8 2 1 1 2 2 2 feistelTheta
      (⟨1, by decide⟩, ⟨53, by decide⟩)).val = 1 := by
  rw [← (BitPackedDoubleTabulation.evalProg_spec (R := 2) (by decide) (by decide)
    (feistel_hrep feistelFr) ⟨1, by decide⟩ ⟨53, by decide⟩).1]
  decide

private theorem evalSaltedZero_feistel_13 :
    BitPackedDoubleTabulation.evalSaltedZero 256 feistelL.w₀ feistelL.rBits
      feistelL.cTab feistelL.dTab feistelL.bChar feistelL.bBits feistelTheta 13 = 2 := by
  simp only [BitPackedDoubleTabulation.evalSaltedZero, show (13 : ℕ) < 256 by decide, ↓reduceDIte]
  rw [← (BitPackedDoubleTabulation.evalProg_spec (R := 2) (by decide) (by decide)
    (feistel_hrep feistelFr) ⟨0, by decide⟩ ⟨13, by decide⟩).1]
  decide

/-- Read-only `FramedTriple` tests for `evalSaltedBoundedProg`, `feistelSplitBoundedProg`, and
`feistelReconBoundedProg` at `feistelSUnfit` (`¬Fits 16 feistelSUnfit.frontier`), verifying
non-zero salted output `1`, Feistel split `53 ↦ (3, 13)`, Feistel reconstruct `(3, 13) ↦ 53`,
sentinel `mem 0 = 1234`, unconditional `memoryCost_evalSaltedBoundedProg = 7`, and
frontier-independence of `EvalSaltedBoundedPre` at `s.frontier = 0`. -/
theorem test_largeMeta_framedTriple_unfit_frontier :
    let saltRes := (Memory.spec 0).clientResult feistelSUnfit
      (evalSaltedBoundedProg (feistelL, (1, 53)))
    let splitRes := (Memory.spec 0).clientResult feistelSUnfit
      (feistelSplitBoundedProg (feistelL, 53))
    let splitSt := (Memory.spec 0).clientState feistelSUnfit
      (feistelSplitBoundedProg (feistelL, 53))
    let reconRes := (Memory.spec 0).clientResult splitSt
      (feistelReconBoundedProg (feistelL, splitRes))
    let reconSt := (Memory.spec 0).clientState splitSt
      (feistelReconBoundedProg (feistelL, splitRes))
    ¬Fits 16 feistelSUnfit.frontier ∧
    EvalSaltedBoundedPre 16 (feistelL, (1, 53)) ⟨feistelMem, 0⟩ ∧
    saltRes = 1 ∧ splitRes = (3, 13) ∧
    splitSt = feistelSUnfit ∧ reconSt = feistelSUnfit ∧ reconSt.mem 0 = 1234 ∧ reconRes = 53 ∧
    memoryCost (evalSaltedBoundedProg (⟨1, 999, 16, 8, 2, 1, 1, 2, 2⟩, (1, 53)))
      feistelSUnfit = 7 := by
  intro saltRes splitRes splitSt reconRes reconSt
  have hfr_unfit : 1 + BitPackedDoubleTabulation.space 16 1 1 2 2 ≤ feistelSUnfit.frontier := by
    decide
  have hsalt_ft := evalSaltedBoundedProg_framedTriple (U := 256) (s_max := 10) (L := feistelL)
    (s := feistelSUnfit) (by decide) (by decide) rfl (feistel_hrep _) hfr_unfit
    ⟨1, by decide⟩ (by decide) ⟨53, by decide⟩
  obtain ⟨_, _, _, hsalt_res, _⟩ := framedTriple_iff_realization.mp hsalt_ft
  have hft_s := feistelSplitBoundedProg_framedTriple (U := 256) (L := feistelL)
    (s := feistelSUnfit) (by decide) (by decide) rfl (feistel_hrep _) hfr_unfit ⟨53, by decide⟩
  obtain ⟨_, _, _, hres_s, hst_s⟩ := framedTriple_iff_realization.mp hft_s
  dsimp only at hres_s hst_s
  have hsplit_eq : splitRes = (3, 13) := by
    dsimp only [splitRes]
    rw [hres_s]
    simp only [feistelBucket, keyLow, show keyQuotient feistelL.bBits 53 = 13 by decide,
      evalSaltedZero_feistel_13]
    decide
  have hq2_lt : splitRes.2 < 256 := by
    rw [hsplit_eq]
    decide
  have hrep_split : BitPackedDoubleTabulation.SeedRep 1 16 8 1 1 2 2 feistelTheta splitSt.mem := by
    dsimp only [splitSt]
    rw [hst_s]
    exact feistel_hrep _
  have hfr_split : 1 + BitPackedDoubleTabulation.space 16 1 1 2 2 ≤ splitSt.frontier := by
    dsimp only [splitSt]
    rw [hst_s]
    exact hfr_unfit
  have hft_r := feistelReconBoundedProg_framedTriple (U := 256) (L := feistelL) (s := splitSt)
    (bkt := splitRes.1) (qVal := splitRes.2) (by decide) (by decide) hq2_lt
    rfl hrep_split hfr_split
  obtain ⟨_, _, _, hres_r, hst_r⟩ := framedTriple_iff_realization.mp hft_r
  have hrecon_mem0 : reconSt.mem 0 = 1234 := by
    dsimp only [reconSt]
    rw [hst_r]
    dsimp only [splitSt]
    rw [hst_s]
    rfl
  refine ⟨by decide, feistel_hsalt_pre 0, hsalt_res.trans evalSalted_feistel_eq, hsplit_eq, hst_s,
    hst_r.trans hst_s, hrecon_mem0,
    ?_, memoryCost_evalSaltedBoundedProg ..⟩
  dsimp only [reconRes]
  rw [hres_r, hsplit_eq]
  simp only [feistelReconstruct, evalSaltedZero_feistel_13]
  decide

private theorem ne_of_out_ne {r : ℕ} {out : Fin r} {x y : Data r} {v : ℕ}
    (hy : y.regs out = v) (hx : x.regs out = 0) (hv : v ≠ 0) : y ≠ x :=
  fun h => hv (by rw [← hy, h, hx])

/-- Native compiled Word-RAM `ExecBounded` + `¬ReadsWidth` + `y ≠ x` witnesses for all three
public `RealizesBounded .exact` certificates in `LargeMetaProg` (`evalSaltedBoundedProg`,
`feistelSplitBoundedProg`, `feistelReconBoundedProg`), explicitly exposing initial memory,
frontier, encoded inputs, zeroed output registers, `clientState`, and `clientResult`. -/
theorem test_native_execBounded_largeMeta :
    let fr0 := 1 + BitPackedDoubleTabulation.space 16 1 1 2 2
    let s0 : Memory.State := ⟨feistelMem, fr0⟩
    (∃ (r T : ℕ) (c : Code .exact r) (fr out : Fin r)
      (src : Fin (WordEncoding.width (FeistelHashLayout × (ℕ × ℕ))) → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ ExecBounded 16 (y.regs fr) c x y T ∧
      x.mem = feistelMem ∧ x.regs fr = fr0 ∧
      x.regs ∘ src = WordEncoding.encode (feistelL, (1, 53)) ∧ x.regs out = 0 ∧
      memoryState fr y =
        (Memory.spec 0).clientState s0 (evalSaltedBoundedProg (feistelL, (1, 53))) ∧
      y.regs out = (Memory.spec 0).clientResult s0 (evalSaltedBoundedProg (feistelL, (1, 53))) ∧
      y.regs out = 1 ∧ y ≠ x) ∧
    (∃ (r T : ℕ) (c : Code .exact r) (fr o0 o1 : Fin r)
      (src : Fin (WordEncoding.width (FeistelHashLayout × ℕ)) → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ ExecBounded 16 (y.regs fr) c x y T ∧
      x.mem = feistelMem ∧ x.regs fr = fr0 ∧
      x.regs ∘ src = WordEncoding.encode (feistelL, 53) ∧ x.regs o0 = 0 ∧ x.regs o1 = 0 ∧
      memoryState fr y = (Memory.spec 0).clientState s0 (feistelSplitBoundedProg (feistelL, 53)) ∧
      (y.regs o0, y.regs o1) =
        (Memory.spec 0).clientResult s0 (feistelSplitBoundedProg (feistelL, 53)) ∧
      y.regs o0 = 3 ∧ y.regs o1 = 13 ∧ y ≠ x) ∧
    (∃ (r T : ℕ) (c : Code .exact r) (fr out : Fin r)
      (src : Fin (WordEncoding.width (FeistelHashLayout × (ℕ × ℕ))) → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ ExecBounded 16 (y.regs fr) c x y T ∧
      x.mem = feistelMem ∧ x.regs fr = fr0 ∧
      x.regs ∘ src = WordEncoding.encode (feistelL, (3, 13)) ∧ x.regs out = 0 ∧
      memoryState fr y =
        (Memory.spec 0).clientState s0 (feistelReconBoundedProg (feistelL, (3, 13))) ∧
      y.regs out = (Memory.spec 0).clientResult s0 (feistelReconBoundedProg (feistelL, (3, 13))) ∧
      y.regs out = 53 ∧ y ≠ x) := by
  have hsalt_ft := framedTriple_iff_realization.mp <|
    evalSaltedBoundedProg_framedTriple (U := 256) (s_max := 2) (L := feistelL) (s := feistelS)
      (by decide) (by decide) rfl (feistel_hrep _) le_rfl
      ⟨1, by decide⟩ (by decide) ⟨53, by decide⟩
  have hsplit_ft := framedTriple_iff_realization.mp <|
    feistelSplitBoundedProg_framedTriple (U := 256) (L := feistelL) (s := feistelS)
      (by decide) (by decide) rfl (feistel_hrep _) le_rfl ⟨53, by decide⟩
  have hrecon_ft := framedTriple_iff_realization.mp <|
    feistelReconBoundedProg_framedTriple (U := 256) (L := feistelL) (s := feistelS)
      (bkt := 3) (qVal := 13) (by decide) (by decide) (by decide) rfl (feistel_hrep _) le_rfl
  have hsplit_eq : (Memory.spec 0).clientResult feistelS (feistelSplitBoundedProg (feistelL, 53)) =
      (3, 13) := by
    rw [hsplit_ft.2.2.2.1]
    simp only [feistelBucket, keyLow, show keyQuotient feistelL.bBits 53 = 13 by decide,
      evalSaltedZero_feistel_13]
    decide
  have hrecon_eq : (Memory.spec 0).clientResult feistelS
      (feistelReconBoundedProg (feistelL, (3, 13))) = 53 := by
    rw [hrecon_ft.2.2.2.1]
    simp only [feistelReconstruct, evalSaltedZero_feistel_13]
    decide
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨r, _, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hsrc, hxout, hy, hm, hout⟩ :=
      runNativeBounded realizesBounded_evalSaltedBounded (w := 16) (fr := feistelFr)
        (d := (feistelL, (1, 53))) (xMem := feistelMem) (by decide) feistel_hmem_fit
        (fun i => by fin_cases i <;> decide) (feistel_hsalt_pre feistelFr) hsalt_ft.1
    have hms : memoryState fr x = feistelS := Memory.State.ext hxmem hxfr
    rw [hms, clientState_width 16] at hm
    have hout0 : y.regs (out 0) =
        (Memory.spec 0).clientResult feistelS (evalSaltedBoundedProg (feistelL, (1, 53))) := by
      have h := hout 0
      rwa [hms, clientResult_width 16] at h
    have ho : y.regs (out 0) = 1 := hout0.trans (hsalt_ft.2.2.2.1.trans evalSalted_feistel_eq)
    exact ⟨r, _, c, fr, out 0, src, x, y, hnw, hy, hxmem, hxfr, hsrc, hxout 0, hm, hout0, ho,
      ne_of_out_ne ho (hxout 0) (by decide)⟩
  · obtain ⟨r, _, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hsrc, hxout, hy, hm, hout⟩ :=
      runNativeBounded realizesBounded_feistelSplit (w := 16) (fr := feistelFr)
        (d := (feistelL, 53)) (xMem := feistelMem) (by decide) feistel_hmem_fit
        (fun i => by fin_cases i <;> decide) ⟨by decide, feistel_hq_pre feistelFr⟩ hsplit_ft.1
    have hms : memoryState fr x = feistelS := Memory.State.ext hxmem hxfr
    rw [hms, clientState_width 16] at hm
    have hout0 : y.regs (out 0) =
        ((Memory.spec 0).clientResult feistelS (feistelSplitBoundedProg (feistelL, 53))).1 := by
      have h := hout 0
      rwa [hms, clientResult_width 16] at h
    have hout1 : y.regs (out 1) =
        ((Memory.spec 0).clientResult feistelS (feistelSplitBoundedProg (feistelL, 53))).2 := by
      have h := hout 1
      rwa [hms, clientResult_width 16] at h
    have ho0 : y.regs (out 0) = 3 := hout0.trans (congrArg Prod.fst hsplit_eq)
    have ho1 : y.regs (out 1) = 13 := hout1.trans (congrArg Prod.snd hsplit_eq)
    exact ⟨r, _, c, fr, out 0, out 1, src, x, y, hnw, hy, hxmem, hxfr, hsrc, hxout 0, hxout 1,
      hm, Prod.ext hout0 hout1, ho0, ho1, ne_of_out_ne ho0 (hxout 0) (by decide)⟩
  · obtain ⟨r, _, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hsrc, hxout, hy, hm, hout⟩ :=
      runNativeBounded realizesBounded_feistelRecon (w := 16) (fr := feistelFr)
        (d := (feistelL, (3, 13))) (xMem := feistelMem) (by decide) feistel_hmem_fit
        (fun i => by fin_cases i <;> decide) ⟨by decide, by decide, feistel_hq_pre feistelFr⟩
        hrecon_ft.1
    have hms : memoryState fr x = feistelS := Memory.State.ext hxmem hxfr
    rw [hms, clientState_width 16] at hm
    have hout0 : y.regs (out 0) =
        (Memory.spec 0).clientResult feistelS (feistelReconBoundedProg (feistelL, (3, 13))) := by
      have h := hout 0
      rwa [hms, clientResult_width 16] at h
    have ho : y.regs (out 0) = 53 := hout0.trans hrecon_eq
    exact ⟨r, _, c, fr, out 0, src, x, y, hnw, hy, hxmem, hxfr, hsrc, hxout 0, hm, hout0, ho,
      ne_of_out_ne ho (hxout 0) (by decide)⟩

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeMeta
