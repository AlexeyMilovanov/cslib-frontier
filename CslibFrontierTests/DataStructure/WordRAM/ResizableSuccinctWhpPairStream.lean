/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PairStreamProg
public import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame

/-!
# Concrete Behavioral and Native Word-RAM Tests for `PairStreamProg`

Exercises `PairStreamProg` via plain imports:
1. Full-width `V = 2 ^ w` (`w = 8`, `qBits = 8`, `vBits = 8`) 2-slice `writePair` /
   `readPairGenProg` readback (`pairQuotAt`, `pairValAt`), cross-slot isolation, sentinel
   preservation, unconditional `wellFormed_writePair` at a sub-array frontier (`frontier = 2`) and
   at `w = 0`, `readPairGenProg_framedTriple` without width premises, and
   `writePairGenProg_framedTriple` at a slot-local sub-buffer frontier (`frontier = 4 < 7`).
2. Non-zero word-carry bit-offset advance (`w = 8`, `qBits = 6`, `vBits = 5`, slot `2`: bit `22`
   gives `wOffQ = 2`, `bOffQ = 6`, `bOffQ + qBits = 12 ≥ 8`, carrying `+1` word to `wOffV = 3`,
   `bOffV = 4` at bit `28`), exercising pure readback, cross-slot isolation, sentinel preservation,
   and `readPairGenProg_framedTriple`.
3. Stub-rejecting native compiled Word-RAM `ExecBounded 8` + `¬Code.ReadsWidth` + `y ≠ x` witnesses
   linking initial memory, encoded inputs, `clientState`, and `clientResult` directly in the
   exported theorem statements for both `RealizesBounded .exact` certificates at both the
   full-width `(8, 8)` layout and the word-carry `(6, 5)` slot-`2` layout (zeroed output registers
   for `readPairGenProg`, and zeroed-slot initial memory `pairM0` for `writePairGenProg`, whose
   `Unit` return has width `0`).
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPairStream

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport

private theorem runNativeReadPair {cfg : PairStreamCfg} {d q v frVal : ℕ} {xMem : ℕ → ℕ}
    (hwEq : cfg.w = 8) (hwf : Memory.WellFormed 8 ⟨xMem, frVal⟩)
    (hd : ∀ i, Fits 8 (WordEncoding.encode (cfg, d) i))
    (hpre : ReadPairPre 8 (cfg, d) ⟨xMem, frVal⟩)
    (hfr : cfg.itemBase + wOffV cfg.qBits cfg.vBits cfg.w d + 1 < frVal)
    (hq : pairQuotAt cfg.itemBase cfg.qBits cfg.vBits cfg.w xMem d = q)
    (hv : pairValAt cfg.itemBase cfg.qBits cfg.vBits cfg.w xMem d = v)
    (hq_ne : q ≠ 0) :
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 5 → Fin r) (out : Fin 2 → Fin r)
      (x y : Data r),
      ¬c.ReadsWidth ∧
      x.mem = xMem ∧ x.regs fr = frVal ∧ x.regs ∘ src = WordEncoding.encode (cfg, d) ∧
      (∀ j, x.regs (out j) = 0) ∧
      ExecBounded 8 (y.regs fr) c x y
        (C * (memoryCost (readPairGenProg (cfg, d)) (memoryState fr x) + 1)) ∧
      memoryState fr y =
        (Memory.spec 8).clientState (memoryState fr x) (readPairGenProg (cfg, d)) ∧
      (∀ i, y.regs (out i) = WordEncoding.encode
        ((Memory.spec 8).clientResult (memoryState fr x) (readPairGenProg (cfg, d))) i) ∧
      y.regs (out 0) = q ∧ y.regs (out 1) = v ∧ y ≠ x := by
  have hft := readPairGenProg_framedTriple (cfg := cfg) (d := d) (s := ⟨xMem, frVal⟩) hfr
  have hvh : (Memory.spec 8).ValidHistory ⟨xMem, frVal⟩
      ((Memory.spec 8).clientHistory ⟨xMem, frVal⟩ (readPairGenProg (cfg, d))) :=
    hwEq ▸ (framedTriple_iff_realization.mp hft).1
  obtain ⟨r, C, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hxin, hxout, hy, hm, hout⟩ :=
    runNativeBounded realizesBounded_readPairGen (w := 8) (fr := frVal) (d := (cfg, d))
      (xMem := xMem) hwf.frontier_fits hwf.mem_fits hd hpre hvh
  have hms : memoryState fr x = ⟨xMem, frVal⟩ := Memory.State.ext hxmem hxfr
  have ho0 : y.regs (out 0) = q := by
    have h := hout 0
    rw [clientResult_width 8, hms] at h
    change y.regs (out 0) =
      ((Memory.spec 0).clientResult ⟨xMem, frVal⟩ (readPairGenProg (cfg, d))).1 at h
    rw [clientResult_readPairGenProg] at h
    exact h.trans hq
  have ho1 : y.regs (out 1) = v := by
    have h := hout 1
    rw [clientResult_width 8, hms] at h
    change y.regs (out 1) =
      ((Memory.spec 0).clientResult ⟨xMem, frVal⟩ (readPairGenProg (cfg, d))).2 at h
    rw [clientResult_readPairGenProg] at h
    exact h.trans hv
  exact ⟨r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hxin, hxout, hy, hm, hout, ho0, ho1,
    fun heq => by
      have h := congrArg (fun st : Data r => st.regs (out 0)) heq
      rw [ho0, hxout 0] at h
      exact hq_ne h⟩

private theorem runNativeWritePair {cfg : PairStreamCfg} {n d q v frVal : ℕ} {xMem : ℕ → ℕ}
    (hwEq : cfg.w = 8) (hwf : Memory.WellFormed 8 ⟨xMem, frVal⟩)
    (hqw : cfg.qBits ≤ cfg.w) (hvw : cfg.vBits ≤ cfg.w) (hdn : d < n)
    (hd : ∀ i, Fits 8 (WordEncoding.encode ((cfg, d), (q, v)) i))
    (hpre : ReadPairPre 8 (cfg, d) ⟨xMem, frVal⟩)
    (hqLt : q < 2 ^ cfg.qBits) (hvLt : v < 2 ^ cfg.vBits)
    (hbase : 0 < cfg.itemBase) (hsent0 : xMem 0 = 99)
    (hinit : pairQuotAt cfg.itemBase cfg.qBits cfg.vBits cfg.w xMem d ≠ q) :
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 7 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧
      x.mem = xMem ∧ x.regs fr = frVal ∧
      x.regs ∘ src = WordEncoding.encode ((cfg, d), (q, v)) ∧
      ExecBounded 8 (y.regs fr) c x y
        (C * (memoryCost (writePairGenProg ((cfg, d), (q, v))) (memoryState fr x) + 1)) ∧
      memoryState fr y =
        (Memory.spec 8).clientState (memoryState fr x) (writePairGenProg ((cfg, d), (q, v))) ∧
      pairQuotAt cfg.itemBase cfg.qBits cfg.vBits cfg.w y.mem d = q ∧
      pairValAt cfg.itemBase cfg.qBits cfg.vBits cfg.w y.mem d = v ∧
      y.mem 0 = 99 ∧ y ≠ x := by
  have hwPos : 0 < cfg.w := by omega
  have hwfCfg : Memory.WellFormed cfg.w ⟨xMem, frVal⟩ := hwEq.symm ▸ hwf
  have hfrSlot : cfg.itemBase + wOffV cfg.qBits cfg.vBits cfg.w d + 1 < frVal := by
    have h := hpre.2.2.2.2
    rwa [hwEq]
  have hft := writePairGenProg_framedTriple (cfg := cfg) (n := n) (d := d) (q := q) (v := v)
    hwfCfg hqw hvw hdn hfrSlot
  have hvh : (Memory.spec 8).ValidHistory ⟨xMem, frVal⟩
      ((Memory.spec 8).clientHistory ⟨xMem, frVal⟩ (writePairGenProg ((cfg, d), (q, v)))) :=
    hwEq ▸ (framedTriple_iff_realization.mp hft).1
  obtain ⟨r, C, c, fr, src, _, x, y, hnw, _, hxmem, hxfr, hxin, _, hy, hm, _⟩ :=
    runNativeBounded realizesBounded_writePairGen (w := 8) (fr := frVal)
      (d := ((cfg, d), (q, v))) (xMem := xMem) hwf.frontier_fits hwf.mem_fits hd hpre hvh
  have hms : memoryState fr x = ⟨xMem, frVal⟩ := Memory.State.ext hxmem hxfr
  have hymem : y.mem = writePair cfg.itemBase cfg.qBits cfg.vBits cfg.w xMem d q v := by
    have hm0 := hm
    rw [clientState_width 8, hms, clientState_writePairGenProg] at hm0
    exact congrArg Memory.State.mem hm0
  have hq : pairQuotAt cfg.itemBase cfg.qBits cfg.vBits cfg.w y.mem d = q :=
    hymem ▸ pairQuotAt_writePair_self hwPos xMem hqLt
  have hv : pairValAt cfg.itemBase cfg.qBits cfg.vBits cfg.w y.mem d = v :=
    hymem ▸ pairValAt_writePair_self xMem hvLt
  have hs : y.mem 0 = 99 := by
    rw [hymem, writePair_outside (n := n) hwPos hdn xMem (by omega), hsent0]
  exact ⟨r, C, c, fr, src, x, y, hnw, hxmem, hxfr, hxin, hy, hm, hq, hv, hs, fun heq => by
    have h := congrArg (fun st : Data r =>
      pairQuotAt cfg.itemBase cfg.qBits cfg.vBits cfg.w st.mem d) heq
    rw [hq, hxmem] at h
    exact hinit h.symm⟩

/-- Concrete full-width 8-bit `PairStreamCfg` (`itemBase = 1`, `qBits = 8`, `vBits = 8`,
`w = 8`). -/
abbrev pairCfg : PairStreamCfg := ⟨1, 8, 8, 8⟩
/-- Base memory for 8-bit 2-slice pair tests with sentinel `mem 0 = 99`. -/
abbrev pairM0 : ℕ → ℕ := fun a => if a = 0 then 99 else 0
/-- Memory after writing pairs `(255, 255)` at slot `0` and `(170, 85)` at slot `1` into
`pairM0`. -/
abbrev pairM2 : ℕ → ℕ :=
  writePair 1 8 8 8 (writePair 1 8 8 8 pairM0 0 255 255) 1 170 85
/-- Minimal frontier containing `2` full-width `(8, 8)` pairs starting at base `1`. -/
abbrev pairFr : ℕ := 1 + packedWords 2 (8 + 8) 8

/-- Concrete word-carry 8-bit `PairStreamCfg` (`itemBase = 1`, `qBits = 6`, `vBits = 5`, `w = 8`):
at slot `2` (bit `22`), `wOffQ = 2`, `bOffQ = 6`, and `bOffQ + qBits = 12 ≥ 8` carries `+1` word to
`wOffV = 3`, `bOffV = 4` (bit `28`). -/
abbrev carryCfg : PairStreamCfg := ⟨1, 6, 5, 8⟩
/-- Memory after writing `(45, 23)` at slot `1` and `(53, 29)` at slot `2` under `carryCfg` into
`pairM0`. -/
abbrev carryM : ℕ → ℕ :=
  writePair 1 6 5 8 (writePair 1 6 5 8 pairM0 1 45 23) 2 53 29
/-- Minimal frontier containing `3` `(6, 5)` pairs starting at base `1`. -/
abbrev carryFr : ℕ := 1 + packedWords 3 (6 + 5) 8

private theorem pair_hwf0_any (fr : ℕ) (hfr : Fits 8 fr) : Memory.WellFormed 8 ⟨pairM0, fr⟩ :=
  ⟨hfr, fun a => by
    dsimp only [pairM0]
    split_ifs <;> decide⟩

private theorem pair_hwf2_any (fr : ℕ) (hfr : Fits 8 fr) : Memory.WellFormed 8 ⟨pairM2, fr⟩ :=
  wellFormed_writePair (cfg := pairCfg)
    (wellFormed_writePair (cfg := pairCfg) (pair_hwf0_any fr hfr) (by decide) (by decide))
    (by decide) (by decide)

private theorem carry_hwf_any (fr : ℕ) (hfr : Fits 8 fr) : Memory.WellFormed 8 ⟨carryM, fr⟩ :=
  wellFormed_writePair (cfg := carryCfg)
    (wellFormed_writePair (cfg := carryCfg) (pair_hwf0_any fr hfr) (by decide) (by decide))
    (by decide) (by decide)

/-- Full-width `V = 2 ^ w` (`w = 8`, `qBits = 8`, `vBits = 8`) 2-slice `writePair` /
`readPairGenProg` readback (`pairQuotAt`, `pairValAt`), sentinel preservation, unconditional
`wellFormed_writePair` at `frontier = 2` and `w = 0`, `readPairGenProg_framedTriple` without
width premises, and `writePairGenProg_framedTriple` at the slot-local sub-buffer frontier
`frontier = 4 < pairFr = 7` (frame `[1, 7)`). -/
theorem test_pairStream_accessors :
    pairQuotAt 1 8 8 8 pairM2 0 = 255 ∧ pairValAt 1 8 8 8 pairM2 0 = 255 ∧
    pairQuotAt 1 8 8 8 pairM2 1 = 170 ∧ pairValAt 1 8 8 8 pairM2 1 = 85 ∧
    pairM2 0 = 99 ∧ Memory.WellFormed 8 ⟨pairM2, 2⟩ ∧
    Memory.WellFormed 0 ⟨writePair 0 0 0 0 (fun _ => 0) 0 0 0, 0⟩ ∧
    (Memory.spec 0).clientResult ⟨pairM2, pairFr⟩ (readPairGenProg (pairCfg, 1)) = (170, 85) ∧
    4 < pairFr ∧
    Memory.FramedTriple 8 ⟨pairM0, 4⟩ (writePairGenProg ((pairCfg, 0), (255, 255))) 8
      (Set.Ico 1 pairFr) (fun r t => r = () ∧ t = ⟨writePair 1 8 8 8 pairM0 0 255 255, 4⟩) := by
  have hq0 : pairQuotAt 1 8 8 8 pairM2 0 = 255 := by
    dsimp only [pairM2]
    rw [pairQuotAt_writePair_of_ne (by decide) _ (by decide),
      pairQuotAt_writePair_self (by decide) _ (by decide)]
  have hv0 : pairValAt 1 8 8 8 pairM2 0 = 255 := by
    dsimp only [pairM2]
    rw [pairValAt_writePair_of_ne (by decide) _ (by decide),
      pairValAt_writePair_self _ (by decide)]
  have hq1 : pairQuotAt 1 8 8 8 pairM2 1 = 170 :=
    pairQuotAt_writePair_self (by decide) _ (by decide)
  have hv1 : pairValAt 1 8 8 8 pairM2 1 = 85 := pairValAt_writePair_self _ (by decide)
  have hsent : pairM2 0 = 99 := by
    dsimp only [pairM2, pairM0]
    rw [writePair_outside (n := 2) (by decide) (by decide) _ (by omega),
      writePair_outside (n := 2) (by decide) (by decide) _ (by omega)]
    rfl
  have hwfZero : Memory.WellFormed 0 ⟨writePair 0 0 0 0 (fun _ => 0) 0 0 0, 0⟩ :=
    wellFormed_writePair (cfg := ⟨0, 0, 0, 0⟩) (s := ⟨fun _ => 0, 0⟩)
      ⟨Nat.zero_lt_one, fun _ => Nat.zero_lt_one⟩ le_rfl le_rfl
  have hft := readPairGenProg_framedTriple (cfg := pairCfg) (d := 1) (s := ⟨pairM2, pairFr⟩)
    (by decide)
  have hres := (framedTriple_iff_realization.mp hft).2.2.2.1
  rw [hq1, hv1] at hres
  have hftSub := writePairGenProg_framedTriple (cfg := pairCfg) (n := 2) (d := 0) (q := 255)
    (v := 255) (s := ⟨pairM0, 4⟩) (pair_hwf0_any 4 (by decide)) (by decide) (by decide) (by decide)
    (by decide)
  exact ⟨hq0, hv0, hq1, hv1, hsent, pair_hwf2_any 2 (by decide), hwfZero, hres, by decide, hftSub⟩

/-- Word-carry bit-offset advance (`w = 8`, `qBits = 6`, `vBits = 5`, slot `2`): confirms
`wOffQ = 2`, `bOffQ = 6`, carry into `wOffV = 3`, `bOffV = 4`, cross-slot isolation at slot `1`
`(45, 23)`, readback at slot `2` `(53, 29)`, sentinel preservation, and
`readPairGenProg_framedTriple`. -/
theorem test_pairStream_carry :
    wOffQ 6 5 8 2 = 2 ∧ bOffQ 6 5 8 2 = 6 ∧ wOffV 6 5 8 2 = 3 ∧ bOffV 6 5 8 2 = 4 ∧
    pairQuotAt 1 6 5 8 carryM 1 = 45 ∧ pairValAt 1 6 5 8 carryM 1 = 23 ∧
    pairQuotAt 1 6 5 8 carryM 2 = 53 ∧ pairValAt 1 6 5 8 carryM 2 = 29 ∧
    carryM 0 = 99 ∧
    (Memory.spec 0).clientResult ⟨carryM, carryFr⟩ (readPairGenProg (carryCfg, 2)) = (53, 29) := by
  have hq1 : pairQuotAt 1 6 5 8 carryM 1 = 45 := by
    dsimp only [carryM]
    rw [pairQuotAt_writePair_of_ne (by decide) _ (by decide),
      pairQuotAt_writePair_self (by decide) _ (by decide)]
  have hv1 : pairValAt 1 6 5 8 carryM 1 = 23 := by
    dsimp only [carryM]
    rw [pairValAt_writePair_of_ne (by decide) _ (by decide),
      pairValAt_writePair_self _ (by decide)]
  have hq2 : pairQuotAt 1 6 5 8 carryM 2 = 53 :=
    pairQuotAt_writePair_self (by decide) _ (by decide)
  have hv2 : pairValAt 1 6 5 8 carryM 2 = 29 := pairValAt_writePair_self _ (by decide)
  have hsent : carryM 0 = 99 := by
    dsimp only [carryM, pairM0]
    rw [writePair_outside (n := 3) (by decide) (by decide) _ (by omega),
      writePair_outside (n := 3) (by decide) (by decide) _ (by omega)]
    rfl
  have hft := readPairGenProg_framedTriple (cfg := carryCfg) (d := 2) (s := ⟨carryM, carryFr⟩)
    (by decide)
  have hres := (framedTriple_iff_realization.mp hft).2.2.2.1
  rw [hq2, hv2] at hres
  exact ⟨by decide, by decide, by decide, by decide, hq1, hv1, hq2, hv2, hsent, hres⟩

/-- Native compiled Word-RAM `ExecBounded 8` witnesses for `realizesBounded_readPairGen` and
`realizesBounded_writePairGen` at full-width `(8, 8)`:
* `readPairGenProg (pairCfg, 1)`: binds initial memory `x.mem = pairM2`, frontier `pairFr`, encoded
  inputs (`x.regs ∘ src`), and zeroed output registers (`x.regs (out j) = 0`), executing width-free
  `c` within `C * (memoryCost ... + 1)` steps to match `clientState` and `clientResult` with
  concrete outputs `(170, 85)` (`y ≠ x`).
* `writePairGenProg ((pairCfg, 0), (255, 255))`: binds zeroed-slot initial memory `x.mem = pairM0`
  (sentinel `99`), frontier `pairFr`, and encoded inputs (`Unit` return has `WordEncoding` width
  `0`, hence no output registers), executing width-free `c` to match `clientState` with written
  slot `(255, 255)` and preserved sentinel `y.mem 0 = 99` (`y ≠ x`). -/
theorem test_native_execBounded_pairAccessors :
    (∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 5 → Fin r) (out : Fin 2 → Fin r)
      (x y : Data r),
      let d : PairStreamCfg × ℕ := (pairCfg, 1)
      ¬c.ReadsWidth ∧
      x.mem = pairM2 ∧ x.regs fr = pairFr ∧ x.regs ∘ src = WordEncoding.encode d ∧
      (∀ j, x.regs (out j) = 0) ∧
      ExecBounded 8 (y.regs fr) c x y
        (C * (memoryCost (readPairGenProg d) (memoryState fr x) + 1)) ∧
      memoryState fr y = (Memory.spec 8).clientState (memoryState fr x) (readPairGenProg d) ∧
      (∀ i, y.regs (out i) = WordEncoding.encode
        ((Memory.spec 8).clientResult (memoryState fr x) (readPairGenProg d)) i) ∧
      y.regs (out 0) = 170 ∧ y.regs (out 1) = 85 ∧ y ≠ x) ∧
    (∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 7 → Fin r) (x y : Data r),
      let d : (PairStreamCfg × ℕ) × (ℕ × ℕ) := ((pairCfg, 0), (255, 255))
      ¬c.ReadsWidth ∧
      x.mem = pairM0 ∧ x.regs fr = pairFr ∧ x.regs ∘ src = WordEncoding.encode d ∧
      ExecBounded 8 (y.regs fr) c x y
        (C * (memoryCost (writePairGenProg d) (memoryState fr x) + 1)) ∧
      memoryState fr y = (Memory.spec 8).clientState (memoryState fr x) (writePairGenProg d) ∧
      pairQuotAt 1 8 8 8 y.mem 0 = 255 ∧ pairValAt 1 8 8 8 y.mem 0 = 255 ∧
      y.mem 0 = 99 ∧ y ≠ x) := by
  obtain ⟨_, _, hq1, hv1, _, _, _, _, _, _⟩ := test_pairStream_accessors
  exact ⟨runNativeReadPair rfl (pair_hwf2_any pairFr (by decide))
      (fun i => by fin_cases i <;> decide) ⟨by decide, rfl, by decide, by decide, by decide⟩
      (by decide) hq1 hv1 (by decide),
    runNativeWritePair (n := 2) rfl (pair_hwf0_any pairFr (by decide)) (by decide) (by decide)
      (by decide) (fun i => by fin_cases i <;> decide)
      ⟨by decide, rfl, by decide, by decide, by decide⟩ (by decide) (by decide) (by decide) rfl
      (by decide)⟩

/-- Native compiled Word-RAM `ExecBounded 8` witnesses for `realizesBounded_readPairGen` and
`realizesBounded_writePairGen` at the non-zero word-carry layout (`carryCfg`, slot `2`: `bOffQ = 6`,
`qBits = 6`, carrying `+1` word from `wOffQ = 2` to `wOffV = 3`, `bOffV = 4`):
* `readPairGenProg (carryCfg, 2)`: binds `x.mem = carryM`, frontier `carryFr`, encoded inputs, and
  zeroed output registers, returning `(53, 29)` (`y ≠ x`).
* `writePairGenProg ((carryCfg, 2), (53, 29))`: binds zeroed-slot `x.mem = pairM0` (sentinel `99`),
  frontier `carryFr`, and encoded inputs, writing `(53, 29)` across the carry boundary while
  preserving `y.mem 0 = 99` (`y ≠ x`). -/
theorem test_native_execBounded_pairCarry :
    (∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 5 → Fin r) (out : Fin 2 → Fin r)
      (x y : Data r),
      let d : PairStreamCfg × ℕ := (carryCfg, 2)
      ¬c.ReadsWidth ∧
      x.mem = carryM ∧ x.regs fr = carryFr ∧ x.regs ∘ src = WordEncoding.encode d ∧
      (∀ j, x.regs (out j) = 0) ∧
      ExecBounded 8 (y.regs fr) c x y
        (C * (memoryCost (readPairGenProg d) (memoryState fr x) + 1)) ∧
      memoryState fr y = (Memory.spec 8).clientState (memoryState fr x) (readPairGenProg d) ∧
      (∀ i, y.regs (out i) = WordEncoding.encode
        ((Memory.spec 8).clientResult (memoryState fr x) (readPairGenProg d)) i) ∧
      y.regs (out 0) = 53 ∧ y.regs (out 1) = 29 ∧ y ≠ x) ∧
    (∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 7 → Fin r) (x y : Data r),
      let d : (PairStreamCfg × ℕ) × (ℕ × ℕ) := ((carryCfg, 2), (53, 29))
      ¬c.ReadsWidth ∧
      x.mem = pairM0 ∧ x.regs fr = carryFr ∧ x.regs ∘ src = WordEncoding.encode d ∧
      ExecBounded 8 (y.regs fr) c x y
        (C * (memoryCost (writePairGenProg d) (memoryState fr x) + 1)) ∧
      memoryState fr y = (Memory.spec 8).clientState (memoryState fr x) (writePairGenProg d) ∧
      pairQuotAt 1 6 5 8 y.mem 2 = 53 ∧ pairValAt 1 6 5 8 y.mem 2 = 29 ∧
      y.mem 0 = 99 ∧ y ≠ x) := by
  obtain ⟨_, _, _, _, _, _, hq2, hv2, _, _⟩ := test_pairStream_carry
  exact ⟨runNativeReadPair rfl (carry_hwf_any carryFr (by decide))
      (fun i => by fin_cases i <;> decide) ⟨by decide, rfl, by decide, by decide, by decide⟩
      (by decide) hq2 hv2 (by decide),
    runNativeWritePair (n := 3) rfl (pair_hwf0_any carryFr (by decide)) (by decide) (by decide)
      (by decide) (fun i => by fin_cases i <;> decide)
      ⟨by decide, rfl, by decide, by decide, by decide⟩ (by decide) (by decide) (by decide) rfl
      (by decide)⟩

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPairStream
