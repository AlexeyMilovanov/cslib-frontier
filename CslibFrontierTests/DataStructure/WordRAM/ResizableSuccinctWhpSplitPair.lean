/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.SplitPairProg
public import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
public import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame

/-!
# Concrete Behavioral and Native Word-RAM Tests for `SplitPairProg`

Exercises `SplitPairProg` via plain imports:
1. Tight split-pair word disjointness (`splitPair_word_lt` at `baseLo + 2 = baseHi`), width
   boundary (`¬SplitPairCfg.Valid` at `w = 0`), active batched upward and downward sliding
   (`slideUpBatchProg_spec`, `slideDownBatchProg_spec`) including overshoot into clamped no-ops,
   and dedicated no-op boundary runs (`s_split = 0`, `s_split = n_tot`, and `s_split = 3 > n_tot`
   via `slideDownBatchProg`, confirming return value `3` and exact state invariance) with sentinel
   preservation (`mem 0 = 77`).
2. Stub-rejecting native compiled Word-RAM `ExecBounded 8` + `¬Code.ReadsWidth` + `y ≠ x` witnesses
   linking `KickTreeTestSupport.mkTestData` initial memory/registers, encoded inputs, `clientState`,
   and `clientResult` directly in the exported theorem statements for both
   `realizesBounded_slideUpBatch` and `realizesBounded_slideDownBatch`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpSplitPair

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport

/-- Concrete 8-bit `SplitPairCfg` with low base `1`, high base `3`, and `(5, 8) → (8, 8)`
bit-widths. -/
abbrev splitCfg : SplitPairCfg := ⟨1, 5, 8, 3, 8, 8, 8⟩

/-- Base memory for split-pair sliding tests with external sentinel `mem 0 = 77`. -/
abbrev splitM0 : ℕ → ℕ := fun a => if a = 0 then 77 else 0

/-- Memory holding `(19, 200)` at slot `0` and `(27, 145)` at slot `1` in the low slice of
`splitCfg`. -/
abbrev splitM2 : ℕ → ℕ :=
  writePair 1 5 8 8 (writePair 1 5 8 8 splitM0 0 19 200) 1 27 145

/-- Minimal frontier containing both slices of `splitCfg` over `2` slots. -/
abbrev splitFr : ℕ := 3 + packedWords 2 (8 + 8) 8

/-- Initial memory state for split-pair sliding tests. -/
abbrev splitS0 : Memory.State := ⟨splitM2, splitFr⟩

private theorem split_hwf2 : Memory.WellFormed 8 splitS0 := by
  have hwf0 : Memory.WellFormed 8 ⟨splitM0, splitFr⟩ :=
    ⟨by decide, fun a => by
      dsimp only [splitM0]
      split_ifs <;> decide⟩
  exact wellFormed_writePair (cfg := ⟨1, 5, 8, 8⟩)
    (wellFormed_writePair (cfg := ⟨1, 5, 8, 8⟩) hwf0 (by decide) (by decide))
    (by decide) (by decide)

private theorem split_hv0 : splitCfg.Valid 8 2 splitS0.frontier :=
  ⟨by decide, rfl, by decide, by decide, by decide, by decide, by decide, by decide, le_rfl⟩

private theorem split_hsent0 : splitS0.mem 0 = 77 := by
  dsimp only [splitS0, splitM2, splitM0]
  rw [writePair_outside (n := 2) (by decide) (by decide) _ (by omega),
    writePair_outside (n := 2) (by decide) (by decide) _ (by omega)]
  rfl

private theorem split_hr0 :
    splitPairRead splitCfg 2 splitS0.mem 0 = (19, 200) ∧
    splitPairRead splitCfg 2 splitS0.mem 1 = (27, 145) := by
  refine ⟨?_, ?_⟩
  · dsimp only [splitPairRead, splitCfg, splitS0, splitM2]
    rw [ite_eq_left (by decide), pairQuotAt_writePair_of_ne (by decide) _ (by decide),
      pairValAt_writePair_of_ne (by decide) _ (by decide),
      pairQuotAt_writePair_self (by decide) _ (by decide), pairValAt_writePair_self _ (by decide)]
  · dsimp only [splitPairRead, splitCfg, splitS0, splitM2]
    rw [ite_eq_left (by decide), pairQuotAt_writePair_self (by decide) _ (by decide),
      pairValAt_writePair_self _ (by decide)]

private theorem split_up_down_bundle :
    let sUp := (Memory.spec 0).clientState splitS0 (slideUpBatchProg ((splitCfg, 2), 3))
    let sDn := (Memory.spec 0).clientState sUp (slideDownBatchProg (((splitCfg, 2), 0), 3))
    (Memory.spec 0).clientResult splitS0 (slideUpBatchProg ((splitCfg, 2), 3)) = 0 ∧
    sUp.frontier = splitFr ∧ Memory.WellFormed 8 sUp ∧
    splitPairRead splitCfg 0 sUp.mem 0 = (19, 200) ∧
    splitPairRead splitCfg 0 sUp.mem 1 = (27, 145) ∧ sUp.mem 0 = 77 ∧
    (Memory.spec 8).ValidHistory sUp
      ((Memory.spec 8).clientHistory sUp (slideDownBatchProg (((splitCfg, 2), 0), 3))) ∧
    (Memory.spec 0).clientResult sUp (slideDownBatchProg (((splitCfg, 2), 0), 3)) = 2 ∧
    splitPairRead splitCfg 2 sDn.mem 0 = (19, 200) ∧
    splitPairRead splitCfg 2 sDn.mem 1 = (27, 145) ∧ sDn.mem 0 = 77 := by
  have hftUp := slideUpBatchProg_spec split_hwf2 split_hv0 (by decide) (by decide) le_rfl 3
  obtain ⟨_, _, hmodUp, hresUp, hfrUp, hwfUp, hreadUp⟩ := framedTriple_iff_realization.mp hftUp
  set sUp := (Memory.spec 0).clientState splitS0 (slideUpBatchProg ((splitCfg, 2), 3))
  have hup0 : splitPairRead splitCfg 0 sUp.mem 0 = (19, 200) := (hreadUp 0).trans split_hr0.1
  have hup1 : splitPairRead splitCfg 0 sUp.mem 1 = (27, 145) := (hreadUp 1).trans split_hr0.2
  have hsent1 : sUp.mem 0 = 77 :=
    (hmodUp.mem_eq_of_not_mem (by decide) (by
      simp only [Set.mem_Ico]
      omega)).trans split_hsent0
  have hfitDn : ∀ d, 0 ≤ d → d < min 2 (0 + 3) →
      (splitPairRead splitCfg 0 sUp.mem d).1 < 2 ^ 5 ∧
      (splitPairRead splitCfg 0 sUp.mem d).2 < 2 ^ 8 := fun d _ hd => by
    have : d < 2 := by omega
    interval_cases d
    · rw [hup0]
      decide
    · rw [hup1]
      decide
  have hftDn :=
    slideDownBatchProg_spec (s_split := 0) hwfUp (hfrUp.symm ▸ split_hv0) 3 hfitDn
  obtain ⟨hvhDn, _, hmodDn, hresDn, _, _, _, hreadDn⟩ := framedTriple_iff_realization.mp hftDn
  have hsent2 := (hmodDn.mem_eq_of_not_mem (by
    rw [hfrUp]
    decide)
    (by
      simp only [Set.mem_Ico]
      omega)).trans hsent1
  exact ⟨hresUp, hfrUp, hwfUp, hup0, hup1, hsent1, hvhDn, hresDn,
    (hreadDn 0).trans hup0, (hreadDn 1).trans hup1, hsent2⟩

/-- Tight `splitPair_word_lt` separation, `w = 0` validity guard (`¬cfg.Valid 0`), active
`slideUpBatchProg` and `slideDownBatchProg` (including overshoot into clamped no-ops), and dedicated
no-op boundary runs (`s_split = 0`, `s_split = n_tot`, and `s_split = 3 > n_tot` via
`slideDownBatchProg`, confirming return value `3` and unchanged state `splitS0`) with external
sentinel preservation (`mem 0 = 77`). -/
theorem test_splitPair_batch_and_boundaries :
    let sUp := (Memory.spec 0).clientState splitS0 (slideUpBatchProg ((splitCfg, 2), 3))
    let sDn := (Memory.spec 0).clientState sUp (slideDownBatchProg (((splitCfg, 2), 0), 3))
    let sUp0 := (Memory.spec 0).clientState splitS0 (slideUpBatchProg ((splitCfg, 0), 2))
    let sDn2 := (Memory.spec 0).clientState splitS0 (slideDownBatchProg (((splitCfg, 2), 2), 2))
    let sDn3 := (Memory.spec 0).clientState splitS0 (slideDownBatchProg (((splitCfg, 2), 3), 1))
    1 + wOffV 8 8 8 0 + 1 < 3 + wOffQ 8 8 8 1 ∧
    ¬({ splitCfg with w := 0 } : SplitPairCfg).Valid 0 2 8 ∧
    (Memory.spec 0).clientResult splitS0 (slideUpBatchProg ((splitCfg, 2), 3)) = 0 ∧
    splitPairRead splitCfg 0 sUp.mem 0 = (19, 200) ∧
    splitPairRead splitCfg 0 sUp.mem 1 = (27, 145) ∧ sUp.mem 0 = 77 ∧
    (Memory.spec 0).clientResult sUp (slideDownBatchProg (((splitCfg, 2), 0), 3)) = 2 ∧
    splitPairRead splitCfg 2 sDn.mem 0 = (19, 200) ∧
    splitPairRead splitCfg 2 sDn.mem 1 = (27, 145) ∧ sDn.mem 0 = 77 ∧
    (Memory.spec 0).clientResult splitS0 (slideUpBatchProg ((splitCfg, 0), 2)) = 0 ∧
    sUp0.mem 0 = 77 ∧
    (Memory.spec 0).clientResult splitS0 (slideDownBatchProg (((splitCfg, 2), 2), 2)) = 2 ∧
    sDn2 = splitS0 ∧
    (Memory.spec 0).clientResult splitS0 (slideDownBatchProg (((splitCfg, 2), 3), 1)) = 3 ∧
    sDn3 = splitS0 := by
  obtain ⟨hresUp, _, _, hup0, hup1, hsent1, _, hresDn, hdn0, hdn1, hsent2⟩ :=
    split_up_down_bundle
  have hftUp0 :=
    slideUpBatchProg_spec split_hwf2 split_hv0 (by decide) (by decide) (Nat.zero_le 2) 2
  obtain ⟨_, _, hmodUp0, hresUp0, _, _, _⟩ := framedTriple_iff_realization.mp hftUp0
  have hsentUp0 := (hmodUp0.mem_eq_of_not_mem (by decide)
    (by
      simp only [Set.mem_Ico]
      omega)).trans split_hsent0
  have hftDn2 :=
    slideDownBatchProg_spec (s_split := 2) split_hwf2 split_hv0 2 (fun _ h1 h2 => by omega)
  obtain ⟨_, _, _, hresDn2, _, _, hstDn2, _⟩ := framedTriple_iff_realization.mp hftDn2
  have hftDn3 :=
    slideDownBatchProg_spec (s_split := 3) split_hwf2 split_hv0 1 (fun _ h1 h2 => by omega)
  obtain ⟨_, _, _, hresDn3, _, _, hstDn3, _⟩ := framedTriple_iff_realization.mp hftDn3
  exact ⟨splitPair_word_lt (by decide) le_rfl (by decide) (by decide),
    fun hv => Nat.lt_irrefl 0 hv.hw,
    hresUp, hup0, hup1, hsent1, hresDn, hdn0, hdn1, hsent2, hresUp0, hsentUp0,
    hresDn2, hstDn2 le_rfl, hresDn3, hstDn3 (by decide)⟩

/-- Native compiled Word-RAM `ExecBounded 8` witnesses for `realizesBounded_slideUpBatch` and
`realizesBounded_slideDownBatch` using `KickTreeTestSupport.mkTestData`:
* `slideUpBatchProg ((splitCfg, 2), 1)`: returns split index `1`, preserves slot `1` `(27, 145)`,
  preserves sentinel `77`, and satisfies `¬ReadsWidth` and `y ≠ x`.
* `slideDownBatchProg (((splitCfg, 2), 0), 3)`: returns split index `2`, preserves slot `0`
  `(19, 200)`, preserves sentinel `77`, and satisfies `¬ReadsWidth` and `y ≠ x`. -/
theorem test_native_execBounded_splitSlide :
    (∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 9 → Fin r) (out : Fin 1 → Fin r)
      (x y : Data r),
      let d : (SplitPairCfg × ℕ) × ℕ := ((splitCfg, 2), 1)
      ¬c.ReadsWidth ∧
      x = mkTestData fr splitFr (WordEncoding.encode d) splitM2 ∧
      x.mem = splitM2 ∧ x.regs fr = splitFr ∧ x.regs ∘ src = WordEncoding.encode d ∧
      x.regs (out 0) = 0 ∧
      ExecBounded 8 (y.regs fr) c x y
        (C * (memoryCost (slideUpBatchProg d) (memoryState fr x) + 1)) ∧
      memoryState fr y = (Memory.spec 8).clientState (memoryState fr x) (slideUpBatchProg d) ∧
      (∀ i, y.regs (out i) = WordEncoding.encode
        ((Memory.spec 8).clientResult (memoryState fr x) (slideUpBatchProg d)) i) ∧
      y.regs (out 0) = 1 ∧ splitPairRead splitCfg 1 y.mem 1 = (27, 145) ∧ y.mem 0 = 77 ∧
      y ≠ x) ∧
    (∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 10 → Fin r) (out : Fin 1 → Fin r)
      (x y : Data r),
      let sUp := (Memory.spec 0).clientState splitS0 (slideUpBatchProg ((splitCfg, 2), 3))
      let d : ((SplitPairCfg × ℕ) × ℕ) × ℕ := (((splitCfg, 2), 0), 3)
      ¬c.ReadsWidth ∧
      x = mkTestData fr splitFr (WordEncoding.encode d) sUp.mem ∧
      x.mem = sUp.mem ∧ x.regs fr = splitFr ∧ x.regs ∘ src = WordEncoding.encode d ∧
      x.regs (out 0) = 0 ∧
      ExecBounded 8 (y.regs fr) c x y
        (C * (memoryCost (slideDownBatchProg d) (memoryState fr x) + 1)) ∧
      memoryState fr y = (Memory.spec 8).clientState (memoryState fr x) (slideDownBatchProg d) ∧
      (∀ i, y.regs (out i) = WordEncoding.encode
        ((Memory.spec 8).clientResult (memoryState fr x) (slideDownBatchProg d)) i) ∧
      y.regs (out 0) = 2 ∧ splitPairRead splitCfg 2 y.mem 0 = (19, 200) ∧ y.mem 0 = 77 ∧
      y ≠ x) := by
  refine ⟨?_, ?_⟩
  · have hftUp :=
      slideUpBatchProg_spec split_hwf2 split_hv0 (by decide) (by decide) le_rfl 1
    obtain ⟨hvhUp, _, hmodUp, hresUp, _, _, hreadUp⟩ := framedTriple_iff_realization.mp hftUp
    obtain ⟨r, C, c, fr, src, out, x, y, hnw, hinit, hxmem, hxfr, hxin, hxout, hy, hm, hout⟩ :=
      runNativeBounded realizesBounded_slideUpBatch (w := 8) (fr := splitFr)
        (d := ((splitCfg, 2), 1)) (xMem := splitM2) split_hwf2.frontier_fits split_hwf2.mem_fits
        (fun i => by fin_cases i <;> decide) ⟨2, le_rfl, split_hv0⟩ hvhUp
    have hms : memoryState fr x = splitS0 := Memory.State.ext hxmem hxfr
    have hymem : y.mem = ((Memory.spec 0).clientState splitS0
        (slideUpBatchProg ((splitCfg, 2), 1))).mem := by
      have hm0 := hm
      rw [clientState_width 8, hms] at hm0
      exact congrArg Memory.State.mem hm0
    have ho : y.regs (out 0) = 1 := by
      have h := hout 0
      rw [clientResult_width 8, hms] at h
      exact h.trans hresUp
    have hsent : y.mem 0 = 77 :=
      hymem ▸ (hmodUp.mem_eq_of_not_mem (by decide)
        (by
          simp only [Set.mem_Ico]
          omega)).trans split_hsent0
    exact ⟨r, C, c, fr, src, out, x, y, hnw, hinit, hxmem, hxfr, hxin, hxout 0, hy, hm, hout, ho,
      hymem ▸ (hreadUp 1).trans split_hr0.2, hsent, fun heq => by
        have h := congrArg (fun st : Data r => st.regs (out 0)) heq
        rw [ho, hxout 0] at h
        exact absurd h (by decide)⟩
  · obtain ⟨_, hfrUp, hwfUp, _, _, _, hvhDn, hresDn, hdn0, _, hsent2⟩ :=
      split_up_down_bundle
    set s1 := (Memory.spec 0).clientState splitS0 (slideUpBatchProg ((splitCfg, 2), 3))
    have hs1Eq : (⟨s1.mem, splitFr⟩ : Memory.State) = s1 := Memory.State.ext rfl hfrUp.symm
    obtain ⟨r, C, c, fr, src, out, x, y, hnw, hinit, hxmem, hxfr, hxin, hxout, hy, hm, hout⟩ :=
      runNativeBounded realizesBounded_slideDownBatch (w := 8) (fr := splitFr)
        (d := (((splitCfg, 2), 0), 3)) (xMem := s1.mem)
        (by simpa only [hfrUp] using hwfUp.frontier_fits) hwfUp.mem_fits
        (fun i => by fin_cases i <;> decide) split_hv0 (hs1Eq.symm ▸ hvhDn)
    have hms : memoryState fr x = s1 := (Memory.State.ext hxmem hxfr).trans hs1Eq
    have hymem : y.mem = ((Memory.spec 0).clientState s1
        (slideDownBatchProg (((splitCfg, 2), 0), 3))).mem := by
      have hm0 := hm
      rw [clientState_width 8, hms] at hm0
      exact congrArg Memory.State.mem hm0
    have ho : y.regs (out 0) = 2 := by
      have h := hout 0
      rw [clientResult_width 8, hms] at h
      exact h.trans hresDn
    exact ⟨r, C, c, fr, src, out, x, y, hnw, hinit, hxmem, hxfr, hxin, hxout 0, hy, hm, hout, ho,
      hymem ▸ hdn0, hymem ▸ hsent2, fun heq => by
        have h := congrArg (fun st : Data r => st.regs (out 0)) heq
        rw [ho, hxout 0] at h
        exact absurd h (by decide)⟩

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpSplitPair

end
