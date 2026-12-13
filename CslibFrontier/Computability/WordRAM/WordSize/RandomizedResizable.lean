/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.Randomized -- shake: keep
public import CslibFrontier.Computability.WordRAM.WordSize.RandomizedResizable.FlatLift
public import CslibFrontier.Computability.WordRAM.WordSize.RandomizedResizable.MultiSim
import CslibFrontier.Computability.WordRAM.Resizable.RandomizedRename
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Union

/-!
# Flat-program and resizable randomized word-size lifting

This original module builds on `CslibFrontier.Computability.WordRAM.WordSize.Randomized` to export
flat-program expected-time lifting for fixed-memory `Code` (supporting full `ExecCodeDistBounded`,
including `Code.loopUntil` and unbounded `loop_geometric` retry loops) and the bidirectional
randomized compiler `Cslib.WordRAM.WordSize.compileRCodeRand` for resizable `RCode` programs against
adaptive adversaries.

* **Flat fixed-memory lifting (`compileCodeRand_program`):** re-exported from `FlatLift`.
* **Direct resizable distributional lifting (`compileRCodeRand_execRCodeDist`):** lifts arbitrary
  `ExecRCodeDist` derivations (including `of_demonicExec` with `.grow` and `.shrink`, `.rand`,
  `.loopUntil`, and unbounded `.loop_geometric`) unconditionally into target `ExecRCodeDist` on
  `compileRCodeRand isExact C a c` with exact canonical output distribution
  `μ.map (rBidirEncode r (oversampleCap C a) base w₁ w₂ tgt.mem)` and peak frontier
  `base + packedWords S_peak w₁ w₂`. Every primitive clears temporary scratch registers, eliminating
  adversary-dependent residue from `.grow`.
* **Flat resizable compatibility wrapper (`compileRCodeRand_program`, `rBidirHaltedFiber`):**
  retained temporarily via `ExecRCodeDist.toExecRProgramDist` for
  `CslibFrontier.DataStructure.WordRAM.Resizable.WordSizeRand` until that module migrates to
  direct `compileRCodeRand_execRCodeDist` lifting in the immediate follow-up PR (`#13297`).

## Main definitions

* `Cslib.WordRAM.WordSize.rRandBidirRegs`: physical register count of `compileRCodeRand`.
* `Cslib.WordRAM.WordSize.rBidirHaltedFiber`: disjoint halted resizable target fibers decoding to a
  given logical `RData r` (temporary compatibility definition tracked for removal in `#13297`).
* `Cslib.WordRAM.WordSize.compileRCodeRand`: parameterized bidirectional randomized compiler for
  `RCode`.
* `Cslib.WordRAM.WordSize.compileRCodeRandExpected`: transparent `abbrev` front door fixing `a = 1`
  on opaque `compileRCodeRand`.

## Main results

* `Cslib.WordRAM.WordSize.compileCodeRand_program`: flat-program expected-time, `expectedRandCalls`,
  packed-frontier safety, almost-sure halting, and halting-fiber theorem for full `Code`.
* `Cslib.WordRAM.WordSize.compileRCodeRand_execRCodeDist`: unconditional resizable `ExecRCodeDist`
  lifting to canonical `rBidirEncode` target states.
* `Cslib.WordRAM.WordSize.compileRCodeRand_program`: temporary adaptive-adversary flat-program
  compatibility corollary on `(compileRCodeRand isExact C a c).program out` (tracked for removal in
  `#13297`).

## References

* [KuszmaulLiangZhou2026] William Kuszmaul, Jingxun Liang, and Renfei Zhou, *Succinct Dynamic
  Rank/Select: Bypassing the Tree-Structure Bottleneck*, SODA 2026 (`arXiv:2510.19175v1`,
  Section 5.1, PDF p. 16 / printed p. 15: memory accesses restricted to the active word prefix).
* [M. Mitzenmacher and E. Upfal, *Probability and Computing*][MitzenmacherUpfal2017], Sections 2.1,
  2.3, and 2.4 (discrete expectation and geometric waiting times).
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Resizable
open scoped ENNReal

/-- Physical register count of `compileRCodeRand isExact C a`. -/
abbrev rRandBidirRegs (r C a : ℕ) : ℕ := rBidirRegs r (oversampleCap C a)

/-- Disjoint set of halted resizable target configurations decoding to logical state `y` under
`RMultiRel` (hence with live frontier `base + packedWords y.frontier w₁ w₂`) and preserving
`tgtMem` strictly below `base`. Temporary compatibility predicate retained solely for
`DataStructure.WordRAM.Resizable.WordSizeRand` (tracked for removal in `#13297`). -/
@[expose] def rBidirHaltedFiber (r C a base w₁ w₂ : ℕ) (tgtMem : ℕ → ℕ) (y : RData r) :
    Set (RCfg (rRandBidirRegs r C a)) :=
  {cfg | ∃ v d, cfg = .halted v d ∧
    RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y
      (d.comap (rBidirMultiMap r (oversampleCap C a))) ∧
    ∀ addr < base, d.mem addr = tgtMem addr}

private def rSingleRandCode (r : ℕ) (d s : Fin r) : RCode .exact (rSingleRegs r) :=
  .rand (Fin.castAdd 3 (singleReg r d)) (Fin.castAdd 3 (singleReg r s))

/-- Runtime-dispatched bidirectional randomized compiler for resizable structured programs
`RCode (wordBasis isExact) r` with width ratio bound `C` and oversampling exponent `a`, clearing
all non-persistent scratch registers. -/
def compileRCodeRand (isExact : Bool) (C a : ℕ) {r : ℕ} (c : RCode (wordBasis isExact) r) :
    RCode .exact (rRandBidirRegs r C a) :=
  compileRCodeWithRand isExact (oversampleCap C a) (rSingleRandCode r) (rMultiRand C a) c

/-- Zero-extra-argument expected-time bidirectional randomized compiler for `RCode` (`a = 1`). -/
abbrev compileRCodeRandExpected (isExact : Bool) (C : ℕ) {r : ℕ} (c : RCode (wordBasis isExact) r) :
    RCode .exact (rRandBidirRegs r C 1) :=
  compileRCodeRand isExact C 1 c

private def rSingleEncode (r base w₁ w₂ : ℕ) (bgMem : ℕ → ℕ) (src : RData r) :
    RData (rSingleRegs r) where
  regs j :=
    if h : j.val < r then src.regs ⟨j.val, h⟩
    else if j.val = r then base
    else if j.val = r + 1 then w₁
    else if j.val = singleRegs r then src.frontier
    else 0
  mem := packedRMem base w₁ w₂ bgMem src
  frontier := base + packedWords src.frontier w₁ w₂

private theorem rSingleRel_eq_encode {r base w₁ w₂ : ℕ} {bgMem : ℕ → ℕ} {src : RData r}
    {y : RData (rSingleRegs r)} (hw₂ : 0 < w₂) (hrel : RSingleRel r base w₁ w₂ src y)
    (hscr : RSingleScratchZero r y) (hpre : ∀ a < base, y.mem a = bgMem a) :
    y = rSingleEncode r base w₁ w₂ bgMem src := by
  refine RData.ext (funext fun j => ?_)
    (packedRMem_eq hw₂
      (fun _ => hrel.tgt_bounded.zero_above) hrel.frontier_eq hrel.data_rel.packed hpre)
    hrel.frontier_eq
  dsimp only [rSingleEncode]
  split_ifs with h1 h2 h3 h4
  · exact (congrArg y.regs (Fin.ext rfl)).trans (hrel.data_rel.reg_eq ⟨j.val, h1⟩)
  · exact (congrArg y.regs (Fin.ext (by simpa [singleBaseReg] using h2))).trans
      hrel.data_rel.base_eq
  · exact (congrArg y.regs (Fin.ext (by simpa [singleWidthReg] using h3))).trans
      hrel.data_rel.width_eq
  · exact (congrArg y.regs (Fin.ext (by simpa [rSingleSizeReg] using h4))).trans hrel.size_eq
  · have hj := j.isLt
    dsimp only [rSingleRegs, singleRegs] at h4 hj
    by_cases hk : j.val < r + 12
    · exact (congrArg y.regs (Fin.ext (by
        simp [rSingleResizeMap, singleScratch, show j.val - (r + 2) < 10 by omega]; omega))).trans
        (hscr ⟨j.val - (r + 2), by omega⟩)
    · by_cases h13 : j.val = r + 13
      · exact (congrArg y.regs (Fin.ext (by
          dsimp [rSingleResizeMap, singleRegs]; omega))).trans (hscr 10)
      · exact (congrArg y.regs (Fin.ext (by
          dsimp [rSingleResizeMap, singleRegs]; omega))).trans (hscr 11)

private theorem rSingleEncode_injOn (r base w₁ w₂ : ℕ) (hw₂ : 0 < w₂) (bgMem : ℕ → ℕ) :
    Set.InjOn (rSingleEncode r base w₁ w₂ bgMem) {s | s.Bounded w₁} := by
  intro s₁ hs₁ s₂ hs₂ heq
  have hfr : s₁.frontier = s₂.frontier := by
    simpa [rSingleEncode, singleRegs] using congrArg (fun d => d.regs (rSingleSizeReg r)) heq
  obtain ⟨hp₁, _, _, _⟩ := packedRMem_spec (bgMem := bgMem) hw₂ fun i _ => hs₁.mem_fits i
  obtain ⟨hp₂, _, _, _⟩ := packedRMem_spec (bgMem := bgMem) hw₂ fun i _ => hs₂.mem_fits i
  have hmem : packedRMem base w₁ w₂ bgMem s₁ = packedRMem base w₁ w₂ bgMem s₂ :=
    congrArg RData.mem heq
  ext i
  · simpa [rSingleEncode, i.isLt] using
      congrArg (fun d => d.regs (Fin.castAdd 3 (singleReg r i))) heq
  · by_cases hi : i < s₁.frontier
    · exact (hp₁.read_eq i hi).symm.trans (by rw [hmem]; exact hp₂.read_eq i (hfr ▸ hi))
    · exact (hs₁.zero_above (Nat.not_lt.mp hi)).trans
        (hs₂.zero_above (hfr ▸ Nat.not_lt.mp hi)).symm
  · exact hfr

private theorem rSingleEncode_set (r base w₁ w₂ : ℕ) (bgMem : ℕ → ℕ) (src : RData r) (d : Fin r)
    (v : ℕ) :
    (rSingleEncode r base w₁ w₂ bgMem src).set (Fin.castAdd 3 (singleReg r d)) v =
      rSingleEncode r base w₁ w₂ bgMem (src.set d v) := by
  refine RData.ext (funext fun j => ?_) rfl rfl
  by_cases hj : j = Fin.castAdd 3 (singleReg r d)
  · subst hj
    simp [rSingleEncode, singleReg, d.isLt]
  · rw [RData.set_regs, Function.update_of_ne hj]
    dsimp only [rSingleEncode]
    split_ifs with h1
    · exact (Function.update_of_ne (fun h => hj (Fin.ext (by simp [singleReg, ← h]))) _ _).symm
    · rfl
    · rfl
    · rfl
    · rfl

private theorem rSingleEncode_rel {r base w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂)
    {bgMem : ℕ → ℕ} (hbg : ∀ a < base, Fits w₂ (bgMem a)) {src : RData r} (hsrc : src.Bounded w₁)
    (hfr : Fits w₂ (base + packedWords src.frontier w₁ w₂)) :
    RSingleRel r base w₁ w₂ src (rSingleEncode r base w₁ w₂ bgMem src) := by
  obtain ⟨hpack, hmf, _, hhi⟩ := packedRMem_spec (bgMem := bgMem) hw₂ fun i _ => hsrc.mem_fits i
  have hbd : (rSingleEncode r base w₁ w₂ bgMem src).Bounded w₂ :=
    ⟨⟨fun j => by
        dsimp [rSingleEncode]
        split_ifs with h1
        · exact (hsrc.regs_fits ⟨j.val, h1⟩).mono hle
        · exact hfr.of_le le_self_add
        · exact lt_of_le_of_lt hle Nat.lt_two_pow_self
        · exact hsrc.frontier_fits.mono hle
        · exact fits_zero w₂,
      hmf hbg⟩, hfr, hhi⟩
  exact ⟨hsrc, hbd, ⟨hbd.1.comap _, hsrc.regs_fits, by simp [rSingleEncode, singleBaseReg],
    by simp [rSingleEncode, singleWidthReg], fun i => by simp [rSingleEncode, singleReg, i.isLt],
    hpack⟩, rfl, by simp [rSingleEncode, rSingleSizeReg, singleRegs]⟩

private theorem rSingleEncode_scratchZero (r base w₁ w₂ : ℕ) (bgMem : ℕ → ℕ) (src : RData r) :
    RSingleScratchZero r (rSingleEncode r base w₁ w₂ bgMem src) := by
  intro k
  by_cases h10 : k.val < 10
  · simp only [rSingleEncode, rSingleResizeMap, h10, ↓reduceDIte, Fin.val_castAdd, singleScratch,
      singleRegs]
    split_ifs <;> first | rfl | omega
  · by_cases h11 : k.val = 10
    · simp only [rSingleEncode, rSingleResizeMap, h11, ↓reduceIte, singleRegs]
      change (if h : r + 12 + 1 < r then _ else if r + 12 + 1 = r then _
        else if r + 12 + 1 = r + 1 then _ else if r + 12 + 1 = r + 12 then _ else 0) = 0
      split_ifs <;> first | rfl | omega
    · simp only [rSingleEncode, rSingleResizeMap, h10, h11, ↓reduceDIte, ↓reduceIte, singleRegs]
      change (if h : r + 12 + 2 < r then _ else if r + 12 + 2 = r then _
        else if r + 12 + 2 = r + 1 then _ else if r + 12 + 2 = r + 12 then _ else 0) = 0
      split_ifs <;> first | rfl | omega

private theorem rSingle_cond_encode (r base w₁ w₂ : ℕ) (bgMem : ℕ → ℕ) (cond : Cond r)
    (src : RData r) :
    (cond.rename (Fin.castAdd 3 ∘ singleReg r)).Holds
        (rSingleEncode r base w₁ w₂ bgMem src).toData ↔ cond.Holds src.toData := by
  cases cond <;> simp [Cond.rename, Cond.Holds, rSingleEncode, singleReg]

private theorem rSingle_loopIter {isExact : Bool} {r base w₁ w₂ L_p : ℕ} (hw₂ : 0 < w₂)
    (bgMem : ℕ → ℕ) (isU : Bool) (cond : Cond r) (body : RCode (wordBasis isExact) r)
    {src : RData r} {μ₁ : PMF (RData r)} {μ₂ : RData r → PMF (RData r)}
    {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞} (hb₁ : ∀ y ∈ μ₁.support, y.Bounded w₁)
    (hc : if isU then ¬cond.Holds src.toData else cond.Holds src.toData)
    (hb' : ExecRCodeDist w₂ (compileRCodeSingleWithRand isExact (rSingleRandCode r) body)
      (rSingleEncode r base w₁ w₂ bgMem src)
      (μ₁.map (rSingleEncode r base w₁ w₂ bgMem)) (rSingleStepFactor * T₁) L_p)
    (hl' : ∀ y ∈ μ₁.support, y.Bounded w₁ → ExecRCodeDist w₂
      (compileRCodeSingleWithRand isExact (rSingleRandCode r)
        (if isU then .loopUntil cond body else .loop cond body))
      (rSingleEncode r base w₁ w₂ bgMem y)
      ((μ₂ y).map (rSingleEncode r base w₁ w₂ bgMem)) (rSingleStepFactor * T₂ y) L_p) :
    let enc := rSingleEncode r base w₁ w₂ bgMem
    ExecRCodeDist w₂ (compileRCodeSingleWithRand isExact (rSingleRandCode r)
      (if isU then .loopUntil cond body else .loop cond body))
      (enc src) ((μ₁.bind μ₂).map enc) (rSingleStepFactor * (T₁ + 2 + ∑' y, μ₁ y * T₂ y)) L_p := by
  let enc := rSingleEncode r base w₁ w₂ bgMem
  obtain ⟨μ₂', T₂', hs, hbd, ht⟩ := ExecRCodeDist.lift_bind
    ((rSingleEncode_injOn r base w₁ w₂ hw₂ bgMem).mono fun y hy => hb₁ y hy) enc
    fun y hy => hl' y hy (hb₁ y hy)
  have hraw : ExecRCodeDist w₂ (compileRCodeSingleWithRand isExact (rSingleRandCode r)
      (if isU then .loopUntil cond body else .loop cond body))
      (enc src) ((μ₁.map enc).bind μ₂')
      (rSingleStepFactor * T₁ + 2 + ∑' z, (μ₁.map enc) z * T₂' z) L_p := by
    cases isU
    · simp only [Bool.false_eq_true, ↓reduceIte, compileRCodeSingleWithRand_loop] at hs ⊢
      exact ExecRCodeDist.loop_iter ((rSingle_cond_encode ..).mpr hc) hb' hs
    · simp only [↓reduceIte, compileRCodeSingleWithRand_loopUntil] at hs ⊢
      exact ExecRCodeDist.loopUntil_iter (mt (rSingle_cond_encode ..).mp hc) hb' hs
  exact hraw.congr_dist hbd (by
    rw [ht, mul_add, mul_add, ← ENNReal.tsum_mul_left]
    exact add_le_add (add_le_add le_rfl (by norm_num [rSingleStepFactor]))
      (tsum_le_tsum fun _ => by rw [mul_left_comm]))

private theorem rSingle_execRCodeDist {isExact : Bool} {r base S_peak w₁ w₂ : ℕ}
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) {bgMem : ℕ → ℕ} (hbg : ∀ a < base, Fits w₂ (bgMem a))
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂)) {c : RCode (wordBasis isExact) r}
    {src : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞} (hsrc : src.Bounded w₁)
    (h : ExecRCodeDist w₁ c src μ T S_peak) :
    let enc := rSingleEncode r base w₁ w₂ bgMem
    ExecRCodeDist w₂ (compileRCodeSingleWithRand isExact (rSingleRandCode r) c) (enc src)
      (μ.map enc) (rSingleStepFactor * T) (base + packedWords S_peak w₁ w₂) := by
  let enc := rSingleEncode r base w₁ w₂ bgMem
  have hinj := rSingleEncode_injOn r base w₁ w₂ hw₂ bgMem
  suffices hgen : ∀ S_out, S_peak ≤ S_out → Fits w₂ (base + packedWords S_out w₁ w₂) →
      ExecRCodeDist w₂ (compileRCodeSingleWithRand isExact (rSingleRandCode r) c) (enc src)
        (μ.map enc) (rSingleStepFactor * T) (base + packedWords S_out w₁ w₂) from
    hgen S_peak le_rfl hfitEnd
  clear hfitEnd
  induction h with
  | @of_demonicExec _ _ _ x _ hd =>
    intro S_out hSo hfitO
    have hfp : base + packedWords x.frontier w₁ w₂ ≤ base + packedWords S_out w₁ w₂ :=
      Nat.add_le_add_left (packedWords_mono (hd.frontier_le.trans hSo) le_rfl) base
    have hr := rSingleEncode_rel hw₂ hle hbg hsrc (hfitO.of_le hfp)
    have hpre := (packedRMem_spec (base := base) (bgMem := bgMem) hw₂
      fun i _ => hsrc.mem_fits i).2.2.1
    simpa only [PMF.map, PMF.pure_bind, Function.comp_apply] using
      (ExecRCodeDist.of_demonicExec ((compileRCodeSingleWithRand_exec (rSingleRandCode r) hw₂ hle
        hfitO hr (hd.mono_peak hSo)).mono le_rfl fun z ⟨_, rfl, hrz, hsz, hzm⟩ =>
          rSingleRel_eq_encode hw₂ hrz (hsz (rSingleEncode_scratchZero r base w₁ w₂ bgMem x))
            fun a ha => (hzm a ha).trans (hpre a ha))).mono (by rw [Nat.cast_mul])
  | @rand _ d s x₀ hL hfit =>
    intro S_out hSo _
    rw [compileRCodeSingleWithRand_rand, rSingleRandCode, mul_one]
    have hreg : (enc x₀).regs (Fin.castAdd 3 (singleReg r s)) = x₀.regs s := by
      simp [enc, rSingleEncode, singleReg, s.isLt]
    refine (ExecRCodeDist.rand (Nat.add_le_add_left (packedWords_mono (hL.trans hSo) le_rfl) base)
      (hreg ▸ hfit.mono hle)).congr_dist ?_ (by norm_num [rSingleStepFactor])
    rw [PMF.map_comp, hreg]
    exact congrArg (fun f => PMF.map f _)
      (funext fun k => rSingleEncode_set r base w₁ w₂ bgMem x₀ d k.val)
  | mono _ hT ih =>
    exact fun S_out hSo hfitO => (ih hsrc S_out hSo hfitO).mono (mul_le_mul_right hT _)
  | mono_peak hL _ ih => exact fun S_out hSo => ih hsrc S_out (hL.trans hSo)
  | @seq _ _ _ _ μ₁ _ _ T₂ h₁ _ ih₁ ih₂ =>
    intro S_out hSo hfitO
    rw [compileRCodeSingleWithRand_seq]
    have hb₁ := h₁.post_bounded hsrc
    obtain ⟨μ₂', T₂', hs, hbd, ht⟩ := ExecRCodeDist.lift_bind (hinj.mono fun y hy => hb₁ y hy) enc
      fun y hy => ih₂ y hy (hb₁ y hy) S_out hSo hfitO
    exact ((ih₁ hsrc S_out hSo hfitO).seq hs).congr_dist hbd (by
      rw [ht, mul_add, ← ENNReal.tsum_mul_left]
      exact (congrArg _ (tsum_congr fun _ => mul_left_comm ..)).le)
  | branch_pos hc _ ih =>
    intro S_out hSo hfitO
    rw [compileRCodeSingleWithRand_branch]
    exact (ExecRCodeDist.branch_pos ((rSingle_cond_encode ..).mpr hc)
      (ih hsrc S_out hSo hfitO)).mono
      (by rw [mul_add, mul_one]; exact add_le_add le_rfl (by norm_num [rSingleStepFactor]))
  | branch_neg hc _ ih =>
    intro S_out hSo hfitO
    rw [compileRCodeSingleWithRand_branch]
    exact (ExecRCodeDist.branch_neg (mt (rSingle_cond_encode ..).mp hc)
      (ih hsrc S_out hSo hfitO)).mono
      (by rw [mul_add]; exact add_le_add le_rfl (by norm_num [rSingleStepFactor]))
  | @loop_iter _ cond body _ _ _ _ _ hc hb _ ihb ihl =>
    exact fun S_out hSo hfitO => rSingle_loopIter hw₂ bgMem false cond body
      (hb.post_bounded hsrc) hc (ihb hsrc S_out hSo hfitO)
      fun y hy hby => ihl y hy hby S_out hSo hfitO
  | @loopUntil_iter _ cond body _ _ _ _ _ hc hb _ ihb ihl =>
    exact fun S_out hSo hfitO => rSingle_loopIter hw₂ bgMem true cond body
      (hb.post_bounded hsrc) hc (ihb hsrc S_out hSo hfitO)
      fun y hy hby => ihl y hy hby S_out hSo hfitO
  | @loop_geometric L_pk cond body I Q μ_body T_body B_body p_exit x₁ hp_pos hp_top hb hB hinv
      hp_exit hfr hx ihb =>
    intro S_out hSo hfitO
    rw [compileRCodeSingleWithRand_loop]
    refine (ExecRCodeDist.loop_geometric_map enc
      (fun z => z.Bounded w₁ ∧ z.frontier ≤ L_pk) I Q (hinj.mono fun _ h => h.1)
      (fun _ _ => rSingle_cond_encode ..) hp_pos hp_top
      (fun z hI hc ⟨hbz, _⟩ => ihb z hI hc hbz S_out hSo hfitO)
      (fun z hI hc _ => mul_le_mul_right (hB z hI hc) _) (fun z hI hc _ => hinv z hI hc)
      (fun z hI hc ⟨hbz, _⟩ y hy => ⟨(hb z hI hc).post_bounded hbz y hy,
        (hb z hI hc).post_frontier_le y hy⟩) (fun z hI hc _ => hp_exit z hI hc)
      (fun _ _ _ ⟨_, hfz⟩ => Nat.add_le_add_left (packedWords_mono (hfz.trans hSo) le_rfl) _)
      hx ⟨hsrc, hx.elim (fun ⟨hc, hI⟩ => (hb _ hI hc).frontier_le)
        fun ⟨hc, hQ⟩ => hfr _ hc hQ⟩).1.mono ?_
    simp_rw [ENNReal.div_eq_inv_mul, mul_add]
    refine add_le_add (add_le_add (le_of_eq (by ac_rfl)) ?_) (by norm_num [rSingleStepFactor])
    rw [mul_left_comm]
    exact mul_le_mul_right (by norm_num [rSingleStepFactor]) _

/-- Unconditional adaptive-adversary resizable `ExecRCodeDist` lifting for `compileRCodeRand` across
both `w₁ ≤ w₂` and `w₂ < w₁ ≤ C * w₂` (no initial scratch-zero or extra-register boundedness
hypothesis needed). Output states always equal canonical
`rBidirEncode r (oversampleCap C a) base w₁ w₂ tgt.mem y`. -/
theorem compileRCodeRand_execRCodeDist {isExact : Bool} {C a r base S_peak w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c : RCode (wordBasis isExact) r} {src : RData r} {tgt : RData (rRandBidirRegs r C a)}
    {μ : PMF (RData r)} {T : ℝ≥0∞}
    (hrel : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ src
      (tgt.comap (rBidirMultiMap r (oversampleCap C a))))
    (h : ExecRCodeDist w₁ c src μ T S_peak) :
    let cap := oversampleCap C a
    let T_tgt : ℝ≥0∞ :=
      (if w₁ ≤ w₂ then (rSingleStepFactor : ℝ≥0∞)
       else (rRandMultiStepFactor C a (rMaxConstBits c) : ℝ≥0∞)) * T +
      (rBidirOverhead r cap w₁ w₂ : ℝ≥0∞)
    ExecRCodeDist w₂ (compileRCodeRand isExact C a c) tgt
      (μ.map (rBidirEncode r cap base w₁ w₂ tgt.mem)) T_tgt (base + packedWords S_peak w₁ w₂) := by
  let cap := oversampleCap C a
  let D := 3 * cap
  let Lp := base + packedWords S_peak w₁ w₂
  have hfr0 : tgt.frontier ≤ Lp :=
    hrel.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono h.frontier_le le_rfl) base
  have hw₁ : Fits w₂ w₁ := hrel.data_rel.width_eq ▸ hrel.tgt_bounded.regs_fits _
  have hbg : ∀ j < base, Fits w₂ (tgt.mem j) := fun j _ => hrel.tgt_bounded.mem_fits j
  obtain ⟨h1, hrel1, hwSlot, hw₁eq⟩ := rBidir_exactWidth_exec hfr0 hrel
  rw [compileRCodeRand, compileRCodeWithRand_def]
  by_cases hle : w₁ ≤ w₂
  · simp only [hle, ↓reduceIte]
    obtain ⟨_, u1, hrup, huSc, hu1b, hu1m, hu1rel, hu1scr⟩ :=
      rBidir_unpackAndClear_exec hw₂ hle (t := _) (by exact hfr0) hrel1
    have hu1eq : u1.comap (rBidirSingleMap r cap) = rSingleEncode r base w₁ w₂ tgt.mem src :=
      rSingleRel_eq_encode (by omega) hu1rel hu1scr fun j _ => congrFun hu1m j
    have hs0 := rSingle_execRCodeDist (by omega) hle hbg hfitEnd hrel.src_bounded h
    dsimp only at hs0
    rw [← hu1eq] at hs0
    have hmid' : ExecRCodeDist w₂
        ((compileRCodeSingleWithRand isExact (rSingleRandCode r) c).rename (rBidirSingleMap r cap))
        u1 (μ.map fun y => (rSingleEncode r base w₁ w₂ tgt.mem y).extend (rBidirSingleMap r cap) u1)
        (rSingleStepFactor * T) Lp := by
      simpa only [PMF.map_comp, Function.comp_def] using
        ExecRCodeDist.rename (rBidirSingleMap_injective r cap) hs0
    have hpost := h.post_bounded hrel.src_bounded
    have hinjV : Set.InjOn
        (fun y => (rSingleEncode r base w₁ w₂ tgt.mem y).extend (rBidirSingleMap r cap) u1)
        μ.support := fun y₁ hy₁ y₂ hy₂ heq =>
      rSingleEncode_injOn r base w₁ w₂ (by omega) tgt.mem (hpost y₁ hy₁)
        (hpost y₂ hy₂) <| by
          simpa [RData.comap_extend (rBidirSingleMap_injective r cap)] using
            congrArg (RData.comap (rBidirSingleMap r cap)) heq
    obtain ⟨μ₂', T₂', hs, hbd, ht⟩ := ExecRCodeDist.lift_bind hinjV
      (rBidirEncode r cap base w₁ w₂ tgt.mem) (μ₂ := PMF.pure)
      (T₂ := fun _ => ((r * (3 * D + 8) + (r + 7 * D + 18) : ℕ) : ℝ≥0∞)) fun y hy => by
        have hfy : base + packedWords y.frontier w₁ w₂ ≤ Lp :=
          Nat.add_le_add_left (packedWords_mono (h.post_frontier_le y hy) le_rfl) base
        have hry := rSingleEncode_rel (by omega) hle hbg (hpost y hy) (hfitEnd.of_le hfy)
        obtain ⟨yCl, hpc, _, hclm, hclrel, hclscr⟩ :=
          rBidir_packAndClear_exec hw₂ (cap_mul_le (a := a) hC) hu1b hfy hry
        have heq := rBidirRel_eq_encode (bgMem := tgt.mem) (by omega) hclrel hclscr fun j hj => by
          rw [congrFun hclm j]
          exact (packedRMem_spec (bgMem := tgt.mem) (by omega)
            fun i _ => (hpost y hy).mem_fits i).2.2.1 j hj
        simpa only [PMF.map, PMF.pure_bind, Function.comp_apply] using
          ExecRCodeDist.of_demonicExec (hpc.mono le_rfl fun _ hz => hz.trans heq)
    have hbody := (ExecRCodeDist.of_demonicExec hrup).seq_pure <|
      (ExecRCodeDist.of_demonicExec huSc).seq_pure <|
      (hmid'.seq hs).congr_dist (by rw [hbd, PMF.bind_pure]) (by
        rw [ht, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul])
    refine ((ExecRCodeDist.of_demonicExec h1).seq_pure
      (ExecRCodeDist.branch_neg (by
        change ¬(_ < _)
        simp only [RData.toData_regs]
        rw [hwSlot, hw₁eq]
        omega) hbody)).mono ?_
    exact le_of_eq (by
      dsimp only [rBidirOverhead, D, cap]
      rw [ite_eq_left hle]
      push_cast
      ring_nf)
  · simp only [hle, ↓reduceIte]
    obtain ⟨t2, hclr, _, hrel2, hscr2, ht2m⟩ :=
      clearRBidirScratch_exec (x := _) (by exact hfr0) hrel1
    have ht2eq : t2 = rBidirEncode r cap base w₁ w₂ tgt.mem src :=
      rBidirRel_eq_encode (by omega) hrel2 hscr2 fun j _ => congrFun ht2m j
    have hm0 := rMulti_execRCodeDist (C := C) (a := a) hw₂ hC hw₁ hbg hfitEnd le_rfl
      hrel.src_bounded h
    dsimp only at hm0
    rw [← rBidirEncode_comap_multi r cap base w₁ w₂ tgt.mem src, ← ht2eq] at hm0
    have hm' : ExecRCodeDist w₂
        ((compileRCodeMultiWithRand isExact cap (rMultiRand C a) c).rename (rBidirMultiMap r cap))
        t2 (μ.map (rBidirEncode r cap base w₁ w₂ tgt.mem))
        ((rRandMultiStepFactor C a (rMaxConstBits c) : ℝ≥0∞) * T) Lp := by
      have hm := ExecRCodeDist.rename (rBidirMultiMap_injective r cap) hm0
      rw [ht2eq] at hm ⊢
      dsimp only [cap] at hm ⊢
      simpa only [PMF.map_comp, Function.comp_def,
        rBidirEncode_extend_multi r (oversampleCap C a) base w₁ w₂ tgt.mem src] using hm
    refine ((ExecRCodeDist.of_demonicExec h1).seq_pure
      (ExecRCodeDist.branch_pos (by
        change _ < _
        simp only [RData.toData_regs]
        rw [hwSlot, hw₁eq]
        omega)
        ((ExecRCodeDist.of_demonicExec hclr).seq_pure hm'))).mono ?_
    exact le_of_eq (by
      dsimp only [rBidirOverhead, D, cap]
      rw [ite_eq_right hle]
      push_cast
      ring_nf)

/-- Adaptive-adversary resizable bidirectional randomized lifting on flat
`(compileRCodeRand isExact C a c).program out`, derived directly from
`compileRCodeRand_execRCodeDist`. Temporary compatibility corollary retained solely for
`DataStructure.WordRAM.Resizable.WordSizeRand` (tracked for removal in `#13297`). -/
theorem compileRCodeRand_program {isExact : Bool} {C a r base S_peak w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c : RCode (wordBasis isExact) r} {src : RData r} {tgt : RData (rRandBidirRegs r C a)}
    {μ : PMF (RData r)} {T : ℝ≥0∞} (out : Fin (rRandBidirRegs r C a))
    (hrel : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ src
      (tgt.comap (rBidirMultiMap r (oversampleCap C a))))
    (h : ExecRCodeDist w₁ c src μ T S_peak) :
    let cap := oversampleCap C a
    let Lp := base + packedWords S_peak w₁ w₂
    let p := (compileRCodeRand isExact C a c).program out
    let T_tgt : ℝ≥0∞ :=
      ((if w₁ ≤ w₂ then (rSingleStepFactor : ℝ≥0∞)
        else (rRandMultiStepFactor C a (rMaxConstBits c) : ℝ≥0∞)) * T +
        (rBidirOverhead r cap w₁ w₂ : ℝ≥0∞)) + 1
    RDemonicFaultFree w₂ p ⟨0, tgt⟩ ∧
    PeakFrontierLe w₂ Lp p ⟨0, tgt⟩ ∧
    AlmostSurelyHaltsDemonic w₂ p ⟨0, tgt⟩ ∧
    expectedTimeDemonic w₂ p ⟨0, tgt⟩ ≤ T_tgt ∧
    ∀ (adv : RAdv (rRandBidirRegs r C a)) (y : RData r),
      (⨆ t : ℕ, (evalRandDemonic w₂ adv p t ⟨0, tgt⟩).toOuterMeasure
        (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y)) = μ y := by
  let cap := oversampleCap C a
  let enc := rBidirEncode r cap base w₁ w₂ tgt.mem
  have hw₁ : Fits w₂ w₁ := hrel.data_rel.width_eq ▸ hrel.tgt_bounded.regs_fits _
  have hbg : ∀ j < base, Fits w₂ (tgt.mem j) := fun j _ => hrel.tgt_bounded.mem_fits j
  have hpost := h.post_bounded hrel.src_bounded
  have hprog := (compileRCodeRand_execRCodeDist hw₂ hC hfitEnd hrel h).toExecRProgramDist out
  have hdisj : Pairwise fun y₁ y₂ => Disjoint (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y₁)
      (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y₂) := fun _ _ hne =>
    Set.disjoint_left.mpr <| by
      rintro _ ⟨_, _, rfl, hr₁, _⟩ ⟨_, _, h2, hr₂, _⟩
      injection h2 with _ hd
      subst hd
      have hfr := hr₁.size_eq.symm.trans hr₂.size_eq
      exact hne (RData.ext
        (funext fun i => (hr₁.data_rel.reg_eq i).symm.trans (hr₂.data_rel.reg_eq i))
        (funext fun i => if hi : i < _ then
            (hr₁.data_rel.packed.read_eq i hi).symm.trans
              (hr₂.data_rel.packed.read_eq i (hfr ▸ hi))
          else (hr₁.src_bounded.zero_above (Nat.not_lt.mp hi)).trans
            (hr₂.src_bounded.zero_above (hfr ▸ Nat.not_lt.mp hi)).symm) hfr)
  have hfib adv := Cslib.Probability.PMF.iSup_disjoint_fiber_eq μ
    (fun t => evalRandDemonic w₂ adv ((compileRCodeRand isExact C a c).program out) t ⟨0, tgt⟩)
    (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem) (RCfg.haltedSet _)
    (fun _ => evalRandDemonic_toOuterMeasure_mono w₂ adv _ _ fun _ ⟨v, d, hc, _⟩ => ⟨v, d, hc⟩)
    (fun _ _ ⟨v, d, hc, _⟩ => ⟨v, d, hc⟩) hdisj fun y => by
      by_cases hy : y ∈ μ.support
      · have hfy := hfitEnd.of_le
          (Nat.add_le_add_left (packedWords_mono (h.post_frontier_le y hy) le_rfl) _)
        obtain ⟨_, hry, _, hpy⟩ :=
          rBidirEncode_spec hw₂ (cap_mul_le (a := a) hC) hw₁ hbg (hpost y hy) hfy
        exact (Cslib.Probability.PMF.le_map_apply μ enc y).trans
          ((hprog.halted_le adv (enc y)).trans <| iSup_mono fun t => by
            rw [← PMF.toOuterMeasure_apply_singleton]
            exact PMF.toOuterMeasure_mono _ (Set.inter_subset_left.trans <|
              Set.singleton_subset_iff.mpr (show RCfg.halted ((enc y).regs out) (enc y) ∈
                rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y from
                ⟨(enc y).regs out, enc y, rfl, hry, hpy⟩)))
      · simp [(PMF.apply_eq_zero_iff ..).mpr hy]
  exact ⟨hprog.faultFree, hprog.peakFrontierLe, ⟨hprog.faultFree, fun adv => (hfib adv).1⟩,
    hprog.expectedTime_le, fun adv => (hfib adv).2⟩

end Cslib.WordRAM.WordSize

end
