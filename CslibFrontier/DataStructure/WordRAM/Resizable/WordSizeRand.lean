/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.WordSize.RandomizedResizable
public import CslibFrontier.DataStructure.WordRAM.Resizable.WordSize
public import CslibFrontier.DataStructure.WordRAM.Resizable.Randomized.StateTransition
public import CslibFrontier.DataStructure.WordRAM.Resizable.Randomized.ObliviousSequence

import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Pullback
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases

/-!
# Randomized Resizable Word RAM Adaptive-Adversary Flat-Program Lifting

Bidirectional word-size adjustment for randomized data structures on the word-granular **Resizable
Word RAM** (`Cslib.WordRAM.Resizable`), mapping source word width `w₁` to any target width `w₂`
with `2 ≤ w₂` and `w₁ ≤ C * w₂` (and `Fits w₂ w₁` when initializing `RMultiRel` via
`rInitMultiData`).

This module currently lifts multi-operation executions of `Resizable.Randomized.StateTransitionImpl`
and `Resizable.Randomized.ObliviousSequenceImpl` (starting at `srcBase = 0`) to the compiled flat
`RProgram`s produced by `compileRCodeRand isExact C a` under arbitrary adaptive growth adversaries,
via the compatibility corollary `compileRCodeRand_program`, preserving exact limiting halting
probabilities modulo `rBidirHaltedFiber`, caller memory `[0, base)`, tight resting and peak
frontiers `base + packedWords S w₁ w₂`, seed-marginal bounds, `S.Contract ops`, and width-uniform
expected step dilation (with factors depending on `C`, `a`, `r_ds`, and `rMaxConstBits`).

`compileRCodeRand_execRCodeDist` now provides unconditional direct target `ExecRCodeDist` lifting
to canonical scratch-cleared `rBidirEncode` states across `.grow`. This module has not yet been
migrated off `compileRCodeRand_program` and its flat-program fiber wrappers
(`FiberExecRProgramDist`, `haltedDataPMF`, `FiberStateSteps`, `FiberOblivSteps`); unlike the
deterministic wrapper in `CslibFrontier.DataStructure.WordRAM.Resizable.WordSize` (and the
fixed-memory sibling in `CslibFrontier.DataStructure.WordRAM.WordSizeRand`), these theorems still
take a pre-encoded
multi-limb initial state `tgt₀` (e.g. via `rInitMultiData`), inject inputs via the uncharged
overwrite `rPrepareMulti`, and decode outputs via `rRandDecode`. Replacing these flat-program fiber
wrappers (and deleting `compileRCodeRand_program` and `rBidirHaltedFiber`) with drop-in compiled
`Resizable.Randomized.StateTransitionImpl` and `ObliviousSequenceImpl` certificates using uniform
runtime initialization and lane packing/unpacking is tracked in `#13297` for the immediate
follow-up PR. Source-width space fit bounds `hfit₀_w₁` and `hpeak_w₁` are guarded by `w₁ < w₂ →`
(they follow from `hfit₀_w₂` and `hpeak_w₂` whenever `w₂ ≤ w₁`).

## Main definitions

* `Cslib.DataStructure.WordRAM.Resizable.WordSize.rRandStepFactor`, `rRandBodyOverhead`: expected
  step dilation and additive overhead constants for compiled flat `RProgram`s.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.rInitMultiData`, `rPrepareMulti`, `rRandDecode`:
  multi-limb state initialization, operation-input preparation, and decoding helpers for
  `rRandBidirRegs`.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.FiberExecRProgramDist`, `haltedDataPMF`,
  `FiberStateSteps`, `FiberOblivSteps` (specializing `SeedCoupled.PrefixExecSteps`):
  adaptive-adversary flat `RProgram` execution predicates and limiting halted-state distribution
  modulo `rBidirHaltedFiber`.

## Main results

* `Cslib.DataStructure.WordRAM.Resizable.WordSize.rInitMultiData_rel`: initial `RMultiRel` witness
  for `rInitMultiData`.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.haltedDataPMF_apply`, `haltedDataPMF_spec`:
  point-mass formula, decoded pushforward, and support invariants for `haltedDataPMF`.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.FiberStateSteps.caller_mem`: preserves the caller
  memory prefix `[0, base)` across `FiberStateSteps`.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.not_fiberExecRProgramDist_halt`,
  `not_fiberStateSteps_halt`, `not_fiberOblivSteps_halt`: soundness checks rejecting trivial
  one-instruction `[.halt out]` stubs.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.adjustRRandStateTransition_seq_program`:
  end-to-end adaptive-adversary flat-`RProgram` sequence lifting for
  `Resizable.Randomized.StateTransitionImpl`.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.adjustRObliviousSequence_seq_program`:
  end-to-end adaptive-adversary flat-`RProgram` sequence lifting for
  `Resizable.Randomized.ObliviousSequenceImpl`, preserving `S.Contract ops`.
-/

public section

open scoped ENNReal

namespace Cslib.DataStructure.WordRAM.Resizable.WordSize

open Cslib.WordRAM Cslib.WordRAM.WordSize Cslib.WordRAM.Multiword Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.WordRAM.WordSize
open Cslib.DataStructure.WordRAM.Resizable Cslib.DataStructure.SeedCoupled
open Cslib.Probability.PMF (pmfPullback pmfPullback_map_fst pmfPullback_map_snd
  pmfPullback_support map_congr_on_support bind_congr_on_support tsum_mul_affine tsum_map_mul
  tsum_mul_le_of_support)

universe u v z

/-- Per-source-step expected instruction dilation of `compileRCodeRand`. -/
abbrev rRandStepFactor (C a w₁ w₂ maxBits : ℕ) : ℕ :=
  if w₁ ≤ w₂ then rSingleStepFactor else rRandMultiStepFactor C a maxBits

/-- Per-call additive expected overhead of flat `(compileRCodeRand isExact C a c).program out`. -/
abbrev rRandBodyOverhead (r C a w₁ w₂ : ℕ) : ℕ :=
  rBidirOverhead r (oversampleCap C a) w₁ w₂ + 1

/-- Decode the logical resizable machine state held inside `RData (rRandBidirRegs r C a)`. -/
abbrev rRandDecode (r C a base w₁ w₂ : ℕ) (z : RData (rRandBidirRegs r C a)) : RData r :=
  rDecode r (oversampleCap C a) base w₁ w₂ z

private theorem digit_fits_word {w₂ x k : ℕ} (hw₂ : 2 ≤ w₂) :
    Fits w₂ ((x / radix w₂ ^ k) % radix w₂) :=
  lt_trans (Nat.mod_lt _ (Nat.zero_lt_of_lt (one_lt_radix hw₂)))
    (Nat.pow_lt_pow_right (by omega) (Nat.div_lt_self (by omega) (by decide)))

private theorem ofDigits_div_mod_eq {w₂ d v : ℕ} (hv : v < radix w₂ ^ d) :
    Nat.ofDigits (radix w₂) (List.ofFn fun k : Fin d => (v / radix w₂ ^ k.val) % radix w₂) = v := by
  obtain ⟨cs, hcs, hval⟩ := Nat.exists_ofDigits_ofFn hv
  simpa only [funext fun k => hval ▸ Nat.ofDigits_ofFn_div_mod cs hcs k] using hval

private theorem peakFitsOpSeq_of_packed {D : StateTransitionSpec.{u, v, z}}
    {base w₁ w₂ : ℕ} {peak : D.State → D.Op → ℕ} {s : D.State} {ops : List D.Op}
    (hw₂ : 2 ≤ w₂) (hge : w₂ ≤ w₁)
    (h : PeakFitsOpSeq w₂ base (fun st o => packedWords (peak st o) w₁ w₂) s ops) :
    PeakFitsOpSeq w₁ 0 peak s ops := by
  induction ops generalizing s with
  | nil => trivial
  | cons o os ih =>
    refine ⟨?_, fun s' a hst => ih (h.2 s' a hst)⟩
    simpa using fits_src_of_packed_guard (by omega) h.1
      (fun hlt => absurd hlt (Nat.not_lt.mpr hge))

private theorem obliviousPeakFits_of_packed {Op : Type u}
    {base w₁ w₂ : ℕ} {peak : List Op → Op → ℕ} {pref ops : List Op}
    (hw₂ : 2 ≤ w₂) (hge : w₂ ≤ w₁)
    (h : Resizable.Randomized.ObliviousPeakFits w₂ base
      (fun ps o => packedWords (peak ps o) w₁ w₂) pref ops) :
    Resizable.Randomized.ObliviousPeakFits w₁ 0 peak pref ops := by
  induction ops generalizing pref with
  | nil => trivial
  | cons o os ih =>
    refine ⟨?_, ih h.2⟩
    simpa using fits_src_of_packed_guard (by omega) h.1
      (fun hlt => absurd hlt (Nat.not_lt.mpr hge))

/-- Canonical initial empty-frontier target state encoding `srcRegs : Fin r → ℕ` in multi-limb
form above `bgMem` on `[0, base)`, delegating to `initBidirData` at `S = 0`. -/
@[expose] def rInitMultiData {r : ℕ} (C a base w₁ w₂ : ℕ)
    (srcRegs : Fin r → ℕ) (bgMem : ℕ → ℕ := fun _ => 0) : RData (rRandBidirRegs r C a) :=
  let bg := fun addr => if addr < base then bgMem addr else 0
  let z := initBidirData r (3 * oversampleCap C a) base 0 w₁ w₂ ⟨srcRegs, fun _ => 0⟩ bg
  ⟨fun q => if h : q.val < bidirRegs r (oversampleCap C a) then z.regs ⟨q.val, h⟩ else 0,
    z.mem, base⟩

/-- `rInitMultiData` is `w₂`-bounded and satisfies `RMultiRel` for `⟨srcRegs, fun _ => 0, 0⟩`. -/
theorem rInitMultiData_rel {r : ℕ} (C a base w₁ w₂ : ℕ) {srcRegs : Fin r → ℕ} {bgMem : ℕ → ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : w₂ < w₁ → Fits w₂ w₁) (hbase : Fits w₂ base)
    (hsrc : ∀ i, Fits w₁ (srcRegs i)) (hbg : ∀ addr < base, Fits w₂ (bgMem addr)) :
    let tgt₀ := rInitMultiData C a base w₁ w₂ srcRegs bgMem
    tgt₀.Bounded w₂ ∧
      RMultiRel r (3 * oversampleCap C a) base w₁ w₂ ⟨srcRegs, fun _ => 0, 0⟩
        (tgt₀.comap (rBidirMultiMap r (oversampleCap C a))) ∧
      ∀ addr < base, tgt₀.mem addr = bgMem addr := by
  let cap := oversampleCap C a
  let bg := fun addr => if addr < base then bgMem addr else 0
  let z := initBidirData r (3 * cap) base 0 w₁ w₂ ⟨srcRegs, fun _ => 0⟩ bg
  have hw₁' : Fits w₂ w₁ := (le_or_gt w₁ w₂).elim (fun h => lt_of_le_of_lt h Nat.lt_two_pow_self)
    hw₁_fit
  have hbg' : ∀ addr, Fits w₂ (bg addr) := fun addr => by
    dsimp only [bg]
    split_ifs with h
    · exact hbg addr h
    · exact fits_zero w₂
  have hcap : 2 ^ w₁ ≤ radix w₂ ^ (3 * cap) :=
    two_pow_le_radix_pow (width_le_three_mul_half hw₂ (cap_mul_le (a := a) hC))
  obtain ⟨hzb, hzr, hzm⟩ := initBidirData_multiRel (x₀ := ⟨srcRegs, fun _ => 0⟩) hw₂ hcap hbase
    hw₁' ⟨hsrc, fun _ => fits_zero w₁⟩ hbg'
  have hzmem : z.mem = bg := funext fun a => hzm a (by
    rw [packedWords_zero, Nat.add_zero]
    exact lt_or_ge a base)
  obtain ⟨hub, hru⟩ := rMultiRel_of_extend (C := cap) (src := ⟨srcRegs, fun _ => 0, 0⟩)
    (x := ⟨fun _ => 0, bg, base⟩) (z := z)
    ⟨⟨hsrc, fun _ => fits_zero w₁⟩, fits_zero w₁, fun _ _ => rfl⟩
    ⟨⟨fun _ => fits_zero w₂, hbg'⟩, hbase, fun addr ha => ite_eq_right (Nat.not_lt.mpr ha)⟩
    hzb hzmem hzr (by simp [packedWords_zero]) rfl
  have hext : rInitMultiData C a base w₁ w₂ srcRegs bgMem =
      ⟨(z.extend (Fin.castAdd 3) ⟨fun _ => 0, bg⟩).regs, z.mem, base⟩ := by
    refine RData.ext (funext fun q => ?_) rfl rfl
    dsimp only [rInitMultiData, z, bg]
    split_ifs with h
    · exact ((Fin.castAdd_injective _ 3).extend_apply z.regs (fun _ => 0) ⟨q.val, h⟩).symm
    · symm
      exact Data.extend_regs_of_forall_ne _ _ _ fun j hj => by
        subst hj
        exact h j.isLt
  rw [hext]
  exact ⟨hub, hru, fun addr ha => (hzm addr (Or.inl ha)).trans (ite_eq_left ha)⟩

/-- Uncharged mathematical operation-input replacement overwriting the `3 * oversampleCap C a`
limbs of every `input i = true` source register with the canonical `radix w₂` digits of
`encode o i`, mirroring `SubroutineCode.prepare` on the multi-limb layout. -/
@[expose] def rPrepareMulti {O : Type*} {r : ℕ} (C a w₂ : ℕ) (input : Fin r → Bool)
    (encode : O → Fin r → ℕ) (o : O) (tgt : RData (rRandBidirRegs r C a)) :
    RData (rRandBidirRegs r C a) where
  regs q :=
    let d := 3 * oversampleCap C a
    if h : q.val < r * d then
      let i : Fin r := ⟨q.val / d, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      if input i = true then (encode o i / radix w₂ ^ (q.val % d)) % radix w₂ else tgt.regs q
    else tgt.regs q
  mem := tgt.mem
  frontier := tgt.frontier

private theorem rPrepareMulti_rel {O : Type*} {B : Basis} {r k_init C a base w₁ w₂ : ℕ}
    (P : SubroutineCode B r k_init) {encode : O → Fin r → ℕ} {o : O} {src : RData r}
    {tgt : RData (rRandBidirRegs r C a)} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (htb : tgt.Bounded w₂)
    (hrel : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ src
      (tgt.comap (rBidirMultiMap r (oversampleCap C a))))
    (hfit : ∀ i, P.input i = true → Fits w₁ (encode o i)) :
    let tgt' := rPrepareMulti C a w₂ P.input encode o tgt
    tgt'.Bounded w₂ ∧
      RMultiRel r (3 * oversampleCap C a) base w₁ w₂ (P.prepare encode o src)
        (tgt'.comap (rBidirMultiMap r (oversampleCap C a))) := by
  let cap := oversampleCap C a
  let d := 3 * cap
  have hcap : 2 ^ w₁ ≤ radix w₂ ^ d :=
    two_pow_le_radix_pow (width_le_three_mul_half hw₂ (cap_mul_le (a := a) hC))
  have htb' : (rPrepareMulti C a w₂ P.input encode o tgt).Bounded w₂ :=
    ⟨⟨fun q => by
      dsimp only [rPrepareMulti, RData.toData]
      split_ifs
      · exact digit_fits_word hw₂
      · exact htb.regs_fits q
      · exact htb.regs_fits q, htb.1.2⟩, htb.2.1, htb.2.2⟩
  have hdig (i : Fin r) (k : Fin (3 * oversampleCap C a)) :
      (rPrepareMulti C a w₂ P.input encode o tgt).regs
          (Fin.castAdd 3 (Fin.castAdd r (multiLimb r (3 * oversampleCap C a) i k))) =
        if P.input i = true then (encode o i / radix w₂ ^ k.val) % radix w₂
        else tgt.regs
          (Fin.castAdd 3 (Fin.castAdd r (multiLimb r (3 * oversampleCap C a) i k))) := by
    have ⟨hdiv, hmod⟩ := multiLimb_div_mod r d i k
    simp [rPrepareMulti, multiLimb, multiLimb_lt r d i k, d, cap, hdiv, hmod]
  have hd := rData_comap_castAdd r cap tgt ▸ hrel.data_rel
  refine ⟨htb', P.prepare_bounded hrel.src_bounded hfit, htb'.comap _, ?_, hrel.frontier_eq, ?_⟩
  · rw [rData_comap_castAdd]
    refine ⟨htb'.1.comap _, (P.prepare_bounded hrel.src_bounded hfit).regs_fits,
      by simpa [rPrepareMulti, multiBaseReg, d, cap] using hd.base_eq,
      by simpa [rPrepareMulti, multiWidthReg, d, cap] using hd.width_eq, fun i j hj => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
        simp only [Data.comap_regs, Function.comp_apply, RData.toData_regs, hdig i k]
        split_ifs
        · exact Nat.mod_lt _ (Nat.zero_lt_of_lt (one_lt_radix hw₂))
        · exact hd.limbs_bounded i _ hj,
      fun i => by
        by_cases hi : P.input i = true
        · simpa only [value, multiLimbList, List.map_ofFn, Function.comp_def, Data.comap_regs,
            RData.toData_regs, SubroutineCode.prepare, SubroutineCode.prepareRegs, hdig, hi,
            ↓reduceIte] using ofDigits_div_mod_eq (lt_of_lt_of_le (hfit i hi) hcap)
        · dsimp only [SubroutineCode.prepare, SubroutineCode.prepareRegs, RData.toData]
          rw [ite_eq_right_iff.mpr fun h => absurd h hi]
          refine (value_congr fun j hj => ?_).trans (hd.reg_eq i)
          obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
          simp only [Data.comap_regs, Function.comp_apply, RData.toData_regs, hdig i k, hi,
            Bool.false_eq_true, ↓reduceIte], hd.packed⟩
  · have hge : ¬bidirRegs r cap < r * d := by
      dsimp [bidirRegs, multiRegs, d]
      omega
    simpa [RData.comap, rBidirMultiMap_size, rSizeReg, rPrepareMulti, d, cap, hge] using
      hrel.size_eq

/-- Adaptive-adversary flat `RProgram` execution contract matching `compileRCodeRand_program`:
fault-free, peak frontier `≤ base + packedWords S_peak w₁ w₂`, almost surely halting, expected time
`≤ T`, and limiting halting mass on every `rBidirHaltedFiber` equal to `μ y`. -/
@[expose] def FiberExecRProgramDist {B : Basis} {r : ℕ} (C a base w₁ w₂ : ℕ)
    (p : RProgram B (rRandBidirRegs r C a)) (tgt : RData (rRandBidirRegs r C a))
    (μ : PMF (RData r)) (T : ℝ≥0∞) (S_peak : ℕ) : Prop :=
  let Lp := base + packedWords S_peak w₁ w₂
  RDemonicFaultFree w₂ p ⟨0, tgt⟩ ∧
  PeakFrontierLe w₂ Lp p ⟨0, tgt⟩ ∧
  AlmostSurelyHaltsDemonic w₂ p ⟨0, tgt⟩ ∧
  expectedTimeDemonic w₂ p ⟨0, tgt⟩ ≤ T ∧
  ∀ (adv : RAdv (rRandBidirRegs r C a)) (y : RData r),
    (⨆ t : ℕ, (evalRandDemonic w₂ adv p t ⟨0, tgt⟩).toOuterMeasure
      (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y)) = μ y

open scoped Classical in
private theorem haltedPair_mass_eq_one {B : Basis} {r C a base w₁ w₂ : ℕ}
    {p : RProgram B (rRandBidirRegs r C a)} {tgt : RData (rRandBidirRegs r C a)}
    {μ : PMF (RData r)} {T : ℝ≥0∞} {S_peak : ℕ}
    (hfib : FiberExecRProgramDist C a base w₁ w₂ p tgt μ T S_peak)
    (adv : RAdv (rRandBidirRegs r C a)) :
    let f : ℕ × RData (rRandBidirRegs r C a) → ℝ≥0∞ :=
      fun q => ⨆ t : ℕ, evalRandDemonic w₂ adv p t ⟨0, tgt⟩ (.halted q.1 q.2)
    HasSum f 1 ∧
      (∀ q, f q ≠ 0 →
        RMultiRel r (3 * oversampleCap C a) base w₁ w₂ (rRandDecode r C a base w₁ w₂ q.2)
          (q.2.comap (rBidirMultiMap r (oversampleCap C a))) ∧
        ∀ addr < base, q.2.mem addr = tgt.mem addr) ∧
      ∀ y, (∑' q, if rRandDecode r C a base w₁ w₂ q.2 = y then f q else 0) = μ y := by
  let mkH : ℕ × RData (rRandBidirRegs r C a) → RCfg (rRandBidirRegs r C a) :=
    fun q => .halted q.1 q.2
  have hinj : Function.Injective mkH := fun ⟨_, _⟩ ⟨_, _⟩ h => by
    cases h
    rfl
  let f (q : ℕ × RData (rRandBidirRegs r C a)) : ℝ≥0∞ :=
    ⨆ t : ℕ, evalRandDemonic w₂ adv p t ⟨0, tgt⟩ (mkH q)
  let good (d : RData (rRandBidirRegs r C a)) : Prop :=
    RMultiRel r (3 * oversampleCap C a) base w₁ w₂ (rRandDecode r C a base w₁ w₂ d)
      (d.comap (rBidirMultiMap r (oversampleCap C a))) ∧
    ∀ addr < base, d.mem addr = tgt.mem addr
  have hmono (q) : Monotone fun t => evalRandDemonic w₂ adv p t ⟨0, tgt⟩ (mkH q) :=
    evalRandDemonic_halted_mono w₂ adv p ⟨0, tgt⟩ q.1 q.2
  have hle_one : (∑' q, f q) ≤ 1 := by
    rw [ENNReal.tsum_iSup_of_monotone hmono]
    exact iSup_le fun t => (tsum_comp_le_tsum_of_injective hinj _).trans (PMF.tsum_coe _).le
  have hby_y (y) : (∑' q, if good q.2 ∧ rRandDecode r C a base w₁ w₂ q.2 = y then f q else 0) =
      μ y := by
    rw [← hfib.2.2.2.2 adv y]
    have hiff (q : ℕ × RData (rRandBidirRegs r C a)) :
        mkH q ∈ rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y ↔
          good q.2 ∧ rRandDecode r C a base w₁ w₂ q.2 = y :=
      ⟨fun ⟨_, _, h, hrel, hmem⟩ => by
          cases h
          have hd : rRandDecode r C a base w₁ w₂ q.2 = y := rDecode_eq hrel
          exact ⟨⟨hd.symm ▸ hrel, hmem⟩, hd⟩,
        fun hq => ⟨q.1, q.2, rfl, hq.2 ▸ hq.1.1, hq.1.2⟩⟩
    have hstep (t) : (evalRandDemonic w₂ adv p t ⟨0, tgt⟩).toOuterMeasure
        (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y) =
        ∑' q, if good q.2 ∧ rRandDecode r C a base w₁ w₂ q.2 = y then
          evalRandDemonic w₂ adv p t ⟨0, tgt⟩ (mkH q) else 0 := by
      rw [PMF.toOuterMeasure_apply, ← hinj.tsum_eq fun cfg hne => by
        obtain ⟨v, d, h, _⟩ := Set.mem_of_indicator_ne_zero hne
        exact ⟨(v, d), h.symm⟩]
      exact tsum_congr fun q => by simp [Set.indicator, hiff q]
    simp_rw [hstep]
    rw [← ENNReal.tsum_iSup_of_monotone fun q => by
      split_ifs <;> [exact hmono q; exact monotone_const]]
    exact tsum_congr fun q => by split_ifs <;> [rfl; exact iSup_const.symm]
  have hgood_sum : (∑' q, if good q.2 then f q else 0) = 1 :=
    (tsum_congr fun q => by by_cases hg : good q.2 <;> simp [hg]).trans <|
      tsum_comm.trans ((tsum_congr hby_y).trans (PMF.tsum_coe μ))
  have hsplit : (∑' q, f q) = 1 + ∑' q, if ¬good q.2 then f q else 0 := by
    rw [← hgood_sum, ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
    exact tsum_congr fun q => by split_ifs <;> simp
  have hbad_zero : (∑' q, if ¬good q.2 then f q else 0) = 0 := by_contra fun hne =>
    not_lt_of_ge (hsplit ▸ hle_one) (ENNReal.lt_add_right ENNReal.one_ne_top hne)
  have hsupp_good (q) (hne : f q ≠ 0) : good q.2 := by_contra fun hng =>
    hne (by simpa [hng] using tsum_eq_zero_iff.mp hbad_zero q)
  exact ⟨CompleteLattice.summable.hasSum_iff.mpr (by rw [hsplit, hbad_zero, add_zero]),
    hsupp_good, fun y => (tsum_congr fun q =>
      if hg : good q.2 then by simp [f, mkH, hg]
      else by
        have h0 : f q = 0 := by_contra fun hne => hg (hsupp_good q hne)
        simpa [f, mkH, hg] using fun _ => ENNReal.iSup_eq_zero.mp h0).trans (hby_y y)⟩

private noncomputable def haltedPairPMF {B : Basis} {r C a base w₁ w₂ : ℕ}
    {p : RProgram B (rRandBidirRegs r C a)} {tgt : RData (rRandBidirRegs r C a)}
    {μ : PMF (RData r)} {T : ℝ≥0∞} {S_peak : ℕ}
    (hfib : FiberExecRProgramDist C a base w₁ w₂ p tgt μ T S_peak)
    (adv : RAdv (rRandBidirRegs r C a)) : PMF (ℕ × RData (rRandBidirRegs r C a)) :=
  ⟨fun q => ⨆ t : ℕ, evalRandDemonic w₂ adv p t ⟨0, tgt⟩ (.halted q.1 q.2),
    (haltedPair_mass_eq_one hfib adv).1⟩

/-- Limiting halted physical-state distribution of `p` under adaptive adversary `adv` for any
`FiberExecRProgramDist` witness. -/
noncomputable def haltedDataPMF {B : Basis} {r C a base w₁ w₂ : ℕ}
    {p : RProgram B (rRandBidirRegs r C a)} {tgt : RData (rRandBidirRegs r C a)}
    {μ : PMF (RData r)} {T : ℝ≥0∞} {S_peak : ℕ}
    (hfib : FiberExecRProgramDist C a base w₁ w₂ p tgt μ T S_peak)
    (adv : RAdv (rRandBidirRegs r C a)) : PMF (RData (rRandBidirRegs r C a)) :=
  (haltedPairPMF hfib adv).map Prod.snd

/-- Point-mass formula for `haltedDataPMF`: the mass at physical state `d` sums the limiting
halting probability over all halted return values `v : ℕ`. -/
theorem haltedDataPMF_apply {B : Basis} {r C a base w₁ w₂ : ℕ}
    {p : RProgram B (rRandBidirRegs r C a)} {tgt : RData (rRandBidirRegs r C a)}
    {μ : PMF (RData r)} {T : ℝ≥0∞} {S_peak : ℕ}
    (hfib : FiberExecRProgramDist C a base w₁ w₂ p tgt μ T S_peak)
    (adv : RAdv (rRandBidirRegs r C a)) (d : RData (rRandBidirRegs r C a)) :
    haltedDataPMF hfib adv d =
      ∑' v : ℕ, ⨆ t : ℕ, evalRandDemonic w₂ adv p t ⟨0, tgt⟩ (.halted v d) := by
  classical
  change ((haltedPairPMF hfib adv).map Prod.snd) d = _
  rw [PMF.map_apply, tsum_prod']
  exact tsum_congr fun v => tsum_ite_eq' d _

open scoped Classical in
/-- Decoding `haltedDataPMF hfib adv` via `rRandDecode` recovers the target logical distribution
`μ`, and every supported physical state is `w₂`-bounded, satisfies `RMultiRel`, and preserves caller
prefix memory `[0, base)`. -/
theorem haltedDataPMF_spec {B : Basis} {r C a base w₁ w₂ : ℕ}
    {p : RProgram B (rRandBidirRegs r C a)} {tgt : RData (rRandBidirRegs r C a)}
    {μ : PMF (RData r)} {T : ℝ≥0∞} {S_peak : ℕ} (htb : tgt.Bounded w₂)
    (hfib : FiberExecRProgramDist C a base w₁ w₂ p tgt μ T S_peak)
    (adv : RAdv (rRandBidirRegs r C a)) :
    (haltedDataPMF hfib adv).map (rRandDecode r C a base w₁ w₂) = μ ∧
      ∀ d ∈ (haltedDataPMF hfib adv).support, d.Bounded w₂ ∧
        RMultiRel r (3 * oversampleCap C a) base w₁ w₂ (rRandDecode r C a base w₁ w₂ d)
          (d.comap (rBidirMultiMap r (oversampleCap C a))) ∧
        ∀ addr < base, d.mem addr = tgt.mem addr := by
  obtain ⟨_, hgood, hmap⟩ := haltedPair_mass_eq_one hfib adv
  refine ⟨?_, fun d hd => ?_⟩
  · ext y
    change (((haltedPairPMF hfib adv).map Prod.snd).map (rRandDecode r C a base w₁ w₂)) y = μ y
    rw [PMF.map_comp, PMF.map_apply, ← hmap y]
    exact tsum_congr fun q => by
      by_cases h : rRandDecode r C a base w₁ w₂ q.2 = y
      · simp only [Function.comp_apply, h, ↓reduceIte]
        rfl
      · simp [h, Ne.symm h]
  · obtain ⟨⟨v, d'⟩, hvd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hd
    have hne : (⨆ t : ℕ, evalRandDemonic w₂ adv p t ⟨0, tgt⟩ (.halted v d')) ≠ 0 := hvd
    obtain ⟨t, ht⟩ : ∃ t, evalRandDemonic w₂ adv p t ⟨0, tgt⟩ (.halted v d') ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (by simp [hall])
    exact ⟨evalRandDemonic_halted_bounded adv p t htb ht, hgood (v, d') hne⟩

private theorem haltedDataPMF_cast {B : Basis} {r C a base w₁ w₂ : ℕ}
    {p : RProgram B (rRandBidirRegs r C a)} {tgt : RData (rRandBidirRegs r C a)}
    {μ₁ μ₂ : PMF (RData r)} {T : ℝ≥0∞} {S_peak : ℕ} (h : μ₁ = μ₂)
    (hf : FiberExecRProgramDist C a base w₁ w₂ p tgt μ₁ T S_peak)
    (adv : RAdv (rRandBidirRegs r C a)) :
    haltedDataPMF (h ▸ hf) adv = haltedDataPMF hf adv := by
  subst h
  rfl

/-- **Soundness check (`not_fiberExecRProgramDist_halt`):** a trivial one-instruction `[.halt out]`
stub cannot satisfy `FiberExecRProgramDist` when `μ.support` contains a logical state distinct from
`rRandDecode r C a base w₁ w₂ tgt`. -/
theorem not_fiberExecRProgramDist_halt {B : Basis} {r C a base w₁ w₂ S_peak : ℕ}
    {out : Fin (rRandBidirRegs r C a)} {tgt : RData (rRandBidirRegs r C a)}
    {μ : PMF (RData r)} {T : ℝ≥0∞} {y : RData r} (hy : y ∈ μ.support)
    (hne : rRandDecode r C a base w₁ w₂ tgt ≠ y) :
    ¬FiberExecRProgramDist (B := B) C a base w₁ w₂ [.halt out] tgt μ T S_peak := by
  intro hfib
  have hsup : (⨆ t : ℕ, (evalRandDemonic (B := B) w₂ (fun _ _ _ => 0) [.halt out] t
      ⟨0, tgt⟩).toOuterMeasure (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y)) = 0 := by
    refine ENNReal.iSup_eq_zero.mpr fun t => ?_
    cases t with
    | zero =>
      simp only [evalRandDemonic, runRandResizable, ProbComp.eval_pure,
        PMF.toOuterMeasure_pure_apply, ite_eq_right_iff, one_ne_zero, imp_false]
      rintro ⟨_, _, h, _⟩
      cases h
    | succ =>
      rw [evalRandDemonic, runRandResizable_succ, stepRandResizable_halt (s := ⟨0, tgt⟩) rfl,
        pure_bind, runRandResizable_halted, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply]
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      rintro ⟨_, _, heq, hrel, _⟩
      cases heq
      exact hne (rDecode_eq hrel)
  exact (PMF.mem_support_iff _ _).mp hy ((hfib.2.2.2.2 (fun _ _ _ => 0) y).symm.trans hsup)

private theorem liftFiberInit {isExact : Bool} {α β : Type*} {r C a base w₁ w₂ S_peak : ℕ}
    {c : RCode (wordBasis isExact) r} {src : RData r} {tgt : RData (rRandBidirRegs r C a)}
    {μ_s : PMF α} {T : ℝ≥0∞} (proj : α → RData r)
    (mk : α → RData (rRandBidirRegs r C a) → β) (dec : β → α)
    (getData : β → RData (rRandBidirRegs r C a))
    (hdec : ∀ x d, proj x = rRandDecode r C a base w₁ w₂ d → dec (mk x d) = x)
    (hdata : ∀ x d, getData (mk x d) = d)
    (hproj : ∀ q, rRandDecode r C a base w₁ w₂ (getData q) = proj (dec q))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit : Fits w₂ (base + packedWords S_peak w₁ w₂)) (out : Fin (rRandBidirRegs r C a))
    (htb : tgt.Bounded w₂)
    (hrel : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ src
      (tgt.comap (rBidirMultiMap r (oversampleCap C a))))
    (hex : ExecRCodeDist w₁ c src (μ_s.map proj) T S_peak)
    (adv : RAdv (rRandBidirRegs r C a)) :
    ∃ ν : PMF β, ν.map dec = μ_s ∧
      ∃ hfib : FiberExecRProgramDist C a base w₁ w₂ ((compileRCodeRand isExact C a c).program out)
          tgt (ν.map (rRandDecode r C a base w₁ w₂ ∘ getData))
          ((rRandStepFactor C a w₁ w₂ (rMaxConstBits c) : ℝ≥0∞) * T +
            (rRandBodyOverhead r C a w₁ w₂ : ℝ≥0∞)) S_peak,
        ν.map getData = haltedDataPMF hfib adv ∧
        ∀ b ∈ ν.support, (getData b).Bounded w₂ ∧
          RMultiRel r (3 * oversampleCap C a) base w₁ w₂
            (rRandDecode r C a base w₁ w₂ (getData b))
            ((getData b).comap (rBidirMultiMap r (oversampleCap C a))) ∧
          ∀ addr < base, (getData b).mem addr = tgt.mem addr := by
  have hprog := compileRCodeRand_program (isExact := isExact) (C := C) (a := a) (base := base)
    (S_peak := S_peak) hw₂ hC hfit out hrel hex
  have hfib : FiberExecRProgramDist C a base w₁ w₂ ((compileRCodeRand isExact C a c).program out)
      tgt (μ_s.map proj)
      ((rRandStepFactor C a w₁ w₂ (rMaxConstBits c) : ℝ≥0∞) * T +
        (rRandBodyOverhead r C a w₁ w₂ : ℝ≥0∞)) S_peak :=
    ⟨hprog.1, hprog.2.1, hprog.2.2.1, hprog.2.2.2.1.trans (le_of_eq (by
      dsimp only [rRandStepFactor, rRandBodyOverhead]
      split_ifs <;> simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc])),
      hprog.2.2.2.2⟩
  obtain ⟨hdmap, hdsupp⟩ := haltedDataPMF_spec htb hfib adv
  let pb := pmfPullback μ_s (haltedDataPMF hfib adv) proj (rRandDecode r C a base w₁ w₂)
  let ν := pb.map fun q => mk q.1 q.2
  have hmd : ν.map dec = μ_s := by
    rw [PMF.map_comp, ← pmfPullback_map_fst μ_s (haltedDataPMF hfib adv) proj _ hdmap]
    exact map_congr_on_support pb _ _ fun q hq => hdec q.1 q.2 (pmfPullback_support hdmap hq).2.2
  have hmu_eq : ν.map (rRandDecode r C a base w₁ w₂ ∘ getData) = μ_s.map proj := by
    rw [congrArg (fun f => ν.map f) (funext hproj :
      (rRandDecode r C a base w₁ w₂ ∘ getData) = proj ∘ dec), ← PMF.map_comp, hmd]
  have hmdata : ν.map getData = haltedDataPMF hfib adv := by
    simpa only [ν, PMF.map_comp, Function.comp_def, hdata] using
      pmfPullback_map_snd μ_s (haltedDataPMF hfib adv) proj (rRandDecode r C a base w₁ w₂)
  refine ⟨ν, hmd, hmu_eq.symm ▸ hfib,
    hmdata.trans (haltedDataPMF_cast hmu_eq.symm hfib _).symm, fun b hb => ?_⟩
  supp_cases hb [ν] with ⟨q, hq, rfl⟩
  rw [hdata]
  exact hdsupp q.2 (pmfPullback_support hdmap hq).2.1

private theorem liftFiberStep {isExact : Bool} {α β γ δ O : Type*}
    {r_ds k_init C a base w₁ w₂ : ℕ} {P : SubroutineCode (wordBasis isExact) r_ds k_init}
    (encode : O → Fin r_ds → ℕ) (o : O) (out : Fin (rRandBidirRegs r_ds C a))
    (advOp : RData (rRandBidirRegs r_ds C a) → RAdv (rRandBidirRegs r_ds C a))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (getIn : α → RData (rRandBidirRegs r_ds C a)) (decIn : α → β)
    (getOut : γ → RData (rRandBidirRegs r_ds C a)) (proj : δ → RData r_ds)
    (mk : δ → RData (rRandBidirRegs r_ds C a) → γ) (decOut : γ → δ)
    (hdecOut : ∀ x d, proj x = rRandDecode r_ds C a base w₁ w₂ d → decOut (mk x d) = x)
    (hdataOut : ∀ x d, getOut (mk x d) = d)
    (hprojDec : ∀ q, rRandDecode r_ds C a base w₁ w₂ (getOut q) = proj (decOut q))
    (peak : α → ℕ) {ν_t : PMF α} {μ_s : β → PMF δ} {T_st : β → ℝ≥0∞}
    (hvalid : ∀ t ∈ ν_t.support,
      let tgt := getIn t
      tgt.Bounded w₂ ∧
      RMultiRel r_ds (3 * oversampleCap C a) base w₁ w₂ (rRandDecode r_ds C a base w₁ w₂ tgt)
        (tgt.comap (rBidirMultiMap r_ds (oversampleCap C a))) ∧
      (∀ i, P.input i = true → Fits w₁ (encode o i)) ∧
      Fits w₂ (base + packedWords (peak t) w₁ w₂) ∧
      ExecRCodeDist w₁ P.code (P.prepare encode o (rRandDecode r_ds C a base w₁ w₂ tgt))
        ((μ_s (decIn t)).map proj) (T_st (decIn t)) (peak t)) :
    let opProg := (compileRCodeRand isExact C a P.code).program out
    let F := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) : ℝ≥0∞)
    let ov := (rRandBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞)
    ∃ μ_t : α → PMF γ, ∀ t ∈ ν_t.support,
      let tgtIn := rPrepareMulti C a w₂ P.input encode o (getIn t)
      (μ_t t).map decOut = μ_s (decIn t) ∧
      ∃ hfib : FiberExecRProgramDist C a base w₁ w₂ opProg tgtIn
          ((μ_t t).map (rRandDecode r_ds C a base w₁ w₂ ∘ getOut))
          (F * T_st (decIn t) + ov) (peak t),
        (μ_t t).map getOut = haltedDataPMF hfib (advOp tgtIn) ∧
        ∀ q ∈ (μ_t t).support, (getOut q).Bounded w₂ ∧
          RMultiRel r_ds (3 * oversampleCap C a) base w₁ w₂
            (rRandDecode r_ds C a base w₁ w₂ (getOut q))
            ((getOut q).comap (rBidirMultiMap r_ds (oversampleCap C a))) ∧
          ∀ addr < base, (getOut q).mem addr = (getIn t).mem addr := by
  classical
  let hone (t) (ht : t ∈ ν_t.support) :=
    let ⟨htb, hrel, harg, hpf, hex⟩ := hvalid t ht
    let hprep := rPrepareMulti_rel P hw₂ hC htb hrel harg
    liftFiberInit proj mk decOut getOut hdecOut hdataOut hprojDec hw₂ hC hpf out hprep.1 hprep.2
      hex (advOp (rPrepareMulti C a w₂ P.input encode o (getIn t)))
  refine ⟨fun t => if ht : t ∈ ν_t.support then (hone t ht).choose
    else (μ_s (decIn t)).map fun q => mk q (getIn t), fun t ht => ?_⟩
  simpa only [ht, ↓reduceDIte, rPrepareMulti] using (hone t ht).choose_spec

private theorem tsum_affine_cons {α β : Type*} (ν_t : PMF α) (ν : PMF β) (dec : α → β)
    (hmap : ν_t.map dec = ν) (T_st : β → ℝ≥0∞) (F ov T_r : ℝ≥0∞) (len : ℕ) :
    (∑' t, ν_t t * (F * T_st (dec t) + ov)) + (F * T_r + (len : ℝ≥0∞) * ov) =
      F * ((∑' t, ν t * T_st t) + T_r) + ((len + 1 : ℕ) : ℝ≥0∞) * ov := by
  rw [tsum_mul_affine ν_t (fun t => T_st (dec t)) F ov, ← tsum_map_mul ν_t dec T_st, hmap,
    Nat.cast_succ, add_mul, one_mul, mul_add]
  ac_rfl

/-- Multi-operation adaptive-adversary flat-`RProgram` execution relation lifting
`Resizable.Randomized.StateTransitionImpl` modulo `rBidirHaltedFiber`. -/
inductive FiberStateSteps {B B_src : Basis} {r_ds k_init C a w₁ : ℕ} (base w₂ : ℕ)
    {P : SubroutineCode B_src r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Resizable.Randomized.StateTransitionImpl P D w₁ 0 params s₀)
    (opProg : RProgram B (rRandBidirRegs r_ds C a))
    (advOp : ℕ → RData (rRandBidirRegs r_ds C a) → RAdv (rRandBidirRegs r_ds C a)) :
    ℕ → List D.Op → PMF (CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a))) →
      PMF (CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a))) → ℝ≥0∞ →
      ℝ≥0∞ → Prop where
  | nil (idx : ℕ) (ν : PMF (CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a)))) :
      FiberStateSteps base w₂ cert opProg advOp idx [] ν ν 0 0
  | cons {idx : ℕ} {o : D.Op} {ops : List D.Op}
      {ν ν_final : PMF (CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a)))}
      {μ_step : CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a)) →
        PMF (CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a)))}
      {T_step : CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a)) → ℝ≥0∞}
      {T_rest C_rest : ℝ≥0∞} :
      (∀ t ∈ ν.support,
        let tgtIn := rPrepareMulti C a w₂ P.input cert.encode o t.data
        ∃ hfib : FiberExecRProgramDist C a base w₁ w₂ opProg tgtIn
            ((μ_step t).map (rRandDecode r_ds C a base w₁ w₂ ∘ CoupledState.data))
            (T_step t) (cert.peakSpaceBound t.state o),
          (μ_step t).map CoupledState.data = haltedDataPMF hfib (advOp idx tgtIn) ∧
          ∀ q ∈ (μ_step t).support, ∃ res : D.Result o,
            D.step t.state o q.state res ∧
            cert.decode o (rRandDecode r_ds C a base w₁ w₂ q.data).regs = some res ∧
            cert.rep q.seed q.state (rRandDecode r_ds C a base w₁ w₂ q.data) ∧
            ∀ addr < base, q.data.mem addr = t.data.mem addr) →
      FiberStateSteps base w₂ cert opProg advOp (idx + 1) ops (ν.bind μ_step) ν_final
        T_rest C_rest →
      FiberStateSteps base w₂ cert opProg advOp idx (o :: ops) ν ν_final
        ((∑' t, ν t * T_step t) + T_rest)
        ((∑' t, ν t * (cert.charge t.state o : ℝ≥0∞)) + C_rest)

/-- **Soundness check (`not_fiberStateSteps_halt`):** `[.halt out]` cannot satisfy
`FiberStateSteps` on `o :: ops` whenever some `t ∈ ν.support` has no valid post-outcome represented
by the prepared state `rPrepareMulti C a w₂ P.input cert.encode o t.data`. -/
theorem not_fiberStateSteps_halt {B B_src : Basis} {r_ds k_init C a w₁ base w₂ : ℕ}
    {P : SubroutineCode B_src r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Resizable.Randomized.StateTransitionImpl P D w₁ 0 params s₀)
    (out : Fin (rRandBidirRegs r_ds C a))
    {advOp : ℕ → RData (rRandBidirRegs r_ds C a) → RAdv (rRandBidirRegs r_ds C a)}
    {idx : ℕ} {o : D.Op} {ops : List D.Op}
    {ν ν_final : PMF (CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a)))}
    {T_ops C_ops : ℝ≥0∞}
    {t : CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a))} (ht : t ∈ ν.support)
    (hbad :
      let srcIn := rRandDecode r_ds C a base w₁ w₂
        (rPrepareMulti C a w₂ P.input cert.encode o t.data)
      ∀ θ' s' res, D.step t.state o s' res → ¬(cert.decode o srcIn.regs = some res ∧
        cert.rep θ' s' srcIn)) :
    ¬FiberStateSteps (B := B) base w₂ cert [.halt out] advOp idx (o :: ops) ν ν_final T_ops
      C_ops := by
  intro h
  cases h with
  | @cons _ _ _ _ _ μ_step _ _ _ hstep _ =>
    obtain ⟨hfib, _, hq_all⟩ := hstep t ht
    obtain ⟨q, hq⟩ := (μ_step t).support_nonempty
    obtain ⟨res, hst, hdec, hrep, _⟩ := hq_all q hq
    by_cases hdeq : rRandDecode r_ds C a base w₁ w₂
        (rPrepareMulti C a w₂ P.input cert.encode o t.data) =
        rRandDecode r_ds C a base w₁ w₂ q.data
    · exact hbad q.seed q.state res hst ⟨hdeq ▸ hdec, hdeq ▸ hrep⟩
    · exact not_fiberExecRProgramDist_halt
        ((PMF.mem_support_map_iff _ _ _).mpr ⟨q, hq, rfl⟩) hdeq hfib

/-- Every physical state reachable through `FiberStateSteps` preserves caller prefix memory on
`[0, base)`. -/
theorem FiberStateSteps.caller_mem {B B_src : Basis} {r_ds k_init C a w₁ base w₂ : ℕ}
    {P : SubroutineCode B_src r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    {cert : Resizable.Randomized.StateTransitionImpl P D w₁ 0 params s₀}
    {opProg : RProgram B (rRandBidirRegs r_ds C a)}
    {advOp : ℕ → RData (rRandBidirRegs r_ds C a) → RAdv (rRandBidirRegs r_ds C a)}
    {bg : ℕ → ℕ} {idx : ℕ} {ops : List D.Op}
    {ν₁ ν₂ : PMF (CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a)))}
    {T₁ C₁ : ℝ≥0∞} (h : FiberStateSteps base w₂ cert opProg advOp idx ops ν₁ ν₂ T₁ C₁)
    (h₀ : ∀ t ∈ ν₁.support, ∀ addr < base, t.data.mem addr = bg addr) :
    ∀ q ∈ ν₂.support, ∀ addr < base, q.data.mem addr = bg addr := by
  induction h with
  | nil _ _ => exact h₀
  | cons hs _ ih =>
    refine ih fun q hq => ?_
    supp_cases hq with ⟨t, ht, hqt⟩
    obtain ⟨_, _, hq'⟩ := hs t ht
    obtain ⟨_, _, _, _, hcm⟩ := hq' q hqt
    exact fun addr ha => (hcm addr ha).trans (h₀ t ht addr ha)

private theorem lift_fiberStateSteps {isExact : Bool} {r_ds k_init C a base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Resizable.Randomized.StateTransitionImpl P D w₁ 0 params s₀)
    (out : Fin (rRandBidirRegs r_ds C a))
    (advOp : ℕ → RData (rRandBidirRegs r_ds C a) → RAdv (rRandBidirRegs r_ds C a))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) {ops : List D.Op} (idx : ℕ)
    {ν_s ν_sf : PMF (CoupledState cert.Seed D.State (RData r_ds))} {T_s C_s : ℝ≥0∞}
    (hsteps : cert.ExecSteps ops ν_s ν_sf T_s C_s)
    {ν_t : PMF (CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a)))}
    (hmap : ν_t.map (fun t => ⟨t.seed, t.state, rRandDecode r_ds C a base w₁ w₂ t.data⟩) = ν_s)
    (hsupp : ∀ t ∈ ν_t.support, t.data.Bounded w₂ ∧
      RMultiRel r_ds (3 * oversampleCap C a) base w₁ w₂ (rRandDecode r_ds C a base w₁ w₂ t.data)
        (t.data.comap (rBidirMultiMap r_ds (oversampleCap C a))) ∧
      D.ValidOpSeq t.state ops ∧ PeakFitsOpSeq w₂ base
        (fun s o => packedWords (cert.peakSpaceBound s o) w₁ w₂) t.state ops) :
    let opProg := (compileRCodeRand isExact C a P.code).program out
    let F := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) : ℝ≥0∞)
    let ov := (rRandBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞)
    ∃ ν_tf, FiberStateSteps base w₂ cert opProg advOp idx ops ν_t ν_tf
        (F * T_s + (ops.length : ℝ≥0∞) * ov) C_s ∧
      ν_tf.map (fun t => ⟨t.seed, t.state, rRandDecode r_ds C a base w₁ w₂ t.data⟩) = ν_sf ∧
      ∀ q ∈ ν_tf.support, q.data.Bounded w₂ ∧
        RMultiRel r_ds (3 * oversampleCap C a) base w₁ w₂ (rRandDecode r_ds C a base w₁ w₂ q.data)
          (q.data.comap (rBidirMultiMap r_ds (oversampleCap C a))) := by
  let decCS (t : CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a))) :
      CoupledState cert.Seed D.State (RData r_ds) :=
    ⟨t.seed, t.state, rRandDecode r_ds C a base w₁ w₂ t.data⟩
  let F := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) : ℝ≥0∞)
  let ov := (rRandBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞)
  induction hsteps generalizing idx ν_t with
  | nil _ => exact ⟨ν_t, by simpa using FiberStateSteps.nil idx ν_t, hmap,
      fun q hq => ⟨(hsupp q hq).1, (hsupp q hq).2.1⟩⟩
  | @cons o os ν _ μ_s T_st T_r C_r hst _ ih =>
    have hts {t} (ht : t ∈ ν_t.support) : decCS t ∈ ν.support :=
      hmap ▸ (PMF.mem_support_map_iff ..).mpr ⟨t, ht, rfl⟩
    obtain ⟨μ_t, hμ⟩ := liftFiberStep cert.encode o out (advOp idx) hw₂ hC
      CoupledState.data decCS CoupledState.data CoupledState.data
      (fun x d => ⟨x.seed, x.state, d⟩) decCS
      (fun ⟨_, _, _⟩ _ h => by simpa [decCS] using h.symm) (fun _ _ => rfl) (fun _ => rfl)
      (fun t => cert.peakSpaceBound t.state o) (ν_t := ν_t) (μ_s := μ_s) (T_st := T_st)
      fun t ht => ⟨(hsupp t ht).1, (hsupp t ht).2.1, cert.arguments_fit o (hsupp t ht).2.2.1.1,
        (hsupp t ht).2.2.2.1, by
          simpa [Resizable.Randomized.StateTransitionImpl.prepare] using (hst _ (hts ht)).1⟩
    have hbind : (ν_t.bind μ_t).map decCS = ν.bind μ_s := by
      rw [← hmap, PMF.map_bind, PMF.bind_map]
      exact bind_congr_on_support ν_t _ _ fun t ht => (hμ t ht).1
    have hq_src {t q} (ht : t ∈ ν_t.support) (hq : q ∈ (μ_t t).support) :=
      (hst _ (hts ht)).2 (decCS q) ((hμ t ht).1 ▸ (PMF.mem_support_map_iff ..).mpr ⟨q, hq, rfl⟩)
    obtain ⟨ν_tf, hrest, hfmap, hfsupp⟩ := ih (idx + 1) hbind fun q hq => by
      supp_cases hq with ⟨t, ht, hqt⟩
      obtain ⟨_, hst_d, _⟩ := hq_src ht hqt
      have hqd := (hμ t ht).2.choose_spec.2 q hqt
      exact ⟨hqd.1, hqd.2.1, (hsupp t ht).2.2.1.2 _ _ hst_d, (hsupp t ht).2.2.2.2 _ _ hst_d⟩
    have hcons := FiberStateSteps.cons (T_step := fun t => F * T_st (decCS t) + ov) (fun t ht => by
      obtain ⟨_, hfib, hdm, hqd⟩ := hμ t ht
      refine ⟨hfib, hdm, fun q hq => ?_⟩
      obtain ⟨res, hst_d, hdec, hrep', _⟩ := hq_src ht hq
      exact ⟨res, hst_d, hdec, hrep', (hqd q hq).2.2⟩) hrest
    have hC_eq : (∑' t, ν_t t * (cert.charge t.state o : ℝ≥0∞)) + C_r =
        (∑' t, ν t * (cert.charge t.state o : ℝ≥0∞)) + C_r := by
      rw [← hmap, tsum_map_mul ν_t decCS fun u => (cert.charge u.state o : ℝ≥0∞)]
    exact ⟨ν_tf, tsum_affine_cons ν_t ν decCS hmap T_st F ov T_r os.length ▸ hC_eq ▸ hcons,
      hfmap, hfsupp⟩

/-- End-to-end adaptive-adversary flat-`RProgram` sequence lifting for
`Resizable.Randomized.StateTransitionImpl` (starting at `srcBase = 0`) modulo `rBidirHaltedFiber`
(`2 ≤ w₂`, `w₁ ≤ C * w₂`, with `Fits w₂ w₁` needed to satisfy `RMultiRel` on `tgt₀`), preserving
tight resting and peak frontiers `base + packedWords S w₁ w₂`, caller prefix `[0, base)`,
single-state seed-marginal bounds, separate initialization cost `T_init'` (inside `hfib₀`), and
operation-sequence expected amortized dilation. Source-width fit bounds `hfit₀_w₁` and `hpeak_w₁`
are guarded by `w₁ < w₂ →` (they follow from `hfit₀_w₂` and `hpeak_w₂` whenever `w₂ ≤ w₁`). Unlike
deterministic `adjustRStateTransition`, this legacy wrapper still produces a flat-`RProgram` fiber
lifting (via `compileRCodeRand_program`) without a compiled initialization prefix or single-word
lane packing/unpacking: callers pass a pre-encoded multi-limb `tgt₀` satisfying `RMultiRel`, inputs
enter each step via the uncharged overwrite `rPrepareMulti`, and outputs are decoded via the
uncharged map `rRandDecode`. Migrating onto direct `compileRCodeRand_execRCodeDist` for drop-in
compiled `StateTransitionImpl` records is tracked in `#13297` for the immediate follow-up PR. -/
theorem adjustRRandStateTransition_seq_program {isExact : Bool} {r_ds k_init C a base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Resizable.Randomized.StateTransitionImpl P D w₁ 0 params s₀)
    (out : Fin (rRandBidirRegs r_ds C a))
    (advInit : RAdv (rRandBidirRegs r_ds C a))
    (advOp : ℕ → RData (rRandBidirRegs r_ds C a) → RAdv (rRandBidirRegs r_ds C a))
    {src₀ : RData r_ds} {tgt₀ : RData (rRandBidirRegs r_ds C a)} (ops : List D.Op)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (htb₀ : tgt₀.Bounded w₂)
    (hrel₀ : RMultiRel r_ds (3 * oversampleCap C a) base w₁ w₂ src₀
      (tgt₀.comap (rBidirMultiMap r_ds (oversampleCap C a))))
    (hsfr₀ : src₀.frontier = 0) (hpar₀ : ∀ j, src₀.regs (P.initParams j) = params j)
    (hfit₀_w₁ : w₁ < w₂ → Fits w₁ (cert.spaceBound s₀))
    (hfit₀_w₂ : Fits w₂ (base + packedWords (cert.spaceBound s₀) w₁ w₂))
    (hv : D.ValidOpSeq s₀ ops)
    (hpeak_w₁ : w₁ < w₂ → PeakFitsOpSeq w₁ 0 cert.peakSpaceBound s₀ ops)
    (hpeak_w₂ : PeakFitsOpSeq w₂ base
      (fun s o => packedWords (cert.peakSpaceBound s o) w₁ w₂) s₀ ops) :
    let initProg := (compileRCodeRand isExact C a P.initCode).program out
    let opProg := (compileRCodeRand isExact C a P.code).program out
    let T_init' := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.initCode) : ℝ≥0∞) * cert.initTime +
      (rRandBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞)
    let F_op := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) : ℝ≥0∞)
    let ov_op := (rRandBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞)
    ∃ (ν₀ : PMF (cert.Seed × RData (rRandBidirRegs r_ds C a)))
      (ν_final : PMF (CoupledState cert.Seed D.State (RData (rRandBidirRegs r_ds C a))))
      (T_ops' C_ops : ℝ≥0∞)
      (hfib₀ : FiberExecRProgramDist C a base w₁ w₂ initProg tgt₀
        (ν₀.map (rRandDecode r_ds C a base w₁ w₂ ∘ Prod.snd)) T_init' (cert.spaceBound s₀)),
      ν₀.map Prod.snd = haltedDataPMF hfib₀ advInit ∧
      (∀ p ∈ ν₀.support, p.2.Bounded w₂ ∧
        cert.rep p.1 s₀ (rRandDecode r_ds C a base w₁ w₂ p.2) ∧
        base ≤ p.2.frontier ∧ p.2.frontier ≤ base + packedWords (cert.spaceBound s₀) w₁ w₂ ∧
        ∀ addr < base, p.2.mem addr = tgt₀.mem addr) ∧
      FiberStateSteps base w₂ cert opProg advOp 0 ops (ν₀.map fun p => ⟨p.1, s₀, p.2⟩) ν_final
        T_ops' C_ops ∧
      (∀ s_fin, (∀ q ∈ ν_final.support, q.state = s_fin) →
        ∀ θ, (ν_final.map CoupledState.seed) θ ≤ cert.seedSlack * cert.seedLaw s_fin θ) ∧
      (∀ q ∈ ν_final.support, q.data.Bounded w₂ ∧
        cert.rep q.seed q.state (rRandDecode r_ds C a base w₁ w₂ q.data) ∧
        base ≤ q.data.frontier ∧
        q.data.frontier ≤ base + packedWords (cert.spaceBound q.state) w₁ w₂ ∧
        ∀ addr < base, q.data.mem addr = tgt₀.mem addr) ∧
      T_ops' +
          F_op * ∑' q, ν_final q * (cert.potential q.seed (rRandDecode r_ds C a base w₁ w₂ q.data) :
            ℝ≥0∞) ≤
        F_op * ((cert.initPotential : ℝ≥0∞) + C_ops) + (ops.length : ℝ≥0∞) * ov_op := by
  have hpeak' := (lt_or_ge w₁ w₂).elim hpeak_w₁ fun hge => peakFitsOpSeq_of_packed hw₂ hge hpeak_w₂
  obtain ⟨ν₀_s, he_init, hseed₀_s, hsupp₀_all⟩ := cert.init_exec hrel₀.src_bounded hsfr₀ hpar₀
    (by simpa using fits_src_of_packed_guard (by omega) hfit₀_w₂ hfit₀_w₁)
  obtain ⟨_, ν_sf, T_ops, C_ops, hsteps, hseed, hrep_f, hamort⟩ :=
    SeedCoupled.steps_expected_amortized_of_single (.stateConditional cert.seedLaw cert.seedSlack)
      cert.rep cert.potential cert.ExecSteps cert.singleState ops ν₀_s hseed₀_s
      (fun p hp => (hsupp₀_all p hp).1) fun ν_rel hs₀ hseed_r hrep_r hsingle_r =>
        cert.steps_expected_amortized ops ν_rel (fun t ht => (hs₀ t ht).symm ▸ hv)
          (fun t ht => (hs₀ t ht).symm ▸ hpeak') hseed_r hrep_r hsingle_r
  obtain ⟨ν₀, hν₀_fst, hfib₀, hν₀_snd, hν₀_raw⟩ := liftFiberInit
    (proj := (Prod.snd : cert.Seed × RData r_ds → RData r_ds))
    (fun p d => (p.1, d)) (fun p => (p.1, rRandDecode r_ds C a base w₁ w₂ p.2)) Prod.snd
    (fun ⟨_, _⟩ _ h => Prod.ext rfl h.symm) (fun _ _ => rfl) (fun _ => rfl)
    hw₂ hC hfit₀_w₂ out htb₀ hrel₀ (by simpa using he_init) advInit
  obtain ⟨ν_final, hsteps_t, hfmap, hfsupp⟩ := lift_fiberStateSteps cert out advOp hw₂ hC 0 hsteps
    (show (ν₀.map (CoupledState.lift s₀)).map
      (fun t => (⟨t.seed, t.state, rRandDecode r_ds C a base w₁ w₂ t.data⟩ : CoupledState _ _ _)) =
      ν₀_s.map (CoupledState.lift s₀) from
      (PMF.map_comp ..).trans ((PMF.map_comp _ ν₀ (CoupledState.lift s₀)).symm.trans
        (congrArg _ hν₀_fst)))
    fun _ ht => by
      supp_cases ht with ⟨p, hp, rfl⟩
      exact ⟨(hν₀_raw p hp).1, (hν₀_raw p hp).2.1, hv, hpeak_w₂⟩
  have hcaller_f := hsteps_t.caller_mem fun _ ht => by
    supp_cases ht with ⟨p, hp, rfl⟩
    exact (hν₀_raw p hp).2.2
  have mkInv {θ s d} (hb : d.Bounded w₂)
      (hr : RMultiRel r_ds (3 * oversampleCap C a) base w₁ w₂ (rRandDecode r_ds C a base w₁ w₂ d)
        (d.comap (rBidirMultiMap r_ds (oversampleCap C a))))
      (hrep : cert.rep θ s (rRandDecode r_ds C a base w₁ w₂ d))
      (hm : ∀ addr < base, d.mem addr = tgt₀.mem addr) :=
    let hfb := packed_frontier_bounds (S := cert.spaceBound s) hr
      (by simpa using (cert.frontier_le hrep).2.1)
    And.intro hb (And.intro hrep (And.intro hfb.1 (And.intro hfb.2 hm)))
  refine ⟨ν₀, ν_final, _, C_ops, hfib₀, hν₀_snd, fun p hp => ?_, hsteps_t,
    fun s_fin hsf θ => ?_, fun q hq => ?_, ?_⟩
  · exact mkInv (hν₀_raw p hp).1 (hν₀_raw p hp).2.1
      (hsupp₀_all _ (hν₀_fst ▸ (PMF.mem_support_map_iff ..).mpr ⟨p, hp, rfl⟩)).1 (hν₀_raw p hp).2.2
  · have hsf' := hseed s_fin (fun _ hq =>
      ((PMF.mem_support_map_iff ..).mp (hfmap ▸ hq)).elim fun t ⟨ht, h⟩ => h ▸ hsf t ht) θ
    rwa [← hfmap, PMF.map_comp] at hsf'
  · exact mkInv (hfsupp q hq).1 (hfsupp q hq).2
      (hrep_f _ (hfmap ▸ (PMF.mem_support_map_iff ..).mpr ⟨q, hq, rfl⟩)) (hcaller_f q hq)
  · have hpot_eq : (∑' q, ν_final q *
        (cert.potential q.seed (rRandDecode r_ds C a base w₁ w₂ q.data) : ℝ≥0∞)) =
        ∑' q, ν_sf q * (cert.potential q.seed q.data : ℝ≥0∞) :=
      (tsum_map_mul ν_final _ (fun u : CoupledState _ _ _ =>
        (cert.potential u.seed u.data : ℝ≥0∞))).symm.trans (by rw [hfmap])
    have hinit_pot := tsum_mul_le_of_support ν₀_s fun p hp =>
      Nat.cast_le.mpr (hsupp₀_all p hp).2.1
    rw [hpot_eq, add_right_comm, ← mul_add]
    exact add_le_add_left (mul_le_mul_right ((hamort.trans (add_le_add_right hinit_pot _)).trans_eq
      (add_comm _ _)) _) _

/-- Multi-operation adaptive-adversary flat-`RProgram` execution relation lifting
`Resizable.Randomized.ObliviousSequenceImpl` modulo `rBidirHaltedFiber`, specializing
`SeedCoupled.PrefixExecSteps` with step index `prefOps.length`. -/
abbrev FiberOblivSteps {B B_src : Basis} {r_ds k_init C a : ℕ} (base w₁ w₂ : ℕ)
    (P : SubroutineCode B_src r_ds k_init)
    (S : DataStructure.ObliviousSequenceSpec.{u, v})
    (Latent : Type z) (spaceBound : List S.Op → ℕ) (peakSpaceBound : List S.Op → S.Op → ℕ)
    (encode : S.Op → Fin r_ds → ℕ)
    (decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o))
    (opProg : RProgram B (rRandBidirRegs r_ds C a))
    (advOp : ℕ → RData (rRandBidirRegs r_ds C a) → RAdv (rRandBidirRegs r_ds C a)) :
    List S.Op → List S.Op →
      PMF (SeqOutcome Latent S.Result (RData (rRandBidirRegs r_ds C a))) →
      PMF (SeqOutcome Latent S.Result (RData (rRandBidirRegs r_ds C a))) → ℝ≥0∞ → Prop :=
  SeedCoupled.PrefixExecSteps fun prefOps o x μ T =>
    let tgtIn := rPrepareMulti C a w₂ P.input encode o x
    ∃ hfib : FiberExecRProgramDist C a base w₁ w₂ opProg tgtIn
        (μ.map (rRandDecode r_ds C a base w₁ w₂ ∘ StepOutcome.data))
        T (peakSpaceBound prefOps o),
      μ.map StepOutcome.data = haltedDataPMF hfib (advOp prefOps.length tgtIn) ∧
      ∀ q ∈ μ.support, q.data.Bounded w₂ ∧
        base ≤ q.data.frontier ∧
        q.data.frontier ≤ base + packedWords (spaceBound (prefOps ++ [o])) w₁ w₂ ∧
        decode o (rRandDecode r_ds C a base w₁ w₂ q.data).regs = some q.result ∧
        ∀ addr < base, q.data.mem addr = x.mem addr

/-- **Soundness check (`not_fiberOblivSteps_halt`):** `[.halt out]` cannot satisfy
`FiberOblivSteps` on `o :: ops` whenever some `t ∈ ν.support` has no decoded observation from the
prepared state `rPrepareMulti C a w₂ P.input encode o t.data`. -/
theorem not_fiberOblivSteps_halt {B B_src : Basis} {r_ds k_init C a : ℕ} {base w₁ w₂ : ℕ}
    {P : SubroutineCode B_src r_ds k_init} {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {spaceBound : List S.Op → ℕ} {peakSpaceBound : List S.Op → S.Op → ℕ}
    {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    (out : Fin (rRandBidirRegs r_ds C a))
    {advOp : ℕ → RData (rRandBidirRegs r_ds C a) → RAdv (rRandBidirRegs r_ds C a)}
    {prefOps : List S.Op} {o : S.Op} {ops : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (RData (rRandBidirRegs r_ds C a)))}
    {T_ops : ℝ≥0∞}
    {t : SeqOutcome Latent S.Result (RData (rRandBidirRegs r_ds C a))} (ht : t ∈ ν.support)
    (hbad :
      let srcIn := rRandDecode r_ds C a base w₁ w₂
        (rPrepareMulti C a w₂ P.input encode o t.data)
      ∀ res, decode o srcIn.regs = some res → False) :
    ¬FiberOblivSteps (B := B) base w₁ w₂ P S Latent spaceBound peakSpaceBound encode decode
      [.halt out] advOp prefOps (o :: ops) ν ν_final T_ops := by
  intro h
  cases h with
  | @cons _ _ _ _ _ μ_step _ _ hstep _ =>
    obtain ⟨hfib, _, hq_all⟩ := hstep t ht
    obtain ⟨q, hq⟩ := (μ_step t).support_nonempty
    obtain ⟨_, _, _, hdec, _⟩ := hq_all q hq
    by_cases hdeq : rRandDecode r_ds C a base w₁ w₂
        (rPrepareMulti C a w₂ P.input encode o t.data) =
        rRandDecode r_ds C a base w₁ w₂ q.data
    · exact hbad q.result (hdeq ▸ hdec)
    · exact not_fiberExecRProgramDist_halt
        ((PMF.mem_support_map_iff _ _ _).mpr ⟨q, hq, rfl⟩) hdeq hfib

private theorem lift_fiberOblivSteps {isExact : Bool} {r_ds k_init C a base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}} {Latent : Type z}
    {spaceBound : List S.Op → ℕ} {peakSpaceBound : List S.Op → S.Op → ℕ}
    {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    (out : Fin (rRandBidirRegs r_ds C a))
    (advOp : ℕ → RData (rRandBidirRegs r_ds C a) → RAdv (rRandBidirRegs r_ds C a))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) {prefOps remOps : List S.Op}
    {ν_s ν_sf : PMF (SeqOutcome Latent S.Result (RData r_ds))} {T_s : ℝ≥0∞}
    (hsteps : Resizable.Randomized.ExecSteps P S Latent w₁ 0 spaceBound peakSpaceBound encode
      decode prefOps remOps ν_s ν_sf T_s)
    {ν_t : PMF (SeqOutcome Latent S.Result (RData (rRandBidirRegs r_ds C a)))}
    (hmap : ν_t.map (fun t => ⟨t.latent, rRandDecode r_ds C a base w₁ w₂ t.data, t.transcript⟩) =
      ν_s)
    (hsupp : ∀ t ∈ ν_t.support, t.data.Bounded w₂ ∧
      RMultiRel r_ds (3 * oversampleCap C a) base w₁ w₂ (rRandDecode r_ds C a base w₁ w₂ t.data)
        (t.data.comap (rBidirMultiMap r_ds (oversampleCap C a))))
    (hpeak_w₂ : Resizable.Randomized.ObliviousPeakFits w₂ base
      (fun ps o => packedWords (peakSpaceBound ps o) w₁ w₂) prefOps remOps) :
    let opProg := (compileRCodeRand isExact C a P.code).program out
    let F := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) : ℝ≥0∞)
    let ov := (rRandBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞)
    ∃ ν_tf, FiberOblivSteps base w₁ w₂ P S Latent spaceBound peakSpaceBound encode decode opProg
        advOp prefOps remOps ν_t ν_tf (F * T_s + (remOps.length : ℝ≥0∞) * ov) ∧
      ν_tf.map (fun t => ⟨t.latent, rRandDecode r_ds C a base w₁ w₂ t.data, t.transcript⟩) = ν_sf ∧
      ∀ q ∈ ν_tf.support, q.data.Bounded w₂ ∧
        RMultiRel r_ds (3 * oversampleCap C a) base w₁ w₂ (rRandDecode r_ds C a base w₁ w₂ q.data)
          (q.data.comap (rBidirMultiMap r_ds (oversampleCap C a))) := by
  let decSO (t : SeqOutcome Latent S.Result (RData (rRandBidirRegs r_ds C a))) :
      SeqOutcome Latent S.Result (RData r_ds) :=
    ⟨t.latent, rRandDecode r_ds C a base w₁ w₂ t.data, t.transcript⟩
  let F := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) : ℝ≥0∞)
  let ov := (rRandBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞)
  induction hsteps generalizing ν_t with
  | nil pref _ => exact ⟨ν_t, by simpa using SeedCoupled.PrefixExecSteps.nil pref ν_t, hmap, hsupp⟩
  | @cons pref o os ν _ μ_s T_st T_r hst _ ih =>
    let decSt (q : StepOutcome Latent (S.Result o) (RData (rRandBidirRegs r_ds C a))) :
        StepOutcome Latent (S.Result o) (RData r_ds) :=
      ⟨q.latent, rRandDecode r_ds C a base w₁ w₂ q.data, q.result⟩
    have hts {t} (ht : t ∈ ν_t.support) : decSO t ∈ ν.support :=
      hmap ▸ (PMF.mem_support_map_iff ..).mpr ⟨t, ht, rfl⟩
    obtain ⟨μ_t, hμ⟩ := liftFiberStep encode o out (advOp pref.length) hw₂ hC
      SeqOutcome.data decSO StepOutcome.data StepOutcome.data
      (fun x d => ⟨x.latent, d, x.result⟩) decSt
      (fun ⟨_, _, _⟩ _ h => by simpa [decSt] using h.symm) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ => peakSpaceBound pref o) (ν_t := ν_t) (μ_s := μ_s) (T_st := T_st)
      fun t ht => ⟨(hsupp t ht).1, (hsupp t ht).2, (hst _ (hts ht)).2.1, hpeak_w₂.1,
        by simpa using (hst _ (hts ht)).2.2.2.1⟩
    have hbind : (ν_t.bind fun t => (μ_t t).map (t.appendStep o)).map decSO =
        ν.bind fun t => (μ_s t).map (t.appendStep o) := by
      rw [← hmap, PMF.map_bind, PMF.bind_map]
      exact bind_congr_on_support ν_t _ _ fun t ht => by
        dsimp only [Function.comp_apply]
        rw [← (hμ t ht).1, PMF.map_comp, PMF.map_comp]
        rfl
    obtain ⟨ν_tf, hrest, hfmap, hfsupp⟩ := ih hbind (fun q hq => by
      supp_cases hq with ⟨t, ht, ⟨s, hs, rfl⟩⟩
      exact ⟨((hμ t ht).2.choose_spec.2 s hs).1, ((hμ t ht).2.choose_spec.2 s hs).2.1⟩) hpeak_w₂.2
    have hcons : FiberOblivSteps base w₁ w₂ P S Latent spaceBound peakSpaceBound encode decode _
        advOp pref (o :: os) ν_t ν_tf
        ((∑' t, ν_t t * (F * T_st (decSO t) + ov)) + (F * T_r + (os.length : ℝ≥0∞) * ov)) :=
      SeedCoupled.PrefixExecSteps.cons (fun t ht => by
        obtain ⟨hmd, hfib, hdm, hqd⟩ := hμ t ht
        refine ⟨hfib, hdm, fun q hq => ?_⟩
        obtain ⟨_, ⟨_, hfr, _⟩, hdec, _⟩ := (hst _ (hts ht)).2.2.2.2 (decSt q)
          (hmd ▸ (PMF.mem_support_map_iff ..).mpr ⟨q, hq, rfl⟩)
        obtain ⟨hqb, hqr, hcm⟩ := hqd q hq
        have hfb := packed_frontier_bounds (S := spaceBound (pref ++ [o])) hqr (by simpa using hfr)
        exact ⟨hqb, hfb.1, hfb.2, hdec, hcm⟩) hrest
    exact ⟨ν_tf, tsum_affine_cons ν_t ν decSO hmap T_st F ov T_r os.length ▸ hcons, hfmap, hfsupp⟩

/-- End-to-end adaptive-adversary flat-`RProgram` sequence lifting for
`Resizable.Randomized.ObliviousSequenceImpl` (starting at `srcBase = 0`) modulo `rBidirHaltedFiber`
(`2 ≤ w₂`, `w₁ ≤ C * w₂`, with `Fits w₂ w₁` needed to satisfy `RMultiRel` on `tgt₀`), preserving
`S.Contract ops` verbatim alongside tight resting/peak frontiers `base + packedWords S w₁ w₂` (both
post-initialization and post-sequence), caller prefix `[0, base)`, separate initialization cost
`T_init'` (inside `hfib₀`), and operation-sequence expected step dilation. Source-width fit bounds
`hfit₀_w₁` and `hpeak_w₁` are guarded by `w₁ < w₂ →` (they follow from `hfit₀_w₂` and `hpeak_w₂`
whenever `w₂ ≤ w₁`). Unlike deterministic `adjustRStateTransition`, this produces a flat-`RProgram`
fiber lifting (via `compileRCodeRand_program`) without a compiled initialization prefix or
single-word lane packing/unpacking: callers pass a pre-encoded multi-limb `tgt₀` satisfying
`RMultiRel`, inputs enter each step via the uncharged overwrite `rPrepareMulti`, and outputs are
decoded via the uncharged map `rRandDecode`. Migrating onto direct `compileRCodeRand_execRCodeDist`
for drop-in compiled `ObliviousSequenceImpl` records is tracked in `#13297` for the immediate
follow-up PR. -/
theorem adjustRObliviousSequence_seq_program {isExact : Bool} {r_ds k_init C a base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}} {params : Fin k_init → ℕ}
    (cert : Resizable.Randomized.ObliviousSequenceImpl.{u, v, z} P S w₁ 0 params)
    (out : Fin (rRandBidirRegs r_ds C a))
    (advInit : RAdv (rRandBidirRegs r_ds C a))
    (advOp : ℕ → RData (rRandBidirRegs r_ds C a) → RAdv (rRandBidirRegs r_ds C a))
    {src₀ : RData r_ds} {tgt₀ : RData (rRandBidirRegs r_ds C a)} (ops : List S.Op)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (htb₀ : tgt₀.Bounded w₂)
    (hrel₀ : RMultiRel r_ds (3 * oversampleCap C a) base w₁ w₂ src₀
      (tgt₀.comap (rBidirMultiMap r_ds (oversampleCap C a))))
    (hsfr₀ : src₀.frontier = 0) (hpar₀ : ∀ j, src₀.regs (P.initParams j) = params j)
    (hfit₀_w₁ : w₁ < w₂ → Fits w₁ (cert.spaceBound []))
    (hfit₀_w₂ : Fits w₂ (base + packedWords (cert.spaceBound []) w₁ w₂))
    (hv : S.ValidOpSeq ops)
    (hpeak_w₁ : w₁ < w₂ → Resizable.Randomized.ObliviousPeakFits w₁ 0 cert.peakSpaceBound [] ops)
    (hpeak_w₂ : Resizable.Randomized.ObliviousPeakFits w₂ base
      (fun ps o => packedWords (cert.peakSpaceBound ps o) w₁ w₂) [] ops) :
    let initProg := (compileRCodeRand isExact C a P.initCode).program out
    let opProg := (compileRCodeRand isExact C a P.code).program out
    let T_init' := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.initCode) : ℝ≥0∞) * cert.initTime +
      (rRandBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞)
    let F_op := (rRandStepFactor C a w₁ w₂ (rMaxConstBits P.code) : ℝ≥0∞)
    let ov_op := (rRandBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞)
    ∃ (ν₀ : PMF (LatentState cert.Latent (RData (rRandBidirRegs r_ds C a))))
      (ν_final : PMF (SeqOutcome cert.Latent S.Result (RData (rRandBidirRegs r_ds C a))))
      (T_ops' : ℝ≥0∞)
      (hfib₀ : FiberExecRProgramDist C a base w₁ w₂ initProg tgt₀
        (ν₀.map (rRandDecode r_ds C a base w₁ w₂ ∘ LatentState.data)) T_init'
        (cert.spaceBound [])),
      ν₀.map LatentState.data = haltedDataPMF hfib₀ advInit ∧
      (∀ t ∈ ν₀.support, t.data.Bounded w₂ ∧
        base ≤ t.data.frontier ∧
        t.data.frontier ≤ base + packedWords (cert.spaceBound []) w₁ w₂ ∧
        ∀ addr < base, t.data.mem addr = tgt₀.mem addr) ∧
      FiberOblivSteps base w₁ w₂ P S cert.Latent cert.spaceBound cert.peakSpaceBound cert.encode
        cert.decode opProg advOp [] ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops' ∧
      (∀ t ∈ ν_final.support, t.data.Bounded w₂ ∧
        base ≤ t.data.frontier ∧
        t.data.frontier ≤ base + packedWords (cert.spaceBound ops) w₁ w₂ ∧
        ∀ addr < base, t.data.mem addr = tgt₀.mem addr) ∧
      S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
      T_ops' ≤
        F_op * ((cert.initPotential : ℝ≥0∞) + (cert.totalCharge ops : ℝ≥0∞)) +
          (ops.length : ℝ≥0∞) * ov_op := by
  have hfit₀' := fits_src_of_packed_guard (by omega) hfit₀_w₂ hfit₀_w₁
  have hpeak' := (lt_or_ge w₁ w₂).elim hpeak_w₁ fun hge =>
    obliviousPeakFits_of_packed hw₂ hge hpeak_w₂
  obtain ⟨ν₀_s, he_init, hinv₀, _⟩ := cert.init_exec hrel₀.src_bounded hsfr₀ hpar₀
    (by simpa using hfit₀')
  obtain ⟨ν_sf, T_ops, hsteps, hcontract, hcost⟩ := cert.steps_exec ops ν₀_s hv hpeak' hinv₀
  obtain ⟨ν₀, hν₀_fst, hfib₀, hν₀_snd, hν₀_supp⟩ := liftFiberInit LatentState.data
    (fun p d => (⟨p.latent, d⟩ : LatentState cert.Latent _))
    (fun t => (⟨t.latent, rRandDecode r_ds C a base w₁ w₂ t.data⟩ : LatentState cert.Latent _))
    LatentState.data (fun ⟨_, _⟩ _ h => by simpa using h.symm) (fun _ _ => rfl) (fun _ => rfl)
    hw₂ hC hfit₀_w₂ out htb₀ hrel₀ (by simpa using he_init) advInit
  have hso_map : (ν₀.map SeqOutcome.ofLatentState).map
      (fun t => (⟨t.latent, rRandDecode r_ds C a base w₁ w₂ t.data, t.transcript⟩ :
        SeqOutcome cert.Latent S.Result (RData r_ds))) = ν₀_s.map SeqOutcome.ofLatentState := by
    rw [← hν₀_fst, PMF.map_comp, PMF.map_comp]
    rfl
  obtain ⟨ν_final, hsteps_t, hfmap, hfsupp⟩ := lift_fiberOblivSteps out advOp hw₂ hC hsteps
    hso_map (fun t ht => by
      supp_cases ht with ⟨u, hu, rfl⟩
      exact ⟨(hν₀_supp u hu).1, (hν₀_supp u hu).2.1⟩) hpeak_w₂
  have hfr_src := hsteps.frontier_le fun t ht => by
    supp_cases ht with ⟨u, hu, rfl⟩
    exact cert.frontier_le hinv₀ u hu
  have hcaller_f := hsteps_t.preserve (fun _ d => ∀ addr < base, d.mem addr = tgt₀.mem addr)
    (fun h₀ ⟨_, _, hq'⟩ q hq addr ha => (hq' q hq).2.2.2.2 addr ha |>.trans (h₀ addr ha))
    fun t ht => by
      supp_cases ht with ⟨u, hu, rfl⟩
      exact (hν₀_supp u hu).2.2
  have htr : ν_final.map SeqOutcome.transcript = ν_sf.map SeqOutcome.transcript := by
    rw [← hfmap, PMF.map_comp]
    rfl
  refine ⟨ν₀, ν_final, _, hfib₀, hν₀_snd, fun t ht => ?_, hsteps_t, fun t ht => ?_,
    htr ▸ hcontract, ?_⟩
  · obtain ⟨hb, hr, hm⟩ := hν₀_supp t ht
    have hfr := (cert.frontier_le hinv₀ _
      (hν₀_fst ▸ (PMF.mem_support_map_iff ..).mpr ⟨t, ht, rfl⟩)).2.1
    have hfb := packed_frontier_bounds (S := cert.spaceBound []) hr (by simpa using hfr)
    exact ⟨hb, hfb.1, hfb.2, hm⟩
  · obtain ⟨hb, hr⟩ := hfsupp t ht
    have hfr := (hfr_src _ (hfmap ▸ (PMF.mem_support_map_iff ..).mpr ⟨t, ht, rfl⟩)).2.1
    have hfb := packed_frontier_bounds (S := cert.spaceBound ops) hr (by simpa using hfr)
    exact ⟨hb, hfb.1, hfb.2, hcaller_f t ht⟩
  · gcongr
    simpa [Resizable.Randomized.ObliviousSequenceImpl.totalCharge] using hcost

end Cslib.DataStructure.WordRAM.Resizable.WordSize

end
