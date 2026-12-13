/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Resizable.Randomized
public import CslibFrontier.Computability.WordRAM.WordSize.Randomized.MultiRand
public import CslibFrontier.Computability.WordRAM.WordSize.Standalone
import CslibFrontier.Computability.WordRAM.Resizable.RandomizedRename
import Mathlib.Tactic.Linarith

/-!
# Multi-limb distributional resizable lifting (`rMulti_execRCodeDist`)

Shrinking-path (`w₂ < w₁ ≤ C * w₂`) direct `ExecRCodeDist` lifting for scratch-clearing compiled
resizable `RCode` programs, including `of_demonicExec` (with `.grow` and `.shrink`), `.rand` via
`rMultiRand`, `.loopUntil`, and unbounded `.loop_geometric`.

## Main definitions

* `Cslib.WordRAM.WordSize.rRandMultiStepFactor`: per-step shrinking-path expected dilation bound.
* `Cslib.WordRAM.WordSize.rMultiRand`: multi-limb uniform sampler followed by scratch clearing.

## Main results

* `Cslib.WordRAM.WordSize.rMulti_execRCodeDist`: shrinking-path `ExecRCodeDist` lifting onto
  canonical scratch-cleared `rMultiEncode` states.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix)
open Cslib.WordRAM.Resizable
open scoped ENNReal

/-- Per-source-step expected instruction dilation on the resizable multi-limb path, accounting for
trailing scratch and flag clearing (`7 * (3 * oversampleCap C a) + 16` steps). -/
@[expose] def rRandMultiStepFactor (C a maxBits : ℕ) : ℕ :=
  randMultiStepFactor C a maxBits + (7 * (3 * oversampleCap C a) + 16)

/-- Multi-limb resizable uniform sampler embedding `multiRandCode C a d s` and zeroing all flag and
working scratch registers afterward. -/
@[expose] def rMultiRand {r : ℕ} (C a : ℕ) (d s : Fin r) :
    RCode .exact (rMultiRegs r (3 * oversampleCap C a)) :=
  .seq ((RCode.ofCode (multiRandCode C a d s)).rename (Fin.castAdd 1))
    (clearRMultiAll r (3 * oversampleCap C a))

private abbrev rMultiEncodeSynced (r d base w₁ w₂ : ℕ) (bgMem : ℕ → ℕ) (cond : Cond r)
    (src : RData r) : RData (rMultiRegs r d) :=
  rMultiEncodeWith r d base w₁ w₂ bgMem (if cond.Holds src.toData then 1 else 0) 1 src

private theorem rMultiEncodeWith_injOn (r d base w₁ w₂ : ℕ) (hw₂ : 0 < w₂)
    (hcap : w₁ ≤ d * (w₂ / 2)) (bgMem : ℕ → ℕ) (cFn oFn : RData r → ℕ) :
    Set.InjOn (fun s => rMultiEncodeWith r d base w₁ w₂ bgMem (cFn s) (oFn s) s)
      {s | s.Bounded w₁} := by
  intro s₁ hs₁ s₂ hs₂ heq
  have hfr : s₁.frontier = s₂.frontier := by
    simpa only [rMultiEncodeWith_size] using congrArg (fun u => u.regs (rMultiSizeReg r d)) heq
  obtain ⟨hp₁, _, _, _⟩ :=
    packedRMem_spec (base := base) (bgMem := bgMem) hw₂ fun i _ => hs₁.mem_fits i
  obtain ⟨hp₂, _, _, _⟩ :=
    packedRMem_spec (base := base) (bgMem := bgMem) hw₂ fun i _ => hs₂.mem_fits i
  have hmem : packedRMem base w₁ w₂ bgMem s₁ = packedRMem base w₁ w₂ bgMem s₂ :=
    congrArg RData.mem heq
  have hcap2 := two_pow_le_radix_pow hcap
  ext i
  · have hdig (k : Fin d) : (s₁.regs i / radix w₂ ^ k.val) % radix w₂ =
        (s₂.regs i / radix w₂ ^ k.val) % radix w₂ := by
      have hlt : i.val * d + k.val < r * d := multiLimb_lt r d i k
      have ⟨hdiv, hmod⟩ := multiLimb_div_mod r d i k
      have h := congrArg (fun u => u.regs (Fin.castAdd 1 (multiLimb r d i k))) heq
      dsimp only [rMultiEncodeWith, multiEncodeRegs, multiLimb, Fin.val_castAdd] at h
      simp only [show i.val * d + k.val ≠ r * d + 2 by omega,
        show i.val * d + k.val ≠ r * d + 3 by omega,
        show i.val * d + k.val ≠ multiRegs r d by dsimp [multiRegs]; omega,
        hlt, hdiv, hmod, ↓reduceIte, ↓reduceDIte] at h
      exact h
    obtain ⟨c₁, hc₁, hv₁⟩ := Nat.exists_ofDigits_ofFn (lt_of_lt_of_le (hs₁.regs_fits i) hcap2)
    obtain ⟨c₂, hc₂, hv₂⟩ := Nat.exists_ofDigits_ofFn (lt_of_lt_of_le (hs₂.regs_fits i) hcap2)
    rw [← hv₁, ← hv₂]
    refine congrArg (Nat.ofDigits (radix w₂)) (congrArg List.ofFn (funext fun k => ?_))
    rw [← Nat.ofDigits_ofFn_div_mod c₁ hc₁ k, ← Nat.ofDigits_ofFn_div_mod c₂ hc₂ k, hv₁, hv₂]
    exact hdig k
  · by_cases hi : i < s₁.frontier
    · exact (hp₁.read_eq i hi).symm.trans (by rw [hmem]; exact hp₂.read_eq i (hfr ▸ hi))
    · exact (hs₁.zero_above (Nat.not_lt.mp hi)).trans
        (hs₂.zero_above (hfr ▸ Nat.not_lt.mp hi)).symm
  · exact hfr

private theorem rMultiEncode_workZero (r d base w₁ w₂ cVal oVal : ℕ) (bgMem : ℕ → ℕ)
    (src : RData r) : RMultiWorkZero r d (rMultiEncodeWith r d base w₁ w₂ bgMem cVal oVal src) := by
  intro k
  dsimp [rMultiEncodeWith, multiEncodeRegs, multiScratch]
  have hk := k.isLt
  dsimp only [multiScratchCount] at hk
  simp [show ¬r * d + 4 + k.val < r * d by omega, show r * d + 4 + k.val ≠ r * d by omega,
    show r * d + 4 + k.val ≠ r * d + 1 by omega, show r * d + 4 + k.val ≠ r * d + 2 by omega,
    show r * d + 4 + k.val ≠ r * d + 3 by omega, Nat.ne_of_lt k.isLt]

private theorem rMultiEncode_scratchZero (r d base w₁ w₂ : ℕ) (bgMem : ℕ → ℕ) (src : RData r) :
    RMultiScratchZero r d (rMultiEncode r d base w₁ w₂ bgMem src) :=
  ⟨by simp [rMultiEncodeWith, multiCondReg], by simp [rMultiEncodeWith, multiOneReg],
    rMultiEncode_workZero r d base w₁ w₂ 0 0 bgMem src⟩

private theorem rMulti_flag_synced (r d base w₁ w₂ : ℕ) (bgMem : ℕ → ℕ) (cond : Cond r)
    (src : RData r) :
    (rMultiFlag r d).Holds (rMultiEncodeSynced r d base w₁ w₂ bgMem cond src).toData ↔
      cond.Holds src.toData := by
  simp only [Cond.Holds, RData.toData_regs, rMultiEncodeSynced, rMultiEncodeWith,
    multiCondReg, multiOneReg, Fin.val_castAdd]
  split_ifs <;> first | omega | simp_all

private def rMultiLoopCode {isExact : Bool} {r : ℕ} (C a : ℕ) (isUntil : Bool) (cond : Cond r)
    (body : RCode (wordBasis isExact) r) : RCode .exact (rMultiRegs r (3 * oversampleCap C a)) :=
  let D := 3 * oversampleCap C a
  let step := RCode.seq (clearRMultiFlags r D)
    (.seq (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body)
      (rMultiCondClean r D cond))
  if isUntil then .loopUntil (rMultiFlag r D) step else .loop (rMultiFlag r D) step

private theorem rMulti_F_ge_sC (C a maxBits : ℕ) :
    (13 * (3 * oversampleCap C a) + 26 : ℕ) ≤ rRandMultiStepFactor C a maxBits := by
  dsimp only [rRandMultiStepFactor, randMultiStepFactor, multiStepFactor,
    Cslib.WordRAM.Multiword.Exact.divModSteps]
  omega

section CapHelpers

variable {r cap base w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ cap * w₂) (hw₁ : Fits w₂ w₁)
  {bgMem : ℕ → ℕ} (hbg : ∀ a < base, Fits w₂ (bgMem a))
include hw₂ hC hw₁ hbg

private theorem rMultiEncode_rel {src : RData r} (hsrc : src.Bounded w₁)
    (hfr : Fits w₂ (base + packedWords src.frontier w₁ w₂)) :
    RMultiRel r (3 * cap) base w₁ w₂ src (rMultiEncode r (3 * cap) base w₁ w₂ bgMem src) :=
  rBidirEncode_comap_multi r cap base w₁ w₂ bgMem src ▸
    (rBidirEncode_spec hw₂ hC hw₁ hbg hsrc hfr).2.1

private theorem rMultiEncodeSynced_rel (cond : Cond r) {src : RData r} (hsrc : src.Bounded w₁)
    (hfr : Fits w₂ (base + packedWords src.frontier w₁ w₂)) :
    let e := rMultiEncodeSynced r (3 * cap) base w₁ w₂ bgMem cond src
    RMultiRel r (3 * cap) base w₁ w₂ src e ∧
      e.regs (Fin.castAdd 1 (multiOneReg r (3 * cap))) = 1 ∧
      e.regs (Fin.castAdd 1 (multiCondReg r (3 * cap))) = (if cond.Holds src.toData then 1 else 0) ∧
      RMultiWorkZero r (3 * cap) e := by
  have hr := rMultiEncode_rel hw₂ hC hw₁ hbg hsrc hfr
  have h1 : Fits w₂ 1 := fits_one (by omega)
  have hbd : (rMultiEncodeSynced r (3 * cap) base w₁ w₂ bgMem cond src).Bounded w₂ :=
    ⟨⟨fun j => by
        have hj := hr.tgt_bounded.regs_fits j
        dsimp [rMultiEncode, rMultiEncodeSynced, rMultiEncodeWith] at hj ⊢
        split_ifs at hj ⊢
        all_goals first | exact hj | exact h1,
      hr.tgt_bounded.mem_fits⟩, hfr, fun a ha => hr.tgt_bounded.zero_above ha⟩
  refine ⟨⟨hsrc, hbd, multiRel_frame_ge hr.data_rel (hbd.1.comap _) (fun j hj => by
      dsimp [Data.comap, rMultiEncodeSynced, rMultiEncode, rMultiEncodeWith]
      split_ifs <;> first | rfl | omega) rfl, rfl, rMultiEncodeWith_size ..⟩,
    by simp [rMultiEncodeSynced, rMultiEncodeWith, multiOneReg],
    by simp [rMultiEncodeSynced, rMultiEncodeWith, multiCondReg],
    rMultiEncode_workZero r (3 * cap) base w₁ w₂ _ 1 bgMem src⟩

private theorem rMulti_clearFlags_dist {Lp : ℕ} (cond : Cond r) {src : RData r}
    (hsrc : src.Bounded w₁) (hLp : base + packedWords src.frontier w₁ w₂ ≤ Lp) (hfit : Fits w₂ Lp) :
    ExecRCodeDist w₂ (clearRMultiFlags r (3 * cap))
      (rMultiEncodeSynced r (3 * cap) base w₁ w₂ bgMem cond src)
      (PMF.pure (rMultiEncode r (3 * cap) base w₁ w₂ bgMem src)) 2 Lp := by
  have hsy := rMultiEncodeSynced_rel hw₂ hC hw₁ hbg cond hsrc (hfit.of_le hLp)
  obtain ⟨y, hy, hry, hym, _, _, hys⟩ := clearRMultiFlags_exec hLp hsy.1
  have hpre : ∀ a < base, y.mem a = bgMem a := fun a ha => by
    rw [congrFun hym a]
    exact (packedRMem_spec (base := base) (bgMem := bgMem) (by omega)
      fun i _ => hsrc.mem_fits i).2.2.1 a ha
  have heq := rMultiRel_eq_encodeWith (by omega) hry (hys hsy.2.2.2).2.2 (hys hsy.2.2.2).1
    (hys hsy.2.2.2).2.1 hpre
  exact .of_demonicExec (hy.mono le_rfl fun _ hz => hz.trans heq)

private theorem rMulti_condClean_dist {S_out : ℕ} (cond : Cond r) {src : RData r}
    (hsrc : src.Bounded w₁) (hL : src.frontier ≤ S_out)
    (hfitO : Fits w₂ (base + packedWords S_out w₁ w₂)) :
    let d := 3 * cap
    ExecRCodeDist w₂ (rMultiCondClean r d cond) (rMultiEncode r d base w₁ w₂ bgMem src)
      (PMF.pure (rMultiEncodeSynced r d base w₁ w₂ bgMem cond src)) ((13 * d + 22 : ℕ) : ℝ≥0∞)
      (base + packedWords S_out w₁ w₂) := by
  have hfp : base + packedWords src.frontier w₁ w₂ ≤ base + packedWords S_out w₁ w₂ :=
    Nat.add_le_add_left (packedWords_mono hL le_rfl) base
  have hr := rMultiEncode_rel hw₂ hC hw₁ hbg hsrc (hfitO.of_le hfp)
  exact .of_demonicExec ((rMultiCondClean_exec (by omega) cond hfp hr).mono le_rfl
    fun v ⟨hrv, hmv, hv1, hvc, hvw⟩ =>
      rMultiRel_eq_encodeWith (by omega) hrv hvw hvc hv1 fun a ha => by
        rw [congrFun hmv a]
        exact (packedRMem_spec (base := base) (bgMem := bgMem) (by omega)
          fun i _ => hsrc.mem_fits i).2.2.1 a ha)

end CapHelpers

private theorem multiRandCode_execRCodeDist {r C a base S w₁ w₂ L_peak : ℕ} (hw₂ : 2 ≤ w₂)
    (hC : w₁ ≤ C * w₂) (d s : Fin r) {src : Data r}
    {x : RData (multiRegs r (3 * oversampleCap C a))} (hL : x.frontier ≤ L_peak)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src x.toData) :
    let D := 3 * oversampleCap C a
    let b := src.regs s
    ∃ μ, ExecRCodeDist w₂ (RCode.ofCode (multiRandCode C a d s)) x μ
        (multiRandExpectedSteps C a) L_peak ∧
      (∀ z ∈ μ.support, z.frontier = x.frontier ∧ z.mem = x.mem ∧
        ∃ k : Fin (b + 1), MultiRel r D base S w₁ w₂ (src.set d k.val) z.toData) ∧
      μ.map (fun z => decodeMultiData r D base S w₁ w₂ src.mem z.toData) =
        (ProbComp.unifFin b).eval.map fun k => src.set d k.val := by
  obtain ⟨μ, hμ, hs, hm⟩ := multiRandCode_execCodeDistBounded (L := 0) hw₂ hC d s hrel
  refine ⟨μ.map fun y => ⟨y.regs, y.mem, x.frontier⟩,
    ExecRCodeDist.of_execCodeDistBounded hL (Nat.zero_le _) hμ, fun z hz => ?_, by
      rwa [PMF.map_comp]⟩
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  exact ⟨rfl, hs y hy⟩

section MultiLift

variable {isExact : Bool} {C a r base S_out w₁ w₂ maxBits : ℕ}
  (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁ : Fits w₂ w₁)
  {bgMem : ℕ → ℕ} (hbg : ∀ j < base, Fits w₂ (bgMem j))
include hw₂ hC hw₁ hbg

private theorem rMultiRand_execRCodeDist (d s : Fin r) {src : RData r} (hsrc : src.Bounded w₁)
    (hL : src.frontier ≤ S_out) (hfitO : Fits w₂ (base + packedWords S_out w₁ w₂)) :
    let D := 3 * oversampleCap C a
    let enc := rMultiEncode r D base w₁ w₂ bgMem
    ExecRCodeDist w₂ (rMultiRand C a d s) (enc src)
      (((ProbComp.unifFin (src.regs s)).eval.map fun k => src.set d k.val).map enc)
      ((multiRandExpectedSteps C a + (7 * D + 16) : ℕ) : ℝ≥0∞)
      (base + packedWords S_out w₁ w₂) := by
  let D := 3 * oversampleCap C a
  let enc := rMultiEncode r D base w₁ w₂ bgMem
  have hfp : (enc src).frontier ≤ base + packedWords S_out w₁ w₂ :=
    Nat.add_le_add_left (packedWords_mono hL le_rfl) base
  have hr := rMultiEncode_rel hw₂ (cap_mul_le (a := a) hC) hw₁ hbg hsrc (hfitO.of_le hfp)
  obtain ⟨μ, hμ, hsup, hlaw⟩ := multiRandCode_execRCodeDist (C := C) (a := a) hw₂ hC d s hfp
    (src := src.toData) (x := (enc src).comap (Fin.castAdd 1)) hr.data_rel
  have hlift : ExecRCodeDist w₂ ((RCode.ofCode (multiRandCode C a d s)).rename (Fin.castAdd 1))
      (enc src) (μ.map fun u => u.extend (Fin.castAdd 1) (enc src))
      (multiRandExpectedSteps C a) (base + packedWords S_out w₁ w₂) :=
    ExecRCodeDist.rename (Fin.castAdd_injective _ _) hμ
  let dec (v : RData (rMultiRegs r D)) : RData r :=
    let dm :=
      decodeMultiData r D base src.frontier w₁ w₂ src.mem (v.toData.comap (Fin.castAdd 1))
    ⟨dm.regs, dm.mem, src.frontier⟩
  have hclr (v : RData (rMultiRegs r D))
      (hv : v ∈ (μ.map fun u => u.extend (Fin.castAdd 1) (enc src)).support) :
      ExecRCodeDist w₂ (clearRMultiAll r D) v (PMF.pure (enc (dec v))) ((7 * D + 16 : ℕ) : ℝ≥0∞)
        (base + packedWords S_out w₁ w₂) := by
    have hvb := hlift.post_bounded hr.tgt_bounded v hv
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
    obtain ⟨hufr, hum, k, hkm⟩ := hsup u hu
    have hsbk : (src.set d k.val).Bounded w₁ :=
      hsrc.set ((hsrc.regs_fits s).of_le (Nat.le_of_lt_succ k.isLt))
    have hrv : RMultiRel r D base w₁ w₂ (src.set d k.val) (u.extend (Fin.castAdd 1) (enc src)) :=
      ⟨hsbk, hvb, by rwa [RData.toData_extend, Data.comap_extend (Fin.castAdd_injective _ _)], hufr,
        (RData.extend_regs_of_forall_ne _ _ _ fun j => Fin.ne_of_lt j.isLt).trans hr.size_eq⟩
    have hdec : dec (u.extend (Fin.castAdd 1) (enc src)) = src.set d k.val := by
      have hdm := decodeMulti_eq (tailMem := src.mem) hkm fun _ _ => rfl
      exact RData.ext
        (by simpa [dec, Data.comap_extend (Fin.castAdd_injective _ _)] using congrArg Data.regs hdm)
        (by simpa [dec, Data.comap_extend (Fin.castAdd_injective _ _)] using congrArg Data.mem hdm)
        rfl
    obtain ⟨y, hy, hry, hsy, hym⟩ := clearRMultiAll_exec (hufr.trans_le hfp) hrv
    have heq := rMultiRel_eq_encodeWith (bgMem := bgMem) (by omega) hry hsy.2.2 hsy.1 hsy.2.1
      fun j hj => by
        rw [congrFun hym j, RData.extend_mem, congrFun hum j]
        exact (packedRMem_spec (base := base) (bgMem := bgMem) (by omega)
          fun i _ => hsrc.mem_fits i).2.2.1 j hj
    exact .of_demonicExec (hy.mono le_rfl fun _ hz => hz.trans (hdec.symm ▸ heq))
  refine (hlift.seq hclr).congr_dist ?_ (le_of_eq (by
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact_mod_cast (by dsimp [multiRandExpectedSteps, D])))
  rw [PMF.bind_map]
  change PMF.map (enc ∘ fun u => dec (u.extend (Fin.castAdd 1) (enc src))) μ = _
  rw [← PMF.map_comp]
  have hlaw' : (μ.map fun u => dec (u.extend (Fin.castAdd 1) (enc src))) =
      (ProbComp.unifFin (src.regs s)).eval.map fun k => src.set d k.val := by
    have h1 : (fun u : RData (multiRegs r D) => dec (u.extend (Fin.castAdd 1) (enc src))) =
        (fun dm : Data r => RData.mk dm.regs dm.mem src.frontier) ∘
          fun u => decodeMultiData r D base src.frontier w₁ w₂ src.toData.mem u.toData := by
      funext u
      simp only [dec, Function.comp_def, RData.toData_extend,
        Data.comap_extend (Fin.castAdd_injective _ _)]
      rfl
    rw [h1, ← PMF.map_comp, hlaw, PMF.map_comp]
    rfl
  exact congrArg (PMF.map enc) hlaw'

private theorem rMulti_of_demonic {k : ℕ} {c : RCode (wordBasis isExact) r}
    (hbits : rMaxConstBits c ≤ maxBits) {src y : RData r} (hsrc : src.Bounded w₁)
    (hfitO : Fits w₂ (base + packedWords S_out w₁ w₂))
    (hd : RDemonicExec w₁ S_out c src k (· = y)) :
    let D := 3 * oversampleCap C a
    let Lp := base + packedWords S_out w₁ w₂
    let F := rRandMultiStepFactor C a maxBits
    ExecRCodeDist w₂ (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) c)
      (rMultiEncode r D base w₁ w₂ bgMem src) (PMF.pure (rMultiEncode r D base w₁ w₂ bgMem y))
      ((F : ℝ≥0∞) * k) Lp ∧
    ∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
      ExecRCodeDist w₂ (rMultiLoopCode C a isU cond body)
        (rMultiEncodeSynced r D base w₁ w₂ bgMem cond src)
        (PMF.pure (rMultiEncodeSynced r D base w₁ w₂ bgMem cond y))
        ((F : ℝ≥0∞) * k - (13 * D + 24 : ℕ)) Lp := by
  let cap := oversampleCap C a
  let D := 3 * cap
  set F := rRandMultiStepFactor C a maxBits
  have hKF : rMultiStepFactor cap (rMaxConstBits c) ≤ F := by
    have : multiStepFactor cap (rMaxConstBits c) ≤ multiStepFactor cap maxBits := by
      dsimp only [multiStepFactor]
      nlinarith
    dsimp only [F, rRandMultiStepFactor, rMultiStepFactor, randMultiStepFactor, cap] at this ⊢
    omega
  have hfp : base + packedWords src.frontier w₁ w₂ ≤ base + packedWords S_out w₁ w₂ :=
    Nat.add_le_add_left (packedWords_mono hd.frontier_le le_rfl) base
  have hpre := (packedRMem_spec (base := base) (w₁ := w₁) (w₂ := w₂) (bgMem := bgMem) (by omega)
    fun i _ => hsrc.mem_fits i).2.2.1
  refine ⟨(ExecRCodeDist.of_demonicExec ((compileRCodeMultiWithRand_exec (rMultiRand C a) hw₂
      (cap_mul_le hC) hfitO
      (rMultiEncode_rel hw₂ (cap_mul_le hC) hw₁ hbg hsrc (hfitO.of_le hfp)) hd).mono
      (Nat.mul_le_mul_right k hKF) fun z ⟨_, rfl, hrz, hsz, hzm⟩ =>
        let hs := hsz (rMultiEncode_scratchZero ..)
        rMultiRel_eq_encodeWith (by omega) hrz hs.2.2 hs.1 hs.2.1 fun j hj =>
          (hzm j hj).trans (hpre j hj))).mono (by rw [Nat.cast_mul]),
    fun isU cond body heq => ?_⟩
  subst heq
  have hsy := rMultiEncodeSynced_rel hw₂ (cap_mul_le (a := a) hC) hw₁ hbg cond hsrc
    (hfitO.of_le hfp)
  obtain ⟨m, hm, hd'⟩ := compileRCodeMultiWithRand_exec_loop (rMultiRand C a) hw₂ (cap_mul_le hC)
    hfitO isU cond body hsy.1 hsy.2.1 hsy.2.2.1 hsy.2.2.2 hd
  have hKFb : rMultiStepFactor cap (rMaxConstBits body) ≤ F := by cases isU <;> exact hKF
  have hm' : (m : ℝ≥0∞) ≤ (F : ℝ≥0∞) * (k : ℝ≥0∞) - (13 * D + 24 : ℕ) :=
    ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top _)
      (by exact_mod_cast hm.trans (Nat.mul_le_mul_right k hKFb))
  exact (ExecRCodeDist.of_demonicExec (hd'.mono le_rfl fun z ⟨_, rfl, hrz, hz1, hzc, hzw, hzm⟩ =>
    rMultiRel_eq_encodeWith (by omega) hrz hzw hzc hz1 fun j hj =>
      (hzm j hj).trans (hpre j hj))).mono hm'

private theorem rMulti_loopPre (isU : Bool) (cond : Cond r) (body : RCode (wordBasis isExact) r)
    {src : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞} (hsrc : src.Bounded w₁)
    (hL : src.frontier ≤ S_out)
    (hge : (13 * (3 * oversampleCap C a) + 24 : ℕ) ≤
      (rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T)
    (hpost : ∀ y ∈ μ.support, y.Bounded w₁ ∧ y.frontier ≤ S_out)
    (hfitO : Fits w₂ (base + packedWords S_out w₁ w₂))
    (hin : ExecRCodeDist w₂ (rMultiLoopCode C a isU cond body)
      (rMultiEncodeSynced r (3 * oversampleCap C a) base w₁ w₂ bgMem cond src)
      (μ.map (rMultiEncodeSynced r (3 * oversampleCap C a) base w₁ w₂ bgMem cond))
      ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T - (13 * (3 * oversampleCap C a) + 24 : ℕ))
      (base + packedWords S_out w₁ w₂)) :
    let D := 3 * oversampleCap C a
    let enc := rMultiEncode r D base w₁ w₂ bgMem
    ExecRCodeDist w₂
      (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
        (if isU then .loopUntil cond body else .loop cond body))
      (enc src) (μ.map enc) ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T)
      (base + packedWords S_out w₁ w₂) := by
  let cap := oversampleCap C a
  let D := 3 * cap
  set sC : ℕ := 13 * D + 24
  have hcode : compileRCodeMultiWithRand isExact cap (rMultiRand C a)
      (if isU then .loopUntil cond body else .loop cond body) =
      .seq (rMultiCondClean r D cond)
        (.seq (rMultiLoopCode C a isU cond body) (clearRMultiFlags r D)) := by
    cases isU <;> simp [rMultiLoopCode, D, cap]
  rw [hcode]
  obtain ⟨μ₂', T₂', hs, hb, ht⟩ := ExecRCodeDist.lift_bind
    (rMultiEncodeWith_injOn r D base w₁ w₂ (by omega) (width_le_three_mul_half hw₂ (cap_mul_le hC))
      bgMem _ _ |>.mono fun y hy => (hpost y hy).1)
    (rMultiEncode r D base w₁ w₂ bgMem) (μ₂ := PMF.pure) (T₂ := fun _ => 2)
    fun y hy => by
      simpa only [PMF.map, PMF.pure_bind, Function.comp_apply] using
        rMulti_clearFlags_dist hw₂ (cap_mul_le (a := a) hC) hw₁ hbg cond (hpost y hy).1
          (Nat.add_le_add_left (packedWords_mono (hpost y hy).2 le_rfl) base) hfitO
  have htail := (hin.seq hs).congr_dist (by rw [hb, PMF.bind_pure]) (by
    rw [ht, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul])
  refine ((rMulti_condClean_dist hw₂ (cap_mul_le (a := a) hC) hw₁ hbg cond hsrc hL
    hfitO).seq_pure htail).mono ?_
  have hsum : ((13 * D + 22 : ℕ) : ℝ≥0∞) + 2 = (sC : ℕ) := by
    exact_mod_cast (by omega : 13 * D + 22 + 2 = sC)
  refine le_of_eq ?_
  calc ((13 * D + 22 : ℕ) : ℝ≥0∞) + ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T - sC + 2)
      = (rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T - sC + ((13 * D + 22 : ℕ) + 2) := by ac_rfl
    _ = (rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T := by rw [hsum, tsub_add_cancel_of_le hge]

private theorem rMulti_bodyCond (cond : Cond r) (body : RCode (wordBasis isExact) r)
    {src : RData r} {μ₁ : PMF (RData r)} {T₁ : ℝ≥0∞} (hsrc : src.Bounded w₁)
    (hpost : ∀ y ∈ μ₁.support, y.Bounded w₁ ∧ y.frontier ≤ S_out)
    (hfitO : Fits w₂ (base + packedWords S_out w₁ w₂))
    (hb : ExecRCodeDist w₂
      (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body)
      (rMultiEncode r (3 * oversampleCap C a) base w₁ w₂ bgMem src)
      (μ₁.map (rMultiEncode r (3 * oversampleCap C a) base w₁ w₂ bgMem)) T₁
      (base + packedWords S_out w₁ w₂)) :
    let D := 3 * oversampleCap C a
    let encS := rMultiEncodeSynced r D base w₁ w₂ bgMem cond
    ExecRCodeDist w₂ (.seq (clearRMultiFlags r D)
        (.seq (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body)
          (rMultiCondClean r D cond)))
      (encS src) (μ₁.map encS) (T₁ + (13 * D + 24 : ℕ)) (base + packedWords S_out w₁ w₂) := by
  let D := 3 * oversampleCap C a
  obtain ⟨μ₂', T₂', hs, hbd, ht⟩ := ExecRCodeDist.lift_bind
    (rMultiEncodeWith_injOn r D base w₁ w₂ (by omega) (width_le_three_mul_half hw₂ (cap_mul_le hC))
      bgMem _ _ |>.mono fun y hy => (hpost y hy).1)
    (rMultiEncodeSynced r D base w₁ w₂ bgMem cond) (μ₂ := PMF.pure)
    (T₂ := fun _ => ((13 * D + 22 : ℕ) : ℝ≥0∞))
    fun y hy => by
      simpa only [PMF.map, PMF.pure_bind, Function.comp_apply] using
        rMulti_condClean_dist hw₂ (cap_mul_le (a := a) hC) hw₁ hbg cond (hpost y hy).1
          (hpost y hy).2 hfitO
  have hcf := rMulti_clearFlags_dist hw₂ (cap_mul_le (a := a) hC) hw₁ hbg cond hsrc
    hb.frontier_le hfitO
  have hmid := (hb.seq hs).congr_dist (by rw [hbd, PMF.bind_pure]) (by
    rw [ht, ENNReal.tsum_mul_right, μ₁.tsum_coe, one_mul])
  refine (hcf.seq_pure hmid).mono ?_
  rw [show (2 : ℝ≥0∞) + (T₁ + (13 * D + 22 : ℕ)) = T₁ + (2 + (13 * D + 22 : ℕ)) by ac_rfl]
  exact add_le_add le_rfl (by exact_mod_cast (by omega : 2 + (13 * D + 22) ≤ 13 * D + 24))

private theorem rMulti_loopIter {L_pk : ℕ} (isU : Bool) (cond : Cond r)
    (body : RCode (wordBasis isExact) r)
    {src : RData r} {μ₁ : PMF (RData r)} {μ₂ : RData r → PMF (RData r)}
    {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞} (hsrc : src.Bounded w₁) (hSo : L_pk ≤ S_out)
    (hb : ExecRCodeDist w₁ body src μ₁ T₁ L_pk)
    (hl : ∀ y ∈ μ₁.support, ExecRCodeDist w₁
      (if isU then .loopUntil cond body else .loop cond body) y (μ₂ y) (T₂ y) L_pk)
    (hfitO : Fits w₂ (base + packedWords S_out w₁ w₂))
    (hc : if isU then ¬cond.Holds src.toData else cond.Holds src.toData)
    (hb' : ExecRCodeDist w₂
      (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body)
      (rMultiEncode r (3 * oversampleCap C a) base w₁ w₂ bgMem src)
      (μ₁.map (rMultiEncode r (3 * oversampleCap C a) base w₁ w₂ bgMem))
      ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T₁) (base + packedWords S_out w₁ w₂))
    (hl' : ∀ y ∈ μ₁.support, y.Bounded w₁ → ExecRCodeDist w₂ (rMultiLoopCode C a isU cond body)
      (rMultiEncodeSynced r (3 * oversampleCap C a) base w₁ w₂ bgMem cond y)
      ((μ₂ y).map (rMultiEncodeSynced r (3 * oversampleCap C a) base w₁ w₂ bgMem cond))
      ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T₂ y - (13 * (3 * oversampleCap C a) + 24 : ℕ))
      (base + packedWords S_out w₁ w₂)) :
    let D := 3 * oversampleCap C a
    let enc := rMultiEncode r D base w₁ w₂ bgMem
    let T := T₁ + 2 + ∑' y, μ₁ y * T₂ y
    ExecRCodeDist w₂ (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
        (if isU then .loopUntil cond body else .loop cond body))
      (enc src) ((μ₁.bind μ₂).map enc) ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T)
      (base + packedWords S_out w₁ w₂) ∧
    ∀ isU' cond' body',
      (if isU then RCode.loopUntil cond body else RCode.loop cond body) =
        (if isU' then RCode.loopUntil cond' body' else RCode.loop cond' body') →
      ExecRCodeDist w₂ (rMultiLoopCode C a isU' cond' body')
        (rMultiEncodeSynced r D base w₁ w₂ bgMem cond' src)
        ((μ₁.bind μ₂).map (rMultiEncodeSynced r D base w₁ w₂ bgMem cond'))
        ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T - (13 * D + 24 : ℕ))
        (base + packedWords S_out w₁ w₂) := by
  let D := 3 * oversampleCap C a
  set F := rRandMultiStepFactor C a maxBits
  set sC : ℕ := 13 * D + 24
  have hL : src.frontier ≤ S_out := hb.frontier_le.trans hSo
  have hpb y (hy : y ∈ μ₁.support) : y.Bounded w₁ ∧ y.frontier ≤ S_out :=
    ⟨hb.post_bounded hsrc y hy, (hl y hy).frontier_le.trans hSo⟩
  have hpost z (hz : z ∈ (μ₁.bind μ₂).support) : z.Bounded w₁ ∧ z.frontier ≤ S_out :=
    let ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff ..).mp hz
    ⟨(hl y hy).post_bounded (hpb y hy).1 z hzy, ((hl y hy).post_frontier_le z hzy).trans hSo⟩
  have hFcond : (sC : ℝ≥0∞) + 2 ≤ F := by exact_mod_cast rMulti_F_ge_sC C a maxBits
  have hF2 : (sC : ℝ≥0∞) + 2 ≤ (F : ℝ≥0∞) * 2 :=
    hFcond.trans (le_mul_of_one_le_right zero_le one_le_two)
  have hcap' := width_le_three_mul_half hw₂ (cap_mul_le (a := a) hC)
  have hstep := rMulti_bodyCond hw₂ hC hw₁ hbg cond body hsrc hpb hfitO hb'
  obtain ⟨μ₂', T₂', hs, hbd, ht⟩ := ExecRCodeDist.lift_bind
    ((rMultiEncodeWith_injOn r D base w₁ w₂ (by omega) hcap' bgMem _ _).mono fun y hy =>
      (hpb y hy).1) _ fun y hy => hl' y hy (hpb y hy).1
  have hraw : ExecRCodeDist w₂ (rMultiLoopCode C a isU cond body)
      (rMultiEncodeSynced r D base w₁ w₂ bgMem cond src)
      ((μ₁.map (rMultiEncodeSynced r D base w₁ w₂ bgMem cond)).bind μ₂')
      ((F : ℝ≥0∞) * T₁ + sC + 2 + ∑' z,
        (μ₁.map (rMultiEncodeSynced r D base w₁ w₂ bgMem cond)) z * T₂' z)
      (base + packedWords S_out w₁ w₂) := by
    cases isU
    · exact ExecRCodeDist.loop_iter ((rMulti_flag_synced ..).mpr hc) hstep hs
    · exact ExecRCodeDist.loopUntil_iter (mt (rMulti_flag_synced ..).mp hc) hstep hs
  have hin : ExecRCodeDist w₂ (rMultiLoopCode C a isU cond body)
      (rMultiEncodeSynced r D base w₁ w₂ bgMem cond src)
      ((μ₁.bind μ₂).map (rMultiEncodeSynced r D base w₁ w₂ bgMem cond))
      ((F : ℝ≥0∞) * (T₁ + 2 + ∑' y, μ₁ y * T₂ y) - sC) (base + packedWords S_out w₁ w₂) :=
    hraw.congr_dist hbd (ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top sC) (by
      rw [ht, mul_add, mul_add, ← ENNReal.tsum_mul_left]
      have hts : (∑' y, μ₁ y * ((F : ℝ≥0∞) * T₂ y - sC)) ≤ ∑' y, μ₁ y * (F * T₂ y) :=
        tsum_le_tsum fun y => mul_le_mul_right tsub_le_self _
      calc (F : ℝ≥0∞) * T₁ + sC + 2 + ∑' y, μ₁ y * (F * T₂ y - sC) + sC
          = F * T₁ + ((sC + 2) + sC) + ∑' y, μ₁ y * (F * T₂ y - sC) := by ac_rfl
        _ ≤ F * T₁ + (F + F) + ∑' y, (F : ℝ≥0∞) * (μ₁ y * T₂ y) :=
            add_le_add (add_le_add le_rfl (add_le_add hFcond (le_self_add.trans hFcond)))
              (hts.trans_eq (tsum_congr fun _ => mul_left_comm ..))
        _ = F * T₁ + F * 2 + ∑' y, F * (μ₁ y * T₂ y) := by rw [mul_two]))
  have hge : (sC : ℝ≥0∞) ≤ F * (T₁ + 2 + ∑' y, μ₁ y * T₂ y) :=
    (le_self_add.trans hF2).trans (mul_le_mul_right (le_add_right le_add_self) _)
  exact ⟨rMulti_loopPre hw₂ hC hw₁ hbg isU cond body hsrc hL hge hpost hfitO hin,
    fun u _ _ heq => by cases isU <;> cases u <;> cases heq <;> exact hin⟩

private theorem rMulti_loopGeo {L_pk : ℕ} (cond : Cond r) (body : RCode (wordBasis isExact) r)
    {I Q : RData r → Prop} {μ_body : RData r → PMF (RData r)}
    {T_body : RData r → ℝ≥0∞} {B_body p_exit : ℝ≥0∞} {x₁ : RData r}
    (hsrc : x₁.Bounded w₁) (hSo : L_pk ≤ S_out)
    (hfitO : Fits w₂ (base + packedWords S_out w₁ w₂))
    (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (hb : ∀ z, I z → cond.Holds z.toData → ExecRCodeDist w₁ body z (μ_body z) (T_body z) L_pk)
    (hB : ∀ z, I z → cond.Holds z.toData → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds z.toData →
      ∀ y ∈ (μ_body z).support, Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z.toData →
      p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y.toData})
    (hfr : ∀ z, ¬cond.Holds z.toData → Q z → z.frontier ≤ L_pk)
    (hx : Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q x₁)
    (hb' : ∀ z, I z → cond.Holds z.toData → z.Bounded w₁ →
      ExecRCodeDist w₂ (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body)
        (rMultiEncode r (3 * oversampleCap C a) base w₁ w₂ bgMem z)
        ((μ_body z).map (rMultiEncode r (3 * oversampleCap C a) base w₁ w₂ bgMem))
        ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T_body z) (base + packedWords S_out w₁ w₂)) :
    let D := 3 * oversampleCap C a
    let enc := rMultiEncode r D base w₁ w₂ bgMem
    let μ := Probability.PMF.loopExit (fun u => cond.Holds u.toData) μ_body x₁
    let T := (B_body + 2) / p_exit + 2
    ExecRCodeDist w₂ (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
        (.loop cond body)) (enc x₁) (μ.map enc) ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T)
      (base + packedWords S_out w₁ w₂) ∧
    ExecRCodeDist w₂ (rMultiLoopCode C a false cond body)
      (rMultiEncodeSynced r D base w₁ w₂ bgMem cond x₁)
      (μ.map (rMultiEncodeSynced r D base w₁ w₂ bgMem cond))
      ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T - (13 * D + 24 : ℕ))
      (base + packedWords S_out w₁ w₂) := by
  let D := 3 * oversampleCap C a
  set F := rRandMultiStepFactor C a maxBits
  set sC : ℕ := 13 * D + 24
  have hF2 : (sC : ℝ≥0∞) + 2 ≤ (F : ℝ≥0∞) * 2 :=
    (show (sC : ℝ≥0∞) + 2 ≤ F by exact_mod_cast rMulti_F_ge_sC C a maxBits).trans
      (le_mul_of_one_le_right zero_le one_le_two)
  have hcap' := width_le_three_mul_half hw₂ (cap_mul_le (a := a) hC)
  have hfr0 := hx.elim (fun ⟨hc, hI⟩ => (hb _ hI hc).frontier_le) fun ⟨hc, hQ⟩ => hfr _ hc hQ
  obtain ⟨hraw, hsup⟩ := ExecRCodeDist.loop_geometric_map
    (rMultiEncodeSynced r D base w₁ w₂ bgMem cond)
    (fun z => z.Bounded w₁ ∧ z.frontier ≤ L_pk) I Q
    ((rMultiEncodeWith_injOn r D base w₁ w₂ (by omega) hcap' bgMem _ _).mono fun _ h => h.1)
    (fun z _ => rMulti_flag_synced ..) hp_pos hp_top
    (fun z hI hc ⟨hbz, _⟩ => rMulti_bodyCond hw₂ hC hw₁ hbg cond body hbz
      (fun y hy => ⟨(hb z hI hc).post_bounded hbz y hy,
        ((hb z hI hc).post_frontier_le y hy).trans hSo⟩) hfitO (hb' z hI hc hbz))
    (fun z hI hc _ => add_le_add (mul_le_mul_right (hB z hI hc) _) le_rfl)
    (fun z hI hc _ => hinv z hI hc)
    (fun z hI hc ⟨hbz, _⟩ y hy => ⟨(hb z hI hc).post_bounded hbz y hy,
      (hb z hI hc).post_frontier_le y hy⟩)
    (fun z hI hc _ => hp_exit z hI hc)
    (fun _ _ _ ⟨_, hfz⟩ => Nat.add_le_add_left (packedWords_mono (hfz.trans hSo) le_rfl) _)
    hx ⟨hsrc, hfr0⟩
  have hin : ExecRCodeDist w₂ (rMultiLoopCode C a false cond body)
      (rMultiEncodeSynced r D base w₁ w₂ bgMem cond x₁)
      ((Probability.PMF.loopExit (fun u => cond.Holds u.toData) μ_body x₁).map
        (rMultiEncodeSynced r D base w₁ w₂ bgMem cond))
      ((F : ℝ≥0∞) * ((B_body + 2) / p_exit + 2) - sC) (base + packedWords S_out w₁ w₂) :=
    hraw.mono <| ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top sC) (by
      rw [mul_add (F : ℝ≥0∞), ← mul_div_assoc (F : ℝ≥0∞), mul_add (F : ℝ≥0∞)]
      calc ((F : ℝ≥0∞) * B_body + sC + 2) / p_exit + 2 + sC
          = ((F : ℝ≥0∞) * B_body + (sC + 2)) / p_exit + (sC + 2) := by ac_rfl
        _ ≤ ((F : ℝ≥0∞) * B_body + F * 2) / p_exit + F * 2 :=
            add_le_add (ENNReal.div_le_div_right (add_le_add le_rfl hF2) _) hF2)
  have hge : (sC : ℝ≥0∞) ≤ F * ((B_body + 2) / p_exit + 2) :=
    (le_self_add.trans hF2).trans (mul_le_mul_right le_add_self _)
  exact ⟨rMulti_loopPre hw₂ hC hw₁ hbg false cond body hsrc (hfr0.trans hSo) hge
      (fun y hy => ⟨(hsup y hy).1, (hsup y hy).2.trans hSo⟩) hfitO hin, hin⟩

private theorem rMulti_branch (takePos : Bool) (cond : Cond r)
    (pos neg : RCode (wordBasis isExact) r) {src : RData r} {μ : PMF (RData r)} {T_b : ℝ≥0∞}
    (hsrc : src.Bounded w₁) (hfl : src.frontier ≤ S_out)
    (hfitO : Fits w₂ (base + packedWords S_out w₁ w₂))
    (hc : if takePos then cond.Holds src.toData else ¬cond.Holds src.toData)
    (hb' : ExecRCodeDist w₂
      (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
        (if takePos then pos else neg))
      (rMultiEncode r (3 * oversampleCap C a) base w₁ w₂ bgMem src)
      (μ.map (rMultiEncode r (3 * oversampleCap C a) base w₁ w₂ bgMem))
      ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T_b) (base + packedWords S_out w₁ w₂)) :
    let D := 3 * oversampleCap C a
    let enc := rMultiEncode r D base w₁ w₂ bgMem
    let k : ℝ≥0∞ := if takePos then 1 else 2
    ExecRCodeDist w₂
      (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
        (.branch cond pos neg))
      (enc src) (μ.map enc) ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * (T_b + k))
      (base + packedWords S_out w₁ w₂) := by
  let D := 3 * oversampleCap C a
  set F := rRandMultiStepFactor C a maxBits
  rw [compileRCodeMultiWithRand_branch]
  have hcc := rMulti_condClean_dist hw₂ (cap_mul_le (a := a) hC) hw₁ hbg cond hsrc hfl hfitO
  have hcf := rMulti_clearFlags_dist hw₂ (cap_mul_le (a := a) hC) hw₁ hbg cond hsrc
    (Nat.add_le_add_left (packedWords_mono hfl le_rfl) base) hfitO
  have hF := rMulti_F_ge_sC C a maxBits
  cases takePos
  · refine (hcc.seq_pure (ExecRCodeDist.branch_neg (mt (rMulti_flag_synced ..).mp hc)
      (hcf.seq_pure hb'))).mono ?_
    have hle : ((13 * D + 22 : ℕ) : ℝ≥0∞) + 2 + 2 ≤ (F : ℝ≥0∞) * 2 := by
      exact_mod_cast (show 13 * D + 22 + 2 + 2 ≤ F * 2 by
        dsimp only [D]
        omega)
    calc ((13 * D + 22 : ℕ) : ℝ≥0∞) + (2 + (F : ℝ≥0∞) * T_b + 2)
        = (F : ℝ≥0∞) * T_b + ((13 * D + 22 : ℕ) + 2 + 2) := by ac_rfl
      _ ≤ (F : ℝ≥0∞) * T_b + (F : ℝ≥0∞) * 2 := add_le_add le_rfl hle
      _ = (F : ℝ≥0∞) * (T_b + 2) := (mul_add ..).symm
  · refine (hcc.seq_pure (ExecRCodeDist.branch_pos ((rMulti_flag_synced ..).mpr hc)
      (hcf.seq_pure hb'))).mono ?_
    have hle : ((13 * D + 22 : ℕ) : ℝ≥0∞) + 2 + 1 ≤ F := by
      exact_mod_cast (show 13 * D + 22 + 2 + 1 ≤ F by
        dsimp only [D]
        omega)
    calc ((13 * D + 22 : ℕ) : ℝ≥0∞) + (2 + (F : ℝ≥0∞) * T_b + 1)
        = (F : ℝ≥0∞) * T_b + ((13 * D + 22 : ℕ) + 2 + 1) := by ac_rfl
      _ ≤ (F : ℝ≥0∞) * T_b + F := add_le_add le_rfl hle
      _ = (F : ℝ≥0∞) * (T_b + 1) := by rw [mul_add, mul_one]

/-- Direct shrinking-path (`w₂ < w₁ ≤ C * w₂`) `ExecRCodeDist` lifting for
`compileRCodeMultiWithRand` with `rMultiRand`, mapping `rMultiEncode src` directly to
`μ.map (rMultiEncode ...)`. -/
theorem rMulti_execRCodeDist {S_peak : ℕ}
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂)) {c : RCode (wordBasis isExact) r}
    (hbits : rMaxConstBits c ≤ maxBits) {src : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞}
    (hsrc : src.Bounded w₁) (h : ExecRCodeDist w₁ c src μ T S_peak) :
    let D := 3 * oversampleCap C a
    let enc := rMultiEncode r D base w₁ w₂ bgMem
    ExecRCodeDist w₂ (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) c)
      (enc src) (μ.map enc) ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T)
      (base + packedWords S_peak w₁ w₂) := by
  let cap := oversampleCap C a
  let D := 3 * cap
  set F := rRandMultiStepFactor C a maxBits
  set sC : ℕ := 13 * D + 24
  let enc := rMultiEncode r D base w₁ w₂ bgMem
  have hcap' := width_le_three_mul_half hw₂ (cap_mul_le (a := a) hC)
  suffices hgen : ∀ S_out, S_peak ≤ S_out → Fits w₂ (base + packedWords S_out w₁ w₂) →
      ExecRCodeDist w₂ (compileRCodeMultiWithRand isExact cap (rMultiRand C a) c)
        (enc src) (μ.map enc) ((F : ℝ≥0∞) * T) (base + packedWords S_out w₁ w₂) ∧
      ∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
        ExecRCodeDist w₂ (rMultiLoopCode C a isU cond body)
          (rMultiEncodeSynced r D base w₁ w₂ bgMem cond src)
          (μ.map (rMultiEncodeSynced r D base w₁ w₂ bgMem cond))
          ((F : ℝ≥0∞) * T - sC) (base + packedWords S_out w₁ w₂) from
    (hgen S_peak le_rfl hfitEnd).1
  clear hfitEnd
  induction h with
  | of_demonicExec hd =>
    exact fun _ hSo hfitO => by
      simpa only [PMF.map, PMF.pure_bind, Function.comp_apply] using
        rMulti_of_demonic (a := a) hw₂ hC hw₁ hbg hbits hsrc hfitO (hd.mono_peak hSo)
  | rand hL _ =>
    refine fun _ hSo hfitO => ⟨?_, fun u _ _ hc => by cases u <;> cases hc⟩
    rw [compileRCodeMultiWithRand_rand, mul_one]
    refine (rMultiRand_execRCodeDist hw₂ hC hw₁ hbg _ _ hsrc (hL.trans hSo) hfitO).mono ?_
    exact_mod_cast (by dsimp [F, rRandMultiStepFactor, randMultiStepFactor]; omega)
  | mono _ hT ih =>
    exact fun S_out hSo hfitO =>
      let ⟨h1, h2⟩ := ih hbits hsrc S_out hSo hfitO
      ⟨h1.mono (mul_le_mul_right hT _), fun isU cond body heq =>
        (h2 isU cond body heq).mono (tsub_le_tsub_right (mul_le_mul_right hT _) _)⟩
  | mono_peak hL _ ih => exact fun S_out hSo => ih hbits hsrc S_out (hL.trans hSo)
  | @seq _ _ _ _ μ₁ _ _ T₂ h₁ _ ih₁ ih₂ =>
    simp only [rMaxConstBits, Nat.max_le] at hbits
    refine fun S_out hSo hfitO => ⟨?_, fun u _ _ hc => by cases u <;> cases hc⟩
    rw [compileRCodeMultiWithRand_seq]
    have hb₁ := h₁.post_bounded hsrc
    obtain ⟨μ₂', T₂', hs, hbd, ht⟩ := ExecRCodeDist.lift_bind
      ((rMultiEncodeWith_injOn r D base w₁ w₂ (by omega) hcap' bgMem _ _).mono fun y hy =>
        hb₁ y hy) enc fun y hy => (ih₂ y hy hbits.2 (hb₁ y hy) S_out hSo hfitO).1
    exact ((ih₁ hbits.1 hsrc S_out hSo hfitO).1.seq hs).congr_dist hbd (by
      rw [ht, mul_add, ← ENNReal.tsum_mul_left]
      exact (congrArg _ (tsum_congr fun _ => mul_left_comm ..)).le)
  | @branch_pos _ cond pos neg _ _ _ hc hb ih =>
    simp only [rMaxConstBits, Nat.max_le] at hbits
    exact fun S_out hSo hfitO => ⟨rMulti_branch (a := a) hw₂ hC hw₁ hbg true cond pos neg hsrc
      (hb.frontier_le.trans hSo) hfitO hc (ih hbits.1 hsrc S_out hSo hfitO).1,
      fun u _ _ h => by cases u <;> cases h⟩
  | @branch_neg _ cond pos neg _ _ _ hc hb ih =>
    simp only [rMaxConstBits, Nat.max_le] at hbits
    exact fun S_out hSo hfitO => ⟨rMulti_branch (a := a) hw₂ hC hw₁ hbg false cond pos neg hsrc
      (hb.frontier_le.trans hSo) hfitO hc (ih hbits.2 hsrc S_out hSo hfitO).1,
      fun u _ _ h => by cases u <;> cases h⟩
  | @loop_iter _ cond body _ _ _ _ _ hc hb hl ihb ihl =>
    exact fun S_out hSo hfitO => rMulti_loopIter (a := a) hw₂ hC hw₁ hbg false cond body hsrc hSo
      hb hl hfitO hc (ihb hbits hsrc S_out hSo hfitO).1
      fun y hy hby => (ihl y hy hbits hby S_out hSo hfitO).2 false cond body rfl
  | @loopUntil_iter _ cond body _ _ _ _ _ hc hb hl ihb ihl =>
    exact fun S_out hSo hfitO => rMulti_loopIter (a := a) hw₂ hC hw₁ hbg true cond body hsrc hSo
      hb hl hfitO hc (ihb hbits hsrc S_out hSo hfitO).1
      fun y hy hby => (ihl y hy hbits hby S_out hSo hfitO).2 true cond body rfl
  | @loop_geometric _ cond body _ _ _ _ _ _ _ hp_pos hp_top hb hB hinv hp_exit hfr hx ihb =>
    exact fun S_out hSo hfitO =>
      let ⟨h1, h2⟩ := rMulti_loopGeo (a := a) hw₂ hC hw₁ hbg cond body hsrc hSo hfitO
        hp_pos hp_top hb hB hinv hp_exit hfr hx
        (fun z hI hc hbz => (ihb z hI hc hbits hbz S_out hSo hfitO).1)
      ⟨h1, fun u _ _ heq => by cases u <;> cases heq; exact h2⟩

end MultiLift

end Cslib.WordRAM.WordSize

end
