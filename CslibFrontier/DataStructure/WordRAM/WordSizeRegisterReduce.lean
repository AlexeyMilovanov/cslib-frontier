/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.WordSize
public import CslibFrontier.DataStructure.WordRAM.RegisterReduce

import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.Fits

/-!
# Register-Count Reduction Composition for Word-Size-Adjusted Data Structures

Thin companion module composing `CslibFrontier.DataStructure.WordRAM.WordSize` with
`CslibFrontier.DataStructure.WordRAM.RegisterReduce` without pulling `RegisterReduce`'s transitive
public imports into deterministic callers of `WordSize`.

Both `adjustAndReduceStateTransition` (taking `w₁` in a physical width parameter register `pWidth`,
`k_init + 1` initialization parameters, requiring `r_phys ≥ 6` whenever `w₁ ≠ base`) and
`adjustAndReduceStateTransitionWithWidthRule` (computing `w₁` from a register-only 2-register width
rule `initW`, keeping `k_init` initialization parameters and working down to the minimum
`r_phys = 5`) produce uniform compiled `SubroutineCode` values independent of
`(w₁, w₂, base, cert.space)` relative to a caller-supplied parameter-independent write-free
physical span routine `srcSpacePhys` (and parameter-independent `initW`), by wrapping
`srcSpacePhys` with the 5-register overflow-free `packedEndReg` / `packedEndWithWidthRule` gadgets.
As in `WordSize`, `Fits w₂ w₁` is implicit for non-vacuity and callers supply `ExecBoundedExact`
access bounds (`SpanAccessHyp`, `hsetup_acc`, `hstep_acc`).

## Main definitions

* `Cslib.DataStructure.WordRAM.WordSize.PhysSrcSpanHyp`,
  `Cslib.DataStructure.WordRAM.WordSize.uniformAllocSpanPhys`,
  `Cslib.DataStructure.WordRAM.WordSize.uniformAllocSpanPhysWithWidthRule`,
  `Cslib.DataStructure.WordRAM.WordSize.liftSubroutineLayout`,
  `Cslib.DataStructure.WordRAM.WordSize.liftSubroutineLayoutUniform`: shared uniform
  `SubroutineLayout` and physical-span helpers reused by randomized register-reduction composition
  in `CslibFrontier.DataStructure.WordRAM.WordSizeRand`.
* `Cslib.DataStructure.WordRAM.RegisterReduce.InitParamsCompat.bindLastInitParam`:
  `InitParamsCompat` transport across `SubroutineCode.bindLastInitParam`.
* `Cslib.DataStructure.WordRAM.WordSize.adjustAndReduceDynamicCertificate`: bidirectional word-size
  adjustment chained with `RegisterReduce.reduceDynamicCertificate`.
* `Cslib.DataStructure.WordRAM.WordSize.adjustAndReduceStateTransition`: uniform runtime-`w₁`
  bidirectional word-size adjustment chained with `RegisterReduce.reduceStateTransitionBlock`.
* `Cslib.DataStructure.WordRAM.WordSize.adjustAndReduceStateTransitionWithWidthRule`: width-rule
  bidirectional word-size adjustment chained with `RegisterReduce.reduceStateTransitionBlock`
  without adding an initialization parameter register (compatible with `r_phys = 5`).
-/

public section

/-- `SubroutineCode.bindLastInitParam` preserves `InitParamsCompat` on the remaining `k_init`
parameters across arbitrary bases `B`. -/
theorem Cslib.DataStructure.WordRAM.RegisterReduce.InitParamsCompat.bindLastInitParam
    {B : Cslib.WordRAM.Basis} {r_ds k_init base space v : ℕ}
    {P : Cslib.WordRAM.SubroutineCode B r_ds (k_init + 1)} {params : Fin k_init → ℕ}
    (initRule : Cslib.WordRAM.Code B 2)
    (h : Cslib.DataStructure.WordRAM.RegisterReduce.InitParamsCompat P base space
      (Fin.snoc params v)) :
    Cslib.DataStructure.WordRAM.RegisterReduce.InitParamsCompat
      (P.bindLastInitParam initRule) base space params :=
  ⟨fun j₁ j₂ heq => by
      simpa [Cslib.WordRAM.SubroutineCode.bindLastInitParam] using h.1 j₁.castSucc j₂.castSucc heq,
   fun j heq => by
      simpa [Cslib.WordRAM.SubroutineCode.bindLastInitParam] using h.2.1 j.castSucc heq,
   fun j heq => by
      simpa [Cslib.WordRAM.SubroutineCode.bindLastInitParam] using h.2.2 j.castSucc heq⟩

namespace Cslib.DataStructure.WordRAM.WordSize

open Cslib.WordRAM Cslib.WordRAM.WordSize Cslib.WordRAM.RegisterReduce
open Cslib.DataStructure Cslib.DataStructure.WordRAM
open Cslib.DataStructure.WordRAM.RegisterReduce (InitParamsCompat SubroutineLayout
  reduceDynamicCertificate reduceStateTransitionBlock)

universe u v z

/-- Transport parameter-aliasing consistency onto `uniformInitParams` (upper caller-facing
single-word lanes plus `subWidthReg r d`), all disjoint from `subBaseReg r d` and
`subFrontierReg r d`. -/
theorem subInitParamsCompat {B B' : Basis} {r d k_init base packedSpace w₁ : ℕ}
    {P : SubroutineCode B r k_init} {params : Fin k_init → ℕ}
    (hpar : ∀ j₁ j₂, P.initParams j₁ = P.initParams j₂ → params j₁ = params j₂)
    {P' : SubroutineCode B' (multiRegs r d + r) (k_init + 1)}
    (hb : P'.baseReg = subBaseReg r d) (hf : P'.frontierReg = subFrontierReg r d)
    (hp : P'.initParams = uniformInitParams d P.initParams) :
    InitParamsCompat P' base packedSpace (Fin.snoc params w₁) := by
  have hdisj := subWidthReg_disjoint r d
  refine ⟨fun j₁ j₂ h => ?_, fun j h => ?_, fun j h => ?_⟩
  · rw [hp] at h
    refine Fin.lastCases (Fin.lastCases (by simp) (fun j₂ h => ?_) j₂)
      (fun j₁ => Fin.lastCases (fun h => ?_) (fun j₂ h => ?_) j₂) j₁ h
    · exact absurd (by simpa [uniformInitParams] using h) (hdisj.2.2 _)
    · exact absurd (by simpa [uniformInitParams] using h.symm) (hdisj.2.2 _)
    · simp only [uniformInitParams, Fin.snoc_castSucc] at h ⊢
      exact hpar j₁ j₂ (Fin.natAdd_injective r (multiRegs r d) h)
  · rw [hp, hb] at h
    refine Fin.lastCases (fun h => by simp [uniformInitParams] at h)
      (fun j h => ?_) j h
    simp only [uniformInitParams, Fin.snoc_castSucc] at h
    fin_index [lane, subBaseReg, multiBaseReg, multiRegs, multiScratchCount]
  · rw [hp, hf] at h
    refine Fin.lastCases (fun h => by simp [uniformInitParams] at h)
      (fun j h => ?_) j h
    simp only [uniformInitParams, Fin.snoc_castSucc] at h
    fin_index [lane, subFrontierReg, multiScratch, multiRegs, multiScratchCount]

/-- Specification of a caller-supplied write-free physical span routine `srcSpacePhys` executed at
width `w₂`: copies `base` from `pFrontier` to `pBase`, computes source capacity `space` into
`pFrontier`, and preserves every physical initialization parameter in `initPhys`. -/
abbrev PhysSrcSpanHyp {r_phys k : ℕ} (pBase pFrontier : Fin r_phys)
    (initPhys : Fin k → Fin r_phys) (srcSpacePhys : Code .exact r_phys)
    (w₂ base space srcSpanTime : ℕ) (params : Fin k → ℕ) : Prop :=
  ∀ {x : Data r_phys}, x.Bounded w₂ → x.regs pFrontier = base →
    (∀ j, x.regs (initPhys j) = params j) →
    ∃ x₁, ExecWithin w₂ srcSpacePhys x x₁ srcSpanTime ∧ x₁.mem = x.mem ∧
      x₁.regs pBase = base ∧ x₁.regs pFrontier = space ∧
      ∀ j, x₁.regs (initPhys j) = params j

/-- Uniform write-free physical `allocSpan` for a `(k_init + 1)`-parameter `SubroutineLayout`
carrying `w₁` in `L.initPhys (Fin.last k_init)`: runs `srcSpacePhys` to compute `space` into
`L.pFrontier` (and `base` into `L.pBase`), then converts it overflow-free to
`base + packedWords space w₁ w₂` in `20` steps via `packedEndReg`. -/
def uniformAllocSpanPhys {r_virt k_init r_phys : ℕ}
    (L : SubroutineLayout r_virt (k_init + 1) r_phys) (srcSpacePhys : Code .exact r_phys) :
    Code .exact r_phys :=
  .seq srcSpacePhys (packedEndReg L.pBase L.pFrontier L.pCur L.p0 L.p1
    (L.initPhys (Fin.last k_init)))

/-- Execute `uniformAllocSpanPhys` in `srcSpanTime + 20` steps without modifying memory, setting
`L.pBase = base`, `L.pFrontier = base + packedWords space w₁ w₂`, and preserving all `k_init + 1`
physical initialization parameter registers. -/
theorem uniformAllocSpanPhys_exec {r_virt k_init r_phys w₁ w₂ base space srcSpanTime : ℕ}
    (L : SubroutineLayout r_virt (k_init + 1) r_phys) (srcSpacePhys : Code .exact r_phys)
    {params : Fin k_init → ℕ} (hw₂ : 0 < w₂) (hfit : Fits w₂ (base + packedWords space w₁ w₂))
    (hsrc : PhysSrcSpanHyp L.pBase L.pFrontier L.initPhys srcSpacePhys w₂ base space srcSpanTime
      (Fin.snoc params w₁))
    {x : Data r_phys} (hx : x.Bounded w₂) (hfr : x.regs L.pFrontier = base)
    (hpar : ∀ j, x.regs (L.initPhys j) = Fin.snoc (α := fun _ => ℕ) params w₁ j) :
    ∃ y, ExecWithin w₂ (uniformAllocSpanPhys L srcSpacePhys) x y (srcSpanTime + 20) ∧
      y.mem = x.mem ∧ y.regs L.pBase = base ∧
      y.regs L.pFrontier = base + packedWords space w₁ w₂ ∧
      ∀ j, y.regs (L.initPhys j) = Fin.snoc (α := fun _ => ℕ) params w₁ j := by
  obtain ⟨x₁, hx₁, hm₁, hb₁, hfr₁, hpar₁⟩ := hsrc hx hfr hpar
  obtain ⟨y, hy, hmy, hby, hfry, hout⟩ := packedEndReg_exec L.clear_nodup hw₂ hfit (hx₁.bounded hx)
    hb₁ hfr₁ (by simpa using hpar₁ (Fin.last k_init))
  refine ⟨y, hx₁.seq hy, hmy.trans hm₁, hby, hfry, fun j => (hout _ ?_).trans (hpar₁ j)⟩
  have hnc := L.params_not_clear j
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnc ⊢
  exact ⟨hnc.1, hnc.2.1, hnc.2.2, L.params_not_frontier j⟩

/-- Uniform write-free 5-register physical `allocSpan` for a `k_init`-parameter `SubroutineLayout`
using a register-only width rule `initW : Code .exact 2` (`srcSpanTime + (T_w + 19)` steps,
compatible with `r_phys = 5`). -/
def uniformAllocSpanPhysWithWidthRule {r_virt k_init r_phys : ℕ}
    (L : SubroutineLayout r_virt k_init r_phys) (initW : Code .exact 2)
    (srcSpacePhys : Code .exact r_phys) : Code .exact r_phys :=
  .seq srcSpacePhys (packedEndWithWidthRule L.pBase L.pFrontier L.pCur L.p0 L.p1 initW)

/-- Execute `uniformAllocSpanPhysWithWidthRule` in `srcSpanTime + (T_w + 19)` steps without
modifying memory or needing a 6th physical width register. -/
theorem uniformAllocSpanPhysWithWidthRule_exec
    {r_virt k_init r_phys w₁ w₂ base space srcSpanTime T_w : ℕ}
    (L : SubroutineLayout r_virt k_init r_phys) (initW : Code .exact 2)
    (srcSpacePhys : Code .exact r_phys) {params : Fin k_init → ℕ} (hreg : IsRegOnlyCode initW)
    (hw₂ : 0 < w₂)
    (hinitW : ∀ x : Data 2, x.Bounded w₂ → ∃ y, ExecWithin w₂ initW x y T_w ∧ y.regs 0 = w₁)
    (hfit : Fits w₂ (base + packedWords space w₁ w₂))
    (hsrc : PhysSrcSpanHyp L.pBase L.pFrontier L.initPhys srcSpacePhys w₂ base space srcSpanTime
      params)
    {x : Data r_phys} (hx : x.Bounded w₂) (hfr : x.regs L.pFrontier = base)
    (hpar : ∀ j, x.regs (L.initPhys j) = params j) :
    ∃ y, ExecWithin w₂ (uniformAllocSpanPhysWithWidthRule L initW srcSpacePhys) x y
        (srcSpanTime + (T_w + 19)) ∧
      y.mem = x.mem ∧ y.regs L.pBase = base ∧
      y.regs L.pFrontier = base + packedWords space w₁ w₂ ∧
      ∀ j, y.regs (L.initPhys j) = params j := by
  obtain ⟨x₁, hx₁, hm₁, hb₁, hfr₁, hpar₁⟩ := hsrc hx hfr hpar
  obtain ⟨y, hy, hmy, hby, hfry, hout⟩ := packedEndWithWidthRule_exec L.clear_nodup hreg hw₂ hinitW
    hfit (hx₁.bounded hx) hb₁ hfr₁
  refine ⟨y, hx₁.seq hy, hmy.trans hm₁, hby, hfry, fun j => (hout _ ?_).trans (hpar₁ j)⟩
  have hnc := L.params_not_clear j
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnc ⊢
  exact ⟨hnc.1, hnc.2.1, hnc.2.2, L.params_not_frontier j⟩

/-- Lift a source-indexed `SubroutineLayout r_ds k_init r_phys` to the upper single-word lanes of
`multiRegs r_ds d + r_ds`. -/
@[expose] def liftSubroutineLayout {r_ds k_init r_phys : ℕ} (d : ℕ)
    (L : SubroutineLayout r_ds k_init r_phys) :
    SubroutineLayout (multiRegs r_ds d + r_ds) k_init r_phys where
  p0 := L.p0
  p1 := L.p1
  pBase := L.pBase
  pFrontier := L.pFrontier
  pCur := L.pCur
  initPhys := L.initPhys
  inPairs := L.inPairs.map fun p => (p.1, lane r_ds d p.2)
  outPairs := L.outPairs.map fun p => (lane r_ds d p.1, p.2)
  output := L.output
  clear_nodup := L.clear_nodup
  params_not_clear := L.params_not_clear
  params_not_frontier := L.params_not_frontier
  in_src_nodup := by simpa only [List.map_map, Function.comp_def] using L.in_src_nodup
  in_dst_nodup := by
    simpa only [List.map_map, Function.comp_def] using
      L.in_dst_nodup.map (Fin.natAdd_injective r_ds (multiRegs r_ds d))
  in_ne_base p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact L.in_ne_base q hq
  out_nodup := by simpa only [List.map_map, Function.comp_def] using L.out_nodup
  out_ne_base p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact L.out_ne_base q hq

/-- Lift a source-indexed `SubroutineLayout r_ds k_init r_phys` to `multiRegs r_ds d + r_ds`,
appending a physical width parameter register `pWidth` (`k_init + 1` initialization parameters). -/
@[expose] def liftSubroutineLayoutUniform {r_ds k_init r_phys : ℕ} (d : ℕ)
    (L : SubroutineLayout r_ds k_init r_phys) (pWidth : Fin r_phys)
    (hpw_clear : pWidth ∉ [L.pCur, L.p0, L.p1]) (hpw_fr : pWidth ≠ L.pFrontier) :
    SubroutineLayout (multiRegs r_ds d + r_ds) (k_init + 1) r_phys :=
  { liftSubroutineLayout d L with
    initPhys := Fin.snoc L.initPhys pWidth
    params_not_clear := Fin.lastCases (by simpa [liftSubroutineLayout] using hpw_clear) fun j => by
      simpa [liftSubroutineLayout] using L.params_not_clear j
    params_not_frontier := Fin.lastCases (by simpa [liftSubroutineLayout] using hpw_fr) fun j => by
      simpa [liftSubroutineLayout] using L.params_not_frontier j }

/-- Every active source input covered by `inPairs` lies in `inPairs.map Prod.snd`. -/
theorem laneInput_cov_map {r_ds r_phys : ℕ} {input : Fin r_ds → Bool}
    {inPairs : List (Fin r_phys × Fin r_ds)}
    (hin_cov : ∀ i, input i = true → ∃ p ∈ inPairs, p.2 = i) :
    ∀ i, input i = true → i ∈ inPairs.map Prod.snd := fun i hi =>
  let ⟨_, hp, hpe⟩ := hin_cov i hi; hpe ▸ List.mem_map_of_mem hp

/-- Every source register appearing in `inPairs.map Prod.snd` is flagged as an input. -/
theorem laneInput_only_map {r_ds r_phys : ℕ} {input : Fin r_ds → Bool}
    {inPairs : List (Fin r_phys × Fin r_ds)} (hin_only : ∀ p ∈ inPairs, input p.2 = true) :
    ∀ i ∈ inPairs.map Prod.snd, input i = true := fun _ hi =>
  let ⟨p, hp, hpe⟩ := List.mem_map.mp hi; hpe ▸ hin_only p hp

/-- Recover `laneArgMatch` when the lifted input pairs of a `SubroutineLayout` carry `laneEncode`.
-/
theorem laneArgMatch_of_inPairs {O : Type*} {r_ds d r_phys w₁ : ℕ} {input : Fin r_ds → Bool}
    {encode : O → Fin r_ds → ℕ} {argMatch : O → (Fin r_ds → ℕ) → Prop}
    (henc : ∀ o (regs : Fin r_ds → ℕ), argMatch o (fun i => if input i then encode o i else regs i))
    {inPairs : List (Fin r_phys × Fin r_ds)}
    (hin_cov : ∀ i, input i = true → ∃ p ∈ inPairs, p.2 = i)
    (o : O) (rv : Fin (multiRegs r_ds d + r_ds) → ℕ)
    (hrv : ∀ p ∈ inPairs.map (fun p => (p.1, lane r_ds d p.2)),
      rv p.2 = laneEncode r_ds d encode o p.2) :
    laneArgMatch r_ds d w₁ input encode argMatch o rv :=
  laneArgMatch_of_inRegs henc (laneInput_cov_map hin_cov) o rv fun _ hi =>
    let ⟨p, hp, hpe⟩ := List.mem_map.mp hi
    hpe ▸ hrv (p.1, lane r_ds d p.2) (List.mem_map_of_mem hp)

/-- Lifted input pairs of a `SubroutineLayout` target only `laneInput`-enabled registers. -/
theorem laneInput_lift_only {r_ds d r_phys : ℕ} {input : Fin r_ds → Bool}
    {inPairs : List (Fin r_phys × Fin r_ds)} (hin_only : ∀ p ∈ inPairs, input p.2 = true) :
    ∀ p ∈ inPairs.map (fun p => (p.1, lane r_ds d p.2)), laneInput r_ds d input p.2 = true := by
  intro _ hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  simpa only [laneInput_lane] using hin_only q hq

/-- `laneDecode` indexed by `outPairs.map Prod.fst` depends only on the lifted output lanes. -/
theorem laneDecode_congr_outPairs {O : Type*} {Result : O → Type*} {r_ds d r_phys : ℕ}
    {outPairs : List (Fin r_ds × Fin r_phys)}
    (decode : (o : O) → (Fin r_ds → ℕ) → Option (Result o)) (o : O)
    {r₁ r₂ : Fin (multiRegs r_ds d + r_ds) → ℕ}
    (h : ∀ p ∈ outPairs.map (fun p => (lane r_ds d p.1, p.2)), r₁ p.1 = r₂ p.1) :
    laneDecode r_ds d (outPairs.map Prod.fst) decode o r₁ =
      laneDecode r_ds d (outPairs.map Prod.fst) decode o r₂ := by
  refine congrArg (decode o) (funext fun i => ?_)
  split_ifs with hi
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
    exact h (lane r_ds d p.1, p.2) (List.mem_map_of_mem hp)
  · rfl

/-- Compose bidirectional word-size adjustment with `RegisterReduce.reduceDynamicCertificate`,
requiring the same `ExecBoundedExact w₁ S` access bound `haccess` and shrinking-regime
(`w₂ < w₁ →`) `Fits w₂` lane bounds (`2 ≤ w₂`, `w₁ ≤ C * w₂`, with `Fits w₂ w₁` needed to
initialize `bidirDynamicRep`), yielding `physRegs inRegs.length outRegs.length =
max 3 (1 + max k_in k_out)` physical registers with a single persistent register `physBase`. -/
abbrev adjustAndReduceDynamicCertificate {D : StateTransitionSpec.{u, 0, 0}}
    {r C base S w₁ w₂ : ℕ} {P : DynamicProgram D r}
    (cert : DynamicCertificate P w₁) (inRegs outRegs : List (Fin r))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {s} (o), D.valid s o → ∀ i, P.input i = true →
      Fits w₂ (P.encode o i))
    (hout_cov : ∀ o t, t < (P.resultType o).words → P.resultBank t ∈ outRegs)
    (hout_fit_w₂ : w₂ < w₁ → ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      Exec w₁ P.code (P.prepare o x) y n → ∀ i ∈ outRegs, Fits w₂ (y.regs i))
    (haccess : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      Exec w₁ P.code (P.prepare o x) y n → ExecBoundedExact w₁ S P.code (P.prepare o x) y n)
    (subWidth : Bool)
    (hlay : FitsLayout (bidirRegs r C) (targetWidth subWidth w₂) base 1 (bidirRegs r C + 1)
      (base + packedWords S w₁ w₂)) :=
  reduceDynamicCertificate
    (adjustDynamicCertificate cert inRegs outRegs hw₂ hC hfit hin_cov hin_only hin_fit_w₂
      hout_cov hout_fit_w₂ haccess)
    subWidth (inRegs.map (lane r (3 * C))) (outRegs.map (lane r (3 * C)))
    (fun q hq => by
      dsimp only [adjustDynamicCertificate, dynamicProgramToStandard, adjustDynamicProgram,
        laneInput] at hq
      split_ifs at hq with h
      · exact List.mem_map.mpr ⟨⟨q.val - multiRegs r (3 * C), by omega⟩, hin_cov _ hq,
          Fin.ext (by dsimp [lane]; omega)⟩)
    (fun q hq => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      simpa [dynamicProgramToStandard, adjustDynamicProgram] using hin_only i hi)
    (fun o t ht => List.mem_map.mpr ⟨P.resultBank t, hout_cov o t ht, rfl⟩)
    hlay
    (fun {s z} o {z' n'} hr hv hex' => by
      obtain ⟨hzb, x, hx, hrel⟩ := hr
      obtain ⟨y, _, _, n, hex, _, hdec, _⟩ := cert.execute o hx hv
      obtain ⟨z₀, n₀, _, hrun, _, _, _⟩ := adjustDynamicCertificate_step_execBounded cert inRegs
        outRegs hw₂ hC hfit hin_cov hin_only hin_fit_w₂ hout_cov hout_fit_w₂ haccess o hzb hx hrel
        hv hex hdec
      obtain ⟨rfl, rfl⟩ := hex'.unique hrun.toExec
      exact hrun)

/-- Runtime-`w₁` wrapper composing `adjustStateTransition` with
`RegisterReduce.reduceStateTransitionBlock` on a source-indexed `SubroutineLayout` plus a physical
width parameter register `pWidth` and caller-supplied write-free `r_phys`-register span routine
`srcSpacePhys` (executed at width `w₂` per `hsrcSpan : PhysSrcSpanHyp`; the reduced outer
`allocSpan` wraps `srcSpacePhys` with `packedEndReg` rather than compiling `P.allocSpan`),
collapsing persistent register state to `L.pBase` at target capacity
`packedWords cert.space w₁ w₂ + (bidirRegs r_ds C + 1)` and tight `spanTime = srcSpanTime + 22`.
Relative to a parameter-independent `srcSpacePhys`, the compiled `SubroutineCode` is independent of
`(w₁, w₂, base, cert.space)`. Requires `ExecBoundedExact` access bounds `hspan_acc`
(`SpanAccessHyp`), `hsetup_acc`, and `hstep_acc`; `Fits w₂ w₁` is implicit for non-vacuity. -/
abbrev adjustAndReduceStateTransition {isExact : Bool}
    {C r_ds k_init r_phys base w₁ w₂ srcSpanTime : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : StateTransitionImpl P D w₁ 0 params s₀)
    (L : SubroutineLayout r_ds k_init r_phys) (pWidth : Fin r_phys)
    (hpw_clear : pWidth ∉ [L.pCur, L.p0, L.p1]) (hpw_fr : pWidth ≠ L.pFrontier)
    (srcSpacePhys : Code .exact r_phys)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit_total : Fits w₂ (base + (packedWords cert.space w₁ w₂ + (bidirRegs r_ds C + 1))))
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_inj : ∀ j₁ j₂, P.initParams j₁ = P.initParams j₂ → params j₁ = params j₂)
    (hpar_fr0 : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hsrcSpan : PhysSrcSpanHyp L.pBase L.pFrontier (Fin.snoc L.initPhys pWidth) srcSpacePhys w₂
      base cert.space srcSpanTime (Fin.snoc params w₁))
    (hin_cov : ∀ i, P.input i = true → ∃ p ∈ L.inPairs, p.2 = i)
    (hin_only : ∀ p ∈ L.inPairs, P.input p.2 = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {s} (o), D.valid s o → ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ p ∈ L.outPairs, r₁ p.1 = r₂ p.1) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_fit_w₂ : w₂ < w₁ → ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      cert.argMatch o x.regs → Exec w₁ P.code x y n → ∀ p ∈ L.outPairs, Fits w₂ (y.regs p.1))
    (hspan_acc : SpanAccessHyp P w₁ params)
    (hsetup_acc : ∀ {x₁ y n}, x₁.Bounded w₁ → x₁.regs P.baseReg = 0 →
      x₁.regs P.frontierReg = cert.space → (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ a ∈ (Block.mk 0 cert.space).footprint, x₁.mem a = 0) →
      Exec w₁ P.initSetup x₁ y n → ExecBoundedExact w₁ cert.space P.initSetup x₁ y n)
    (hstep_acc : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o → cert.argMatch o x.regs →
      Exec w₁ P.code x y n → ExecBoundedExact w₁ cert.space P.code x y n) :=
  let inRegs := L.inPairs.map Prod.snd
  let outRegs := L.outPairs.map Prod.fst
  let packed := packedWords cert.space w₁ w₂
  let hfit_end : Fits w₂ (base + packed) := by fits
  let hin_cov' := laneInput_cov_map hin_cov
  let hin_only' := laneInput_only_map hin_only
  let hout_cov' : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂ := fun o _ _ h =>
    hout_cov o _ _ fun p hp => h p.1 (List.mem_map_of_mem hp)
  let hout_fit' : w₂ < w₁ → ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      cert.argMatch o x.regs → Exec w₁ P.code x y n → ∀ i ∈ outRegs, Fits w₂ (y.regs i) :=
    fun hlt {_ _} o {_ _} hr hv ha he _ hi =>
      let ⟨p, hp, hpe⟩ := List.mem_map.mp hi
      hpe ▸ hout_fit_w₂ hlt o hr hv ha he p hp
  let C_adj := adjustStateTransition cert inRegs outRegs hw₂ hC hfit_end hparams_w₁
    hpar_fr0 hin_cov' hin_only' hin_fit_w₂ hout_cov' hout_fit' hspan_acc hsetup_acc hstep_acc
  let L' := liftSubroutineLayoutUniform (3 * C) L pWidth hpw_clear hpw_fr
  reduceStateTransitionBlock exactAdditiveSimExact arity_le_two_exact C_adj L'
    (uniformAllocSpanPhys L' srcSpacePhys)
    (laneArgMatch_of_inPairs cert.encode_matches hin_cov)
    (laneInput_lift_only hin_only)
    (fun o _ _ h => laneDecode_congr_outPairs cert.decode o h)
    (subInitParamsCompat hpar_inj rfl rfl rfl)
    hfit_total (spanTimePhys := srcSpanTime + 20)
    (fun hx hfr hpar => uniformAllocSpanPhys_exec L' srcSpacePhys (by omega) hfit_end hsrcSpan hx
      hfr hpar)
    (fun hx₂ hb₂ _ hpar₂ hz₂ hex => by
      obtain ⟨_, ⟨_, _, hrun⟩, _, _, _, _⟩ := adjustStateTransition_setup_execBounded cert inRegs
        outRegs hw₂ hC hfit_end hparams_w₁ hpar_fr0 hspan_acc hsetup_acc hx₂ hb₂ hpar₂ hz₂
      obtain ⟨rfl, rfl⟩ := hex.unique hrun.toExec
      exact hrun)
    (fun {_ _} o {_ _} hr hv harg hex => by
      obtain ⟨_, _, _, _, hrun, _, _, _, _, _⟩ := adjustStateTransition_step_execBounded cert inRegs
        outRegs hw₂ hC hfit_end.le hin_cov' hin_only' hout_cov' hout_fit' hstep_acc o hr hv harg
      obtain ⟨rfl, rfl⟩ := hex.unique hrun.toExec
      exact hrun)

private theorem setup_execBounded_withWidthRule {isExact : Bool}
    {C r_ds k_init base w₁ w₂ T_w : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds)) (initW : Code .exact 2)
    (hreg : IsRegOnlyCode initW) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hinitW : ∀ x : Data 2, x.Bounded w₂ → ∃ y, ExecWithin w₂ initW x y T_w ∧ y.regs 0 = w₁)
    (hfit_end : Fits w₂ (base + packedWords cert.space w₁ w₂))
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_fr0 : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hspan_acc : SpanAccessHyp P w₁ params)
    (hsetup_acc : ∀ {x₁ y n}, x₁.Bounded w₁ → x₁.regs P.baseReg = 0 →
      x₁.regs P.frontierReg = cert.space → (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ a ∈ (Block.mk 0 cert.space).footprint, x₁.mem a = 0) →
      Exec w₁ P.initSetup x₁ y n → ExecBoundedExact w₁ cert.space P.initSetup x₁ y n)
    {x₂ y : Data (bidirRegs r_ds C)} {n : ℕ} (hx₂ : x₂.Bounded w₂)
    (hb₂ : x₂.regs (subBaseReg r_ds (3 * C)) = base)
    (hfr₂ : x₂.regs (subFrontierReg r_ds (3 * C)) = base + packedWords cert.space w₁ w₂)
    (hpar₂ : ∀ j, x₂.regs (((adjustSubroutineCode isExact C P inRegs outRegs).bindLastInitParam
      initW).initParams j) = params j)
    (hz₂ : ∀ a ∈ (Block.mk base (packedWords cert.space w₁ w₂)).footprint, x₂.mem a = 0)
    (hex : Exec w₂ ((adjustSubroutineCode isExact C P inRegs outRegs).bindLastInitParam
      initW).initSetup x₂ y n) :
    ExecBoundedExact w₂ (base + packedWords cert.space w₁ w₂)
      ((adjustSubroutineCode isExact C P inRegs outRegs).bindLastInitParam initW).initSetup
      x₂ y n := by
  obtain ⟨x', hx', hx'b, _, hb', _, hpar', hz'⟩ :=
    adjustSubroutineCodeWith_bindLastInitParam_setup_args_bounded hreg hinitW hx₂ hb₂ hfr₂ hpar₂ hz₂
  obtain ⟨_, hrun, _, _, _, _⟩ := adjustStateTransition_setup_execBounded cert inRegs outRegs hw₂ hC
    hfit_end hparams_w₁ hpar_fr0 hspan_acc hsetup_acc hx'b hb' hpar' hz'
  obtain ⟨_, _, hall⟩ := hx'.seq hrun
  obtain ⟨rfl, rfl⟩ := hex.unique hall.toExec
  exact hall

/-- Width-rule wrapper composing `StateTransitionImpl.bindLastInitParam` + `adjustStateTransition`
with `RegisterReduce.reduceStateTransitionBlock` on a `k_init`-parameter `SubroutineLayout`
(compatible with the minimum `r_phys = 5`, without needing a 6th physical width register). Takes a
caller-supplied register-only 2-register width rule `initW` (satisfying `hinitW`) and write-free
`r_phys`-register span routine `srcSpacePhys` (executed at width `w₂` per `hsrcSpan :
PhysSrcSpanHyp`; the reduced outer `allocSpan` wraps `srcSpacePhys` with `packedEndWithWidthRule`
rather than compiling `P.allocSpan`), giving tight `spanTime = srcSpanTime + (T_w + 19) + 2`.
Relative to parameter-independent `initW` and `srcSpacePhys`, the compiled `SubroutineCode` is
independent of `(w₁, w₂, base, cert.space)`. Requires `ExecBoundedExact` access bounds `hspan_acc`
(`SpanAccessHyp`), `hsetup_acc`, and `hstep_acc`; `Fits w₂ w₁` is implicit for non-vacuity. -/
abbrev adjustAndReduceStateTransitionWithWidthRule {isExact : Bool}
    {C r_ds k_init r_phys base w₁ w₂ srcSpanTime T_w : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : StateTransitionImpl P D w₁ 0 params s₀)
    (L : SubroutineLayout r_ds k_init r_phys) (initW : Code .exact 2)
    (srcSpacePhys : Code .exact r_phys)
    (hreg : IsRegOnlyCode initW) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hinitW : ∀ x : Data 2, x.Bounded w₂ → ∃ y, ExecWithin w₂ initW x y T_w ∧ y.regs 0 = w₁)
    (hfit_total : Fits w₂ (base + (packedWords cert.space w₁ w₂ + (bidirRegs r_ds C + 1))))
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_inj : ∀ j₁ j₂, P.initParams j₁ = P.initParams j₂ → params j₁ = params j₂)
    (hpar_fr0 : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hsrcSpan : PhysSrcSpanHyp L.pBase L.pFrontier L.initPhys srcSpacePhys w₂ base cert.space
      srcSpanTime params)
    (hin_cov : ∀ i, P.input i = true → ∃ p ∈ L.inPairs, p.2 = i)
    (hin_only : ∀ p ∈ L.inPairs, P.input p.2 = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {s} (o), D.valid s o → ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ p ∈ L.outPairs, r₁ p.1 = r₂ p.1) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_fit_w₂ : w₂ < w₁ → ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      cert.argMatch o x.regs → Exec w₁ P.code x y n → ∀ p ∈ L.outPairs, Fits w₂ (y.regs p.1))
    (hspan_acc : SpanAccessHyp P w₁ params)
    (hsetup_acc : ∀ {x₁ y n}, x₁.Bounded w₁ → x₁.regs P.baseReg = 0 →
      x₁.regs P.frontierReg = cert.space → (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ a ∈ (Block.mk 0 cert.space).footprint, x₁.mem a = 0) →
      Exec w₁ P.initSetup x₁ y n → ExecBoundedExact w₁ cert.space P.initSetup x₁ y n)
    (hstep_acc : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o → cert.argMatch o x.regs →
      Exec w₁ P.code x y n → ExecBoundedExact w₁ cert.space P.code x y n) :=
  let inRegs := L.inPairs.map Prod.snd
  let outRegs := L.outPairs.map Prod.fst
  let packed := packedWords cert.space w₁ w₂
  let hfit_end : Fits w₂ (base + packed) := by fits
  let hin_cov' := laneInput_cov_map hin_cov
  let hin_only' := laneInput_only_map hin_only
  let hout_cov' : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂ := fun o _ _ h =>
    hout_cov o _ _ fun p hp => h p.1 (List.mem_map_of_mem hp)
  let hout_fit' : w₂ < w₁ → ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      cert.argMatch o x.regs → Exec w₁ P.code x y n → ∀ i ∈ outRegs, Fits w₂ (y.regs i) :=
    fun hlt {_ _} o {_ _} hr hv ha he _ hi =>
      let ⟨p, hp, hpe⟩ := List.mem_map.mp hi
      hpe ▸ hout_fit_w₂ hlt o hr hv ha he p hp
  let hdisj := subWidthReg_disjoint r_ds (3 * C)
  let C_bind := (adjustStateTransition cert inRegs outRegs hw₂ hC hfit_end hparams_w₁ hpar_fr0
      hin_cov' hin_only' hin_fit_w₂ hout_cov' hout_fit' hspan_acc hsetup_acc
      hstep_acc).bindLastInitParam
    initW (fun x hx => let ⟨y, hy, hy0⟩ := hinitW x hx
      ⟨y, hy, execWithin_mem_eq_of_isRegOnlyCode hreg hy, hy0⟩)
    (by simpa only [adjustSubroutineCode, adjustSubroutineCodeWith, uniformInitParams,
      Fin.snoc_last] using hdisj.1)
    (by simpa only [adjustSubroutineCode, adjustSubroutineCodeWith, uniformInitParams,
      Fin.snoc_last] using hdisj.2.1)
    (fun j => by simpa only [adjustSubroutineCode, adjustSubroutineCodeWith, uniformInitParams,
      Fin.snoc_last, Fin.snoc_castSucc] using hdisj.2.2 (P.initParams j))
  let L' := liftSubroutineLayout (3 * C) L
  reduceStateTransitionBlock exactAdditiveSimExact arity_le_two_exact C_bind L'
    (uniformAllocSpanPhysWithWidthRule L' initW srcSpacePhys)
    (laneArgMatch_of_inPairs cert.encode_matches hin_cov)
    (laneInput_lift_only hin_only)
    (fun o _ _ h => laneDecode_congr_outPairs cert.decode o h)
    ((subInitParamsCompat (w₁ := w₁) hpar_inj rfl rfl rfl).bindLastInitParam initW)
    hfit_total (spanTimePhys := srcSpanTime + (T_w + 19))
    (fun hx hfr hpar => uniformAllocSpanPhysWithWidthRule_exec L' initW srcSpacePhys hreg
      (by omega) hinitW hfit_end hsrcSpan hx hfr hpar)
    (fun hx₂ hb₂ hfr₂ hpar₂ hz₂ hex => by
      exact setup_execBounded_withWidthRule cert inRegs outRegs initW hreg hw₂ hC hinitW
        hfit_end hparams_w₁ hpar_fr0 hspan_acc hsetup_acc hx₂ hb₂ hfr₂ hpar₂ hz₂ hex)
    (fun {_ _} o {_ _} hr hv harg hex => by
      obtain ⟨_, _, _, _, hrun, _, _, _, _, _⟩ := adjustStateTransition_step_execBounded cert inRegs
        outRegs hw₂ hC hfit_end.le hin_cov' hin_only' hout_cov' hout_fit' hstep_acc o hr hv harg
      obtain ⟨rfl, rfl⟩ := hex.unique hrun.toExec
      exact hrun)

end Cslib.DataStructure.WordRAM.WordSize

end
