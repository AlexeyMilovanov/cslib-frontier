/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.BoundedDist
public import CslibFrontier.DataStructure.WordRAM.RegisterReduce
public import CslibFrontier.DataStructure.WordRAM.Randomized.StateTransition
public import CslibFrontier.DataStructure.WordRAM.Randomized.ObliviousSequence

import CslibFrontier.Computability.WordRAM.RegisterReduceRand
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases

/-!
# Randomized Register-Count Reductions for Fixed-Memory Word-RAM Data Structures

This file extends `CslibFrontier.DataStructure.WordRAM.RegisterReduce` to randomized fixed-memory
Word-RAM data structures using the core distributional lifting theorem
`compileCode_execCodeDistBounded`:

1. **Distributional bridge (`wrapBody_execCodeDistBounded`):** Lifts `ExecCodeDistBounded` across
   the doorstep entry/exit wrapper `wrapBody`, scaling expected time by `dilation = 14` plus
   `callOverhead inPairs.length outPairs.length`.
2. **Fixed-memory `Randomized.StateTransitionImpl` (`reduceRandStateTransition`):** Preserves
   `Seed`, `seedLaw`, `seedSlack`, and `singleState` verbatim while absorbing `r_ds + 1` parked
   register and doorstep slots into `space' = C.space + (r_ds + 1)` and collapsing persistent
   registers to `L.pBase`.
3. **Fixed-memory `Randomized.ObliviousSequenceImpl` (`ExecStepsBounded`,
   `reduceObliviousSequence`):** Instantiates `Randomized.ExecStepsBy` at `ExecCodeDistBounded` and
   lifts multi-step executions while preserving `S.Contract` verbatim.

## Main definitions

* `Cslib.DataStructure.WordRAM.RegisterReduce.reduceRandStateTransition`: reduction for
  fixed-memory `Randomized.StateTransitionImpl`.
* `Cslib.DataStructure.WordRAM.RegisterReduce.ExecStepsBounded`: `L_addr`-bounded specialization of
  `Randomized.ExecStepsBy`.
* `Cslib.DataStructure.WordRAM.RegisterReduce.reduceObliviousSequence`: reduction for fixed-memory
  `Randomized.ObliviousSequenceImpl`.

## Main results

* `Cslib.DataStructure.WordRAM.RegisterReduce.wrapBody_execCodeDistBounded`: distributional lifting
  through `wrapBody`.
-/

public section

namespace Cslib.DataStructure.WordRAM.RegisterReduce

open Cslib.WordRAM Cslib.WordRAM.RegisterReduce Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.DataStructure.WordRAM
open Cslib.DataStructure.SeedCoupled (CoupledState LatentState StepOutcome SeqOutcome)
open Cslib.DataStructure.WordRAM.Randomized (ExecSteps ExecStepsBy)
open scoped ENNReal

universe u v z

private theorem compileCode_rename_execCodeDist {B : Basis} {r r_phys w base L : ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    (hw : subWidth = true → WidthSuccSpec B w)
    {p0 p1 pBase : Fin r_phys} (h01 : p0 ≠ p1) (h0b : p0 ≠ pBase) (h1b : p1 ≠ pBase)
    (hlay : FitsLayout r (targetWidth subWidth w) base 1 (r + 1) L)
    {initRegs : Fin r_phys → ℕ} (hb : initRegs pBase = base)
    {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞}
    (h : ExecCodeDistBounded w L c x μ T) :
    ExecCodeDist (targetWidth subWidth w)
      ((compileCode φ subWidth 1 (r + 1) c).rename (coreMap p0 p1 pBase))
      ⟨clearCoreRegs p0 p1 initRegs, embMem base 1 (r + 1) 0 x⟩
      (μ.map fun y => ⟨clearCoreRegs p0 p1 initRegs, embMem base 1 (r + 1) 0 y⟩)
      ((dilation : ℝ≥0∞) * T) := by
  let zMid : Data r_phys := ⟨clearCoreRegs p0 p1 initRegs, embMem base 1 (r + 1) 0 x⟩
  have hc := (compileCode_execCodeDistBounded φ hArity hw hlay (door := 0) h).toExecCodeDist
  have hc' : ExecCodeDist (targetWidth subWidth w) (compileCode φ subWidth 1 (r + 1) c)
      (zMid.comap (coreMap p0 p1 pBase)) (μ.map (emb base 1 (r + 1) 0))
      ((dilation : ℝ≥0∞) * T) := by
    simpa only [zMid, coreMap_comap_clear h01 h0b h1b hb] using hc
  refine (hc'.rename (coreMap_injective h01 h0b h1b)).congr_dist ?_ le_rfl
  rw [PMF.map_comp]
  exact congrArg (PMF.map · μ) (funext fun y => coreMap_extend_clear h01 h0b h1b hb _ y)

/-- Compositional access-bounded distributional lifting through `wrapBody` (non-vacuous at any
`L ≤ 2 ^ w`). -/
theorem wrapBody_execCodeDistBounded {B : Basis} {r r_phys w L base : ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    (hw : subWidth = true → WidthSuccSpec B w)
    {p0 p1 pBase : Fin r_phys} (h01 : p0 ≠ p1) (h0b : p0 ≠ pBase) (h1b : p1 ≠ pBase)
    (hlay : FitsLayout r (targetWidth subWidth w) base 1 (r + 1) L)
    (inPairs : List (Fin r_phys × Fin r)) (outPairs : List (Fin r × Fin r_phys))
    (hout_ne : ∀ p ∈ outPairs, p.2 ≠ pBase)
    {c : Code B r} {z : Data r_phys} {μ : PMF (Data r)} {T : ℝ≥0∞} (hb : z.regs pBase = base)
    (hagree : ∀ p₁ ∈ inPairs, ∀ p₂ ∈ inPairs, p₁.2 = p₂.2 → z.regs p₁.1 = z.regs p₂.1)
    (h : ExecCodeDistBounded w L c (updateVirtRegs inPairs z.regs (decodePhys base r z)) μ T) :
    ExecCodeDist (targetWidth subWidth w)
      (wrapBody φ subWidth p0 p1 pBase inPairs outPairs c)
      z (μ.map (exitData base p0 p1 outPairs z.regs))
      ((callOverhead inPairs.length outPairs.length : ℝ≥0∞) + (dilation : ℝ≥0∞) * T) := by
  have hL : base + (r + 1) ≤ targetBound base (r + 1) L := Nat.le_max_left _ _
  have h1 := ExecCodeDist.of_exec
    (parkPairs_execBoundedExact φ h01 h0b h1b hlay.base_add_fits hL inPairs z hb hagree).toExec
  have h2 := compileCode_rename_execCodeDist φ hArity hw h01 h0b h1b hlay hb h
  have h23 := h2.seq_const
    (μ₂ := fun u => PMF.pure ⟨unparkPairsRegs base p0 u.mem outPairs u.regs, u.mem⟩)
    (T₂ := fun _ => (unparkSteps outPairs.length : ℝ≥0∞))
    (fun u hu => by
      supp_cases hu with ⟨y, _, rfl⟩
      exact ExecCodeDist.of_exec (unparkPairs_execBoundedExact φ h0b hlay.base_add_fits hL
        outPairs hout_ne _ (by simp [clearCoreRegs, h1b.symm, h0b.symm, hb])).toExec)
    (fun _ _ => le_rfl)
  refine (h1.seq_pure h23).congr_dist (by rw [PMF.bind_map]; rfl) ?_
  simp only [callOverhead, Nat.cast_add]
  exact le_of_eq (by ac_rfl)

/-! ## §1. Fixed-memory randomized `StateTransitionImpl` -/

private theorem randSub_setup_exec_gen {B : Basis} {r_ds k_init r_phys w L_addr base space : ℕ}
    {α : Type*} {params : Fin k_init → ℕ} {setupTime : ℝ≥0∞}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (P : SubroutineCode B r_ds k_init) (L : SubroutineLayout r_ds k_init r_phys)
    (allocSpanPhys : Code B r_phys) (hbf : P.baseReg ≠ P.frontierReg)
    (hcompat : InitParamsCompat P base space params)
    (hlay : FitsLayout r_ds w base 1 (r_ds + 1) L_addr)
    (hfit_end : Fits w (base + (space + (r_ds + 1))))
    (getData : α → Data r_ds) (Propν : Data r_ds → PMF α → Prop)
    (hsetup_bdd : ∀ {x₁ : Data r_ds},
      x₁.Bounded w → x₁.regs P.baseReg = base → x₁.regs P.frontierReg = base + space →
      (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ a ∈ (Block.mk base space).footprint, x₁.mem a = 0) →
      ∃ ν₀ : PMF α, ExecCodeDistBounded w L_addr P.initSetup x₁ (ν₀.map getData) setupTime ∧
        Propν x₁ ν₀ ∧
        ∀ a ∈ ν₀.support, (getData a).Bounded w ∧ (getData a).regs P.frontierReg = base + space ∧
          Modifies (Block.mk base space).footprint x₁.mem (getData a).mem)
    {x₂ : Data r_phys} (hx₂ : x₂.Bounded w) (hb₂ : x₂.regs L.pBase = base)
    (hfr₂ : x₂.regs L.pFrontier = base + (space + (r_ds + 1)))
    (hpar₂ : ∀ j, x₂.regs (L.initPhys j) = params j)
    (hz₂ : ∀ a ∈ (Block.mk base (space + (r_ds + 1))).footprint, x₂.mem a = 0) :
    let x₃ := (x₂.set L.p0 (r_ds + 1)).set L.pFrontier (base + space)
    let xVirt := updateVirtRegs (initPairs P L) x₃.regs (decodePhys base r_ds x₂)
    let mkOut := mkSetupOut P L base space x₃.regs
    ∃ ν₀ : PMF α,
      ExecCodeDist w (reduceSubroutineCode φ P L allocSpanPhys).initSetup x₂
        (ν₀.map (mkOut ∘ getData))
        ((initSetupOverhead k_init : ℝ≥0∞) + (dilation : ℝ≥0∞) * setupTime) ∧
      Propν xVirt ν₀ ∧
      ∀ a ∈ ν₀.support, (mkOut (getData a)).Bounded w ∧
        (mkOut (getData a)).regs L.pBase = base ∧
        (mkOut (getData a)).regs L.pFrontier = base + (space + (r_ds + 1)) ∧
        (mkOut (getData a)).mem base = 0 ∧
        Modifies (Block.mk base (space + (r_ds + 1))).footprint x₂.mem (mkOut (getData a)).mem := by
  obtain ⟨hpre, hx₃_bdd, hx₃_b, hxV_bdd, hxV_b, hxV_fr, hxV_par, hxV_z, hmod_pre⟩ :=
    setup_prefix_exec φ P L hbf hcompat hx₂ hb₂ hfr₂ hpar₂ hz₂
  obtain ⟨ν₀, hsetup, hprop, hsupp⟩ := hsetup_bdd hxV_bdd hxV_b hxV_fr hxV_par hxV_z
  let x₃ := (x₂.set L.p0 (r_ds + 1)).set L.pFrontier (base + space)
  let mkOut := mkSetupOut P L base space x₃.regs
  have hmid := compileCode_rename_execCodeDist φ hArity (subWidth := false) (fun h => by cases h)
    L.p0_ne_p1 L.p0_ne_pBase L.p1_ne_pBase hlay hx₃_b hsetup
  let sufStep (u : Data r_phys) : Data r_phys :=
    let r₁ := unparkPairsRegs base L.p0 u.mem [(P.frontierReg, L.pFrontier)] u.regs
    ⟨Function.update (Function.update r₁ L.p0 (r_ds + 1)) L.pFrontier
      (base + (space + (r_ds + 1))), u.mem⟩
  have hsuf_dist := hmid.seq_const (μ₂ := fun u => PMF.pure (sufStep u))
    (T₂ := fun _ => ((unparkSteps 1 + 2 : ℕ) : ℝ≥0∞))
    (fun u hu => by
      supp_cases hu with ⟨y, hy, rfl⟩
      rcases hy with ⟨a, ha, rfl⟩
      exact ExecCodeDist.of_exec
        (setup_suffix_exec φ P L hfit_end x₃.regs hx₃_b (getData a) (hsupp a ha).2.1).1.toExec)
    (fun _ _ => le_rfl)
  refine ⟨ν₀, ((ExecCodeDist.of_exec hpre.toExec).seq_pure hsuf_dist).congr_dist
    (by simp only [PMF.bind_map, PMF.map_comp]; rfl)
    (by simp only [initSetupOverhead, Nat.cast_add]; exact le_of_eq (by ac_rfl)), hprop,
    fun a ha => ?_⟩
  obtain ⟨hb_a, hfr_a, hmod_a⟩ := hsupp a ha
  have hsuf := setup_suffix_exec φ P L hfit_end x₃.regs hx₃_b (getData a) hfr_a
  have hmod_all := hmod_pre.trans (embMem_modifies (r := r_ds) (off := 1) (slots := r_ds + 1)
    (door := 0) hmod_a)
  rw [Finset.union_self] at hmod_all
  exact ⟨mkSetupOut_bounded P L hfit_end hx₃_bdd.1 hb_a, hsuf.2.1, hsuf.2.2.1,
    embMem_door (by omega) (by omega) (getData a), hmod_all⟩

private theorem randSub_setup_exec {B : Basis} {r_ds k_init r_phys w L_addr base : ℕ}
    {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : Randomized.StateTransitionImpl P D w base params s₀)
    (L : SubroutineLayout r_ds k_init r_phys) (allocSpanPhys : Code B r_phys)
    (hcompat : InitParamsCompat P base C.space params)
    (hlay : FitsLayout r_ds w base 1 (r_ds + 1) L_addr)
    (hfit_end : Fits w (base + (C.space + (r_ds + 1))))
    (hsetup_bdd : ∀ {x₁ : Data r_ds},
      x₁.Bounded w → x₁.regs P.baseReg = base → x₁.regs P.frontierReg = base + C.space →
      (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ a ∈ (Block.mk base C.space).footprint, x₁.mem a = 0) →
      ∃ ν₀ : PMF (C.Seed × Data r_ds),
        ExecCodeDistBounded w L_addr P.initSetup x₁ (ν₀.map Prod.snd) C.setupTime ∧
        (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ) ∧
        ∀ p ∈ ν₀.support,
          p.2.regs P.frontierReg = base + C.space ∧ C.rep p.1 s₀ p.2 ∧
          C.potential p.1 p.2 ≤ C.initPotential ∧
          Modifies (Block.mk base C.space).footprint x₁.mem p.2.mem)
    {x₂ : Data r_phys} (hx₂ : x₂.Bounded w) (hb₂ : x₂.regs L.pBase = base)
    (hfr₂ : x₂.regs L.pFrontier = base + (C.space + (r_ds + 1)))
    (hpar₂ : ∀ j, x₂.regs (L.initPhys j) = params j)
    (hz₂ : ∀ a ∈ (Block.mk base (C.space + (r_ds + 1))).footprint, x₂.mem a = 0) :
    ∃ ν₀' : PMF (C.Seed × Data r_phys),
      ExecCodeDist w (reduceSubroutineCode φ P L allocSpanPhys).initSetup x₂
        (ν₀'.map Prod.snd)
        ((initSetupOverhead k_init : ℝ≥0∞) + (dilation : ℝ≥0∞) * C.setupTime) ∧
      (∀ θ, (ν₀'.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ) ∧
      ∀ p ∈ ν₀'.support,
        p.2.regs L.pFrontier = base + (C.space + (r_ds + 1)) ∧ subRep L (C.rep p.1) w base s₀ p.2 ∧
        dilation * C.potential p.1 (decodePhys base r_ds p.2) ≤ dilation * C.initPotential ∧
        Modifies (Block.mk base (C.space + (r_ds + 1))).footprint x₂.mem p.2.mem := by
  obtain ⟨ν₀, hex, ⟨hseed, hrep⟩, hmk⟩ := randSub_setup_exec_gen φ hArity P L allocSpanPhys
    (base_ne_frontier_of_clear_nodup C.clear_nodup) hcompat hlay hfit_end Prod.snd
    (fun _ ν => (∀ θ, (ν.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ) ∧
      ∀ p ∈ ν.support, C.rep p.1 s₀ p.2 ∧ C.potential p.1 p.2 ≤ C.initPotential)
    (fun hx hb hfr hpar hz => by
      obtain ⟨ν, he, hs, hp⟩ := hsetup_bdd hx hb hfr hpar hz
      exact ⟨ν, he, ⟨hs, fun p h => ⟨(hp p h).2.1, (hp p h).2.2.1⟩⟩,
        fun p h => ⟨C.bounded (hp p h).2.1, (hp p h).1, (hp p h).2.2.2⟩⟩)
    hx₂ hb₂ hfr₂ hpar₂ hz₂
  let x₃ := (x₂.set L.p0 (r_ds + 1)).set L.pFrontier (base + C.space)
  refine ⟨ν₀.map fun p => (p.1, mkSetupOut P L base C.space x₃.regs p.2),
    by simpa only [PMF.map_comp, Function.comp_def] using hex,
    fun θ => by simpa [PMF.map_comp, Function.comp_def] using hseed θ, fun p hp => ?_⟩
  supp_cases hp with ⟨⟨θ, y⟩, hpy, rfl⟩
  obtain ⟨hb, hbase, hfr, hdoor, hmod⟩ := hmk (θ, y) hpy
  obtain ⟨hr, hpot⟩ := hrep (θ, y) hpy
  exact ⟨hfr, ⟨hb, hbase, hdoor, by simpa only [mkSetupOut, decodePhys_embMem] using hr⟩,
    by simpa only [mkSetupOut, decodePhys_embMem] using Nat.mul_le_mul_left dilation hpot, hmod⟩

private theorem randSub_step_exec {B : Basis} {r_ds k_init r_phys w L_addr base : ℕ}
    {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : Randomized.StateTransitionImpl P D w base params s₀)
    (L : SubroutineLayout r_ds k_init r_phys) (allocSpanPhys : Code B r_phys)
    (hin_only : ∀ p ∈ L.inPairs, P.input p.2 = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ p ∈ L.outPairs, r₁ p.1 = r₂ p.1) → C.decode o r₁ = C.decode o r₂)
    (hlay : FitsLayout r_ds w base 1 (r_ds + 1) L_addr)
    (hstep_bdd : ∀ (o : D.Op) (ν : PMF (CoupledState C.Seed D.State (Data r_ds))),
      (C.singleState → ∃ s, ∀ t ∈ ν.support, t.state = s) →
      (∀ θ, (ν.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw θ) →
      (∀ t ∈ ν.support, D.valid t.state o ∧ C.rep t.seed t.state t.data ∧
        C.argMatch o t.data.regs) →
      ∃ (μ_step :
          CoupledState C.Seed D.State (Data r_ds) → PMF (CoupledState C.Seed D.State (Data r_ds)))
        (T_step : CoupledState C.Seed D.State (Data r_ds) → ℝ≥0∞),
        (∀ t ∈ ν.support,
          ExecCodeDistBounded w L_addr P.code t.data ((μ_step t).map CoupledState.data) (T_step t) ∧
          ∀ q ∈ (μ_step t).support,
            ∃ a : D.Result o, D.step t.state o q.state a ∧ C.decode o q.data.regs = some a ∧
              C.rep q.seed q.state q.data ∧
              Modifies (Block.mk base C.space).footprint t.data.mem q.data.mem) ∧
        (∀ θ', ((ν.bind μ_step).map CoupledState.seed) θ' ≤ C.seedSlack * C.seedLaw θ') ∧
        (C.singleState → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
        (∑' t, ν t * (T_step t + ∑' q, μ_step t q * (C.potential q.seed q.data : ℝ≥0∞))) ≤
          ∑' t, ν t * ((C.charge t.state o : ℝ≥0∞) + (C.potential t.seed t.data : ℝ≥0∞)))
    (o : D.Op) (ν' : PMF (CoupledState C.Seed D.State (Data r_phys)))
    (hsingle' : C.singleState → ∃ s, ∀ t ∈ ν'.support, t.state = s)
    (hseed' : ∀ θ, (ν'.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw θ)
    (hsupp' : ∀ t ∈ ν'.support, D.valid t.state o ∧ subRep L (C.rep t.seed) w base t.state t.data ∧
      argMatchPhys L.inPairs C.argMatch o t.data.regs) :
    let ov := callOverhead L.inPairs.length L.outPairs.length
    ∃ (μ' :
        CoupledState C.Seed D.State (Data r_phys) → PMF (CoupledState C.Seed D.State (Data r_phys)))
      (T' : CoupledState C.Seed D.State (Data r_phys) → ℝ≥0∞),
      (∀ t ∈ ν'.support,
        ExecCodeDist w (reduceSubroutineCode φ P L allocSpanPhys).code t.data
          ((μ' t).map CoupledState.data) (T' t) ∧
        ∀ q ∈ (μ' t).support,
          ∃ a : D.Result o, D.step t.state o q.state a ∧
            decodeOutPhys L.outPairs C.decode o q.data.regs = some a ∧
            subRep L (C.rep q.seed) w base q.state q.data ∧
            Modifies (Block.mk base (C.space + (r_ds + 1))).footprint t.data.mem q.data.mem) ∧
      (∀ θ', ((ν'.bind μ').map CoupledState.seed) θ' ≤ C.seedSlack * C.seedLaw θ') ∧
      (C.singleState → ∃ s', ∀ q ∈ (ν'.bind μ').support, q.state = s') ∧
      (∑' t, ν' t * (T' t + ∑' q, μ' t q *
          ((dilation * C.potential q.seed (decodePhys base r_ds q.data) : ℕ) : ℝ≥0∞))) ≤
        ∑' t, ν' t * (((dilation * C.charge t.state o + ov : ℕ) : ℝ≥0∞) +
          ((dilation * C.potential t.seed (decodePhys base r_ds t.data) : ℕ) : ℝ≥0∞)) := by
  let lower (t' : CoupledState C.Seed D.State (Data r_phys)) :
      CoupledState C.Seed D.State (Data r_ds) :=
    ⟨t'.seed, t'.state, updateVirtRegs L.inPairs t'.data.regs (decodePhys base r_ds t'.data)⟩
  let ν := ν'.map lower
  have hlow_rep : ∀ t' ∈ ν'.support, C.rep t'.seed t'.state (lower t').data ∧
      C.potential t'.seed (lower t').data = C.potential t'.seed (decodePhys base r_ds t'.data) := by
    intro t' ht'
    have hr := (hsupp' t' ht').2.1
    have hreg : ∀ i, P.input i = false →
        (lower t').data.regs i = (decodePhys base r_ds t'.data).regs i :=
      fun _ hi => updateVirtRegs_of_not_input hin_only t'.data.regs _ hi
    exact ⟨C.rep_supported hreg (fun _ _ => rfl)
        (updateVirtRegs_bounded L.inPairs hr.1.1 (decodePhys_bounded (base := base) hr.1))
        hr.2.2.2,
      C.potential_supported hreg (fun _ _ => rfl) hr.2.2.2⟩
  obtain ⟨μ_step, T_step, hstep, hseed, hsingle, hamort⟩ := hstep_bdd o ν
    (fun hs => let ⟨s, h⟩ := hsingle' hs; ⟨s, fun t ht => by
      supp_cases ht [ν] with ⟨t', ht', rfl⟩
      exact h t' ht'⟩)
    (fun θ => by simpa [ν, PMF.map_comp, Function.comp_def] using hseed' θ)
    (fun t ht => by
      supp_cases ht [ν] with ⟨t', ht', rfl⟩
      exact ⟨(hsupp' t' ht').1, (hlow_rep t' ht').1,
        updateVirtRegs_argMatch (hsupp' t' ht').2.2 L.in_dst_nodup _⟩)
  let liftQ (t' : CoupledState C.Seed D.State (Data r_phys))
      (q : CoupledState C.Seed D.State (Data r_ds)) :
      CoupledState C.Seed D.State (Data r_phys) :=
    ⟨q.seed, q.state, exitData base L.p0 L.p1 L.outPairs t'.data.regs q.data⟩
  let μ' (t' : CoupledState C.Seed D.State (Data r_phys)) := (μ_step (lower t')).map (liftQ t')
  let ov : ℝ≥0∞ := (callOverhead L.inPairs.length L.outPairs.length : ℝ≥0∞)
  let T' (t' : CoupledState C.Seed D.State (Data r_phys)) : ℝ≥0∞ :=
    ov + dilation * T_step (lower t')
  refine ⟨μ', T', fun t' ht' => ?_, fun θ' => ?_, fun hs => ?_, ?_⟩
  · have hr := (hsupp' t' ht').2.1
    obtain ⟨hcd, hq⟩ := hstep (lower t') ((PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩)
    have hwcd0 := wrapBody_execCodeDistBounded φ hArity (subWidth := false) (fun h => by cases h)
      L.p0_ne_p1 L.p0_ne_pBase L.p1_ne_pBase hlay L.inPairs L.outPairs L.out_ne_base hr.2.1
      (fun _ h₁ _ h₂ heq => by rw [List.inj_on_of_nodup_map L.in_dst_nodup h₁ h₂ heq]) hcd
    change ExecCodeDist w (wrapBody φ false L.p0 L.p1 L.pBase L.inPairs L.outPairs P.code)
      _ _ _ at hwcd0
    have hwcd : ExecCodeDist w (reduceSubroutineCode φ P L allocSpanPhys).code t'.data
        ((μ' t').map CoupledState.data) (T' t') := by
      simpa only [reduceSubroutineCode, μ', liftQ, ov, T', PMF.map_comp, Function.comp_def] using
        hwcd0
    refine ⟨hwcd, fun q' hq' => ?_⟩
    supp_cases hq' [μ'] with ⟨q, hqm, rfl⟩
    obtain ⟨a, hs_step, hdec, hrep_q, hmod_q⟩ := hq q hqm
    have hmod' : Modifies (Block.mk base C.space).footprint
        (decodePhys base r_ds t'.data).mem q.data.mem := hmod_q
    exact ⟨a, hs_step,
      decodeOutPhys_exitData L.out_nodup hout_cov base t'.data.regs o q.data ▸ hdec,
      ⟨exitData_bounded base L.p0 L.p1 hlay.base_add_fits _ hr.1.1 (C.bounded hrep_q),
        exitData_base L.p0_ne_pBase L.p1_ne_pBase _ L.out_ne_base hr.2.1 q.data,
        exitData_door base L.p0 L.p1 _ _ q.data, by rwa [decodePhys_exitData]⟩,
      embMem_decodePhys hr.2.2.1 ▸ embMem_modifies (r := r_ds) (off := 1) (slots := r_ds + 1)
        (door := 0) hmod'⟩
  · simpa [ν, μ', liftQ, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def] using hseed θ'
  · obtain ⟨s', hs'⟩ := hsingle hs
    refine ⟨s', fun q' hq' => ?_⟩
    supp_cases hq' with ⟨t', ht', hqt'⟩
    supp_cases hqt' [μ'] with ⟨q, hqm, rfl⟩
    exact hs' q ((PMF.mem_support_bind_iff ..).mpr
      ⟨lower t', (PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩, hqm⟩)
  · let d : ℝ≥0∞ := dilation
    let f (t : CoupledState C.Seed D.State (Data r_ds)) : ℝ≥0∞ :=
      T_step t + ∑' q, μ_step t q * (C.potential q.seed q.data : ℝ≥0∞)
    let g (t : CoupledState C.Seed D.State (Data r_ds)) : ℝ≥0∞ :=
      (C.charge t.state o : ℝ≥0∞) + (C.potential t.seed t.data : ℝ≥0∞)
    have hlhs : (∑' t', ν' t' * (T' t' + ∑' q', μ' t' q' *
        ((dilation * C.potential q'.seed (decodePhys base r_ds q'.data) : ℕ) : ℝ≥0∞))) =
        d * (∑' t, ν t * f t) + ov := by
      have hcongr : ∀ t', T' t' + ∑' q', μ' t' q' *
          ((dilation * C.potential q'.seed (decodePhys base r_ds q'.data) : ℕ) : ℝ≥0∞) =
          d * f (lower t') + ov := fun t' => by
        have hq := Cslib.Probability.PMF.tsum_mul_affine (μ_step (lower t'))
          (fun q => (C.potential q.seed q.data : ℝ≥0∞)) d 0
        simp only [add_zero] at hq
        simp only [μ', liftQ, Cslib.Probability.PMF.tsum_map_mul, decodePhys_exitData,
          Nat.cast_mul, hq, T', f, d]
        ring
      simp_rw [hcongr, Cslib.Probability.PMF.tsum_mul_affine, ν,
        Cslib.Probability.PMF.tsum_map_mul]
    have hrhs : d * (∑' t, ν t * g t) + ov = ∑' t', ν' t' *
        (((dilation * C.charge t'.state o + callOverhead L.inPairs.length L.outPairs.length : ℕ) :
          ℝ≥0∞) + ((dilation * C.potential t'.seed
            (decodePhys base r_ds t'.data) : ℕ) : ℝ≥0∞)) := by
      rw [Cslib.Probability.PMF.tsum_map_mul (p := ν') (g := lower),
        ← Cslib.Probability.PMF.tsum_mul_affine]
      exact Cslib.Probability.PMF.tsum_mul_congr_support ν' fun t' ht' => by
        simp only [g, d, ov, lower, (hlow_rep t' ht').2, Nat.cast_add, Nat.cast_mul]
        ring
    rw [hlhs, ← hrhs]
    exact add_le_add_left (mul_le_mul_right hamort d) ov

/-- Reduce a fixed-memory `Randomized.StateTransitionImpl` onto layout `L` (`1` persistent register
`L.pBase`, capacity `C.space + (r_ds + 1)`), preserving `Seed`, `seedLaw`, `seedSlack`, and
`singleState` exactly under `L_addr`-bounded distributional executions (`ExecCodeDistBounded`). -/
@[expose]
noncomputable def reduceRandStateTransition {B : Basis}
    {r_ds k_init r_phys w L_addr base spanTimePhys : ℕ}
    {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : Randomized.StateTransitionImpl P D w base params s₀)
    (L : SubroutineLayout r_ds k_init r_phys) (allocSpanPhys : Code B r_phys)
    (hin_cov : ∀ o (rv : Fin r_ds → ℕ),
      (∀ p ∈ L.inPairs, rv p.2 = C.encode o p.2) → C.argMatch o rv)
    (hin_only : ∀ p ∈ L.inPairs, P.input p.2 = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ p ∈ L.outPairs, r₁ p.1 = r₂ p.1) → C.decode o r₁ = C.decode o r₂)
    (hcompat : InitParamsCompat P base C.space params)
    (hlay : FitsLayout r_ds w base 1 (r_ds + 1) L_addr)
    (hfit_end : Fits w (base + (C.space + (r_ds + 1))))
    (hspan : ∀ {x : Data r_phys}, x.Bounded w → x.regs L.pFrontier = base →
      (∀ j, x.regs (L.initPhys j) = params j) →
      ∃ x₁, ExecWithin w allocSpanPhys x x₁ spanTimePhys ∧ x₁.mem = x.mem ∧
        x₁.regs L.pBase = base ∧ x₁.regs L.pFrontier = base + C.space ∧
        (∀ j, x₁.regs (L.initPhys j) = params j))
    (hsetup_bdd : ∀ {x₁ : Data r_ds},
      x₁.Bounded w → x₁.regs P.baseReg = base → x₁.regs P.frontierReg = base + C.space →
      (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ a ∈ (Block.mk base C.space).footprint, x₁.mem a = 0) →
      ∃ ν₀ : PMF (C.Seed × Data r_ds),
        ExecCodeDistBounded w L_addr P.initSetup x₁ (ν₀.map Prod.snd) C.setupTime ∧
        (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ) ∧
        ∀ p ∈ ν₀.support,
          p.2.regs P.frontierReg = base + C.space ∧ C.rep p.1 s₀ p.2 ∧
          C.potential p.1 p.2 ≤ C.initPotential ∧
          Modifies (Block.mk base C.space).footprint x₁.mem p.2.mem)
    (hstep_bdd : ∀ (o : D.Op) (ν : PMF (CoupledState C.Seed D.State (Data r_ds))),
      (C.singleState → ∃ s, ∀ t ∈ ν.support, t.state = s) →
      (∀ θ, (ν.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw θ) →
      (∀ t ∈ ν.support, D.valid t.state o ∧ C.rep t.seed t.state t.data ∧
        C.argMatch o t.data.regs) →
      ∃ (μ_step :
          CoupledState C.Seed D.State (Data r_ds) → PMF (CoupledState C.Seed D.State (Data r_ds)))
        (T_step : CoupledState C.Seed D.State (Data r_ds) → ℝ≥0∞),
        (∀ t ∈ ν.support,
          ExecCodeDistBounded w L_addr P.code t.data ((μ_step t).map CoupledState.data) (T_step t) ∧
          ∀ q ∈ (μ_step t).support,
            ∃ a : D.Result o, D.step t.state o q.state a ∧ C.decode o q.data.regs = some a ∧
              C.rep q.seed q.state q.data ∧
              Modifies (Block.mk base C.space).footprint t.data.mem q.data.mem) ∧
        (∀ θ', ((ν.bind μ_step).map CoupledState.seed) θ' ≤ C.seedSlack * C.seedLaw θ') ∧
        (C.singleState → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
        (∑' t, ν t * (T_step t + ∑' q, μ_step t q * (C.potential q.seed q.data : ℝ≥0∞))) ≤
          ∑' t, ν t * ((C.charge t.state o : ℝ≥0∞) + (C.potential t.seed t.data : ℝ≥0∞))) :
    Randomized.StateTransitionImpl (reduceSubroutineCode φ P L allocSpanPhys)
      D w base params s₀ where
  Seed := C.Seed
  seedLaw := C.seedLaw
  seedSlack := C.seedSlack
  seedSlack_ne_top := C.seedSlack_ne_top
  space := C.space + (r_ds + 1)
  spanTime := spanTimePhys + 2
  setupTime := (initSetupOverhead k_init : ℝ≥0∞) + (dilation : ℝ≥0∞) * C.setupTime
  initPotential := dilation * C.initPotential
  charge s o := dilation * C.charge s o + callOverhead L.inPairs.length L.outPairs.length
  rep θ := subRep L (C.rep θ) w base
  potential θ z := dilation * C.potential θ (decodePhys base r_ds z)
  encode := encodePhys L.inPairs C.encode
  argMatch := argMatchPhys L.inPairs C.argMatch
  decode := decodeOutPhys L.outPairs C.decode
  singleState := C.singleState
  bounded hr := hr.1
  arguments_fit o hv q _ :=
    encodePhys_fit (C.arguments_fit o hv) hin_only q
  encode_matches o := encodePhys_matches L.in_ne_base L.in_src_nodup (hin_cov o)
  rep_supported := subRep_supported (input := P.input) (rep := C.rep _) C.rep_supported
  potential_supported _ :=
    subPotential_supported (input := P.input) (rep := C.rep _) C.potential_supported
  clear_nodup := L.clear_nodup
  params_not_clear := L.params_not_clear
  incCur_eval := incCur_eval_reduced φ P L allocSpanPhys
  span_exec := span_exec_reduced φ L allocSpanPhys hfit_end hspan
  setup_exec := by
    exact randSub_setup_exec φ hArity C L allocSpanPhys hcompat hlay hfit_end hsetup_bdd
  step_exec := by
    exact randSub_step_exec φ hArity C L allocSpanPhys hin_only hout_cov hlay hstep_bdd

/-! ## §2. Fixed-memory `Randomized.ObliviousSequenceImpl` -/

private theorem oblivious_prepare_eq {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {B : Basis} {r_ds k_init r_phys : ℕ} (φ : exactAdditive.Simulates B)
    (P : SubroutineCode B r_ds k_init)
    (L : SubroutineLayout r_ds k_init r_phys) (allocSpanPhys : Code B r_phys)
    (encode : S.Op → Fin r_ds → ℕ)
    (hin_cov : ∀ i, P.input i = true → ∃ p ∈ L.inPairs, p.2 = i)
    (hin_only : ∀ p ∈ L.inPairs, P.input p.2 = true) (base : ℕ) (o : S.Op) (z : Data r_phys) :
    updateVirtRegs L.inPairs
      ((reduceSubroutineCode φ P L allocSpanPhys).prepare (encodePhys L.inPairs encode) o z).regs
      (decodePhys base r_ds z) = P.prepare encode o (decodePhys base r_ds z) := by
  ext j
  · cases hi : P.input j with
    | false =>
      simpa only [SubroutineCode.prepare, Data.prepare, hi, Bool.false_eq_true, ↓reduceIte] using
        updateVirtRegs_of_not_input (inPairs := L.inPairs) hin_only _ (decodePhys base r_ds z) hi
    | true =>
      obtain ⟨p, hp, rfl⟩ := hin_cov j hi
      simp only [updateVirtRegs, List.find?_eq_some_of_nodup_map L.in_dst_nodup hp,
        SubroutineCode.prepare, Data.prepare, reduceSubroutineCode, hi, ↓reduceIte,
        decide_eq_true (L.in_ne_base p hp), encodePhys,
        List.find?_eq_some_of_nodup_map L.in_src_nodup hp]
  · rfl

/-- Access-bounded multi-operation distributional execution relation, instantiating
`Randomized.ExecStepsBy` with `ExecCodeDistBounded w L_addr`. -/
abbrev ExecStepsBounded {B : Basis} {r_ds k_init : ℕ}
    (P : SubroutineCode B r_ds k_init)
    (S : DataStructure.ObliviousSequenceSpec.{u, v})
    (Latent : Type z) (w L_addr base space : ℕ)
    (encode : S.Op → Fin r_ds → ℕ)
    (decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)) :
    List S.Op → PMF (SeqOutcome Latent S.Result (Data r_ds)) →
      PMF (SeqOutcome Latent S.Result (Data r_ds)) → ℝ≥0∞ → Prop :=
  ExecStepsBy (ExecCodeDistBounded w L_addr) P S Latent w base space encode decode

/-- Alias for `ExecStepsBy.nil` specialized to `ExecStepsBounded`. -/
theorem ExecStepsBounded.nil {B : Basis} {r_ds k_init : ℕ}
    {P : SubroutineCode B r_ds k_init}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {w L_addr base space : ℕ}
    {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    (ν : PMF (SeqOutcome Latent S.Result (Data r_ds))) :
    ExecStepsBounded P S Latent w L_addr base space encode decode [] ν ν 0 :=
  ExecStepsBy.nil ν

/-- Alias for `ExecStepsBy.cons` specialized to `ExecStepsBounded`. -/
theorem ExecStepsBounded.cons {B : Basis} {r_ds k_init : ℕ}
    {P : SubroutineCode B r_ds k_init}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {w L_addr base space : ℕ}
    {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    {o : S.Op} {ops : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (Data r_ds))}
    {μ_step :
      SeqOutcome Latent S.Result (Data r_ds) → PMF (StepOutcome Latent (S.Result o) (Data r_ds))}
    {T_step : SeqOutcome Latent S.Result (Data r_ds) → ℝ≥0∞} {T_rest : ℝ≥0∞}
    (hstep : ∀ t ∈ ν.support,
      t.data.Bounded w ∧
      (∀ i, P.input i = true → Fits w (encode o i)) ∧
      (P.prepare encode o t.data).Bounded w ∧
      ExecCodeDistBounded w L_addr P.code (P.prepare encode o t.data)
        ((μ_step t).map StepOutcome.data) (T_step t) ∧
      ∀ q ∈ (μ_step t).support,
        q.data.Bounded w ∧
        decode o q.data.regs = some q.result ∧
        Modifies (Block.mk base space).footprint t.data.mem q.data.mem)
    (hrest : ExecStepsBounded P S Latent w L_addr base space encode decode ops
      (ν.bind fun t => (μ_step t).map (t.appendStep o)) ν_final T_rest) :
    ExecStepsBounded P S Latent w L_addr base space encode decode (o :: ops) ν ν_final
      ((∑' t, ν t * T_step t) + T_rest) :=
  ExecStepsBy.cons hstep hrest

private theorem lift_execSteps {B : Basis} {r_ds k_init r_phys w L_addr base space : ℕ}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}} {Latent : Type z}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (P : SubroutineCode B r_ds k_init) (L : SubroutineLayout r_ds k_init r_phys)
    (allocSpanPhys : Code B r_phys)
    (encode : S.Op → Fin r_ds → ℕ)
    (decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o))
    (hin_cov : ∀ i, P.input i = true → ∃ p ∈ L.inPairs, p.2 = i)
    (hin_only : ∀ p ∈ L.inPairs, P.input p.2 = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ p ∈ L.outPairs, r₁ p.1 = r₂ p.1) → decode o r₁ = decode o r₂)
    (hlay : FitsLayout r_ds w base 1 (r_ds + 1) L_addr)
    {ops : List S.Op} {ν ν_final : PMF (SeqOutcome Latent S.Result (Data r_ds))} {T_ops : ℝ≥0∞}
    (hex : ExecStepsBounded P S Latent w L_addr base space encode decode ops ν ν_final T_ops)
    {ν' : PMF (SeqOutcome Latent S.Result (Data r_phys))}
    (hmap : ν'.map (fun t' => (⟨t'.latent, decodePhys base r_ds t'.data, t'.transcript⟩ :
      SeqOutcome Latent S.Result (Data r_ds))) = ν)
    (hsupp' : ∀ t' ∈ ν'.support,
      t'.data.Bounded w ∧ t'.data.regs L.pBase = base ∧ t'.data.mem base = 0) :
    ∃ (ν_final' : PMF (SeqOutcome Latent S.Result (Data r_phys))) (T_ops' : ℝ≥0∞),
      ExecSteps (reduceSubroutineCode φ P L allocSpanPhys) S Latent w base
        (space + (r_ds + 1)) (encodePhys L.inPairs encode) (decodeOutPhys L.outPairs decode)
        ops ν' ν_final' T_ops' ∧
      ν_final'.map SeqOutcome.transcript = ν_final.map SeqOutcome.transcript ∧
      T_ops' = (dilation : ℝ≥0∞) * T_ops +
        ((ops.length * callOverhead L.inPairs.length L.outPairs.length : ℕ) : ℝ≥0∞) := by
  let lowerS (t' : SeqOutcome Latent S.Result (Data r_phys)) :
      SeqOutcome Latent S.Result (Data r_ds) :=
    ⟨t'.latent, decodePhys base r_ds t'.data, t'.transcript⟩
  let P' := reduceSubroutineCode φ P L allocSpanPhys
  let ov := callOverhead L.inPairs.length L.outPairs.length
  induction hex generalizing ν' with
  | nil _ => exact ⟨ν', 0, .nil ν', by rw [← hmap, PMF.map_comp]; rfl, by simp⟩
  | @cons o rest ν_cur ν_end μ_step T_step T_rest hstep _ ih =>
    let liftOut (t' : SeqOutcome Latent S.Result (Data r_phys))
        (q : StepOutcome Latent (S.Result o) (Data r_ds)) :
        StepOutcome Latent (S.Result o) (Data r_phys) :=
      ⟨q.latent, exitData base L.p0 L.p1 L.outPairs
        (P'.prepare (encodePhys L.inPairs encode) o t'.data).regs q.data, q.result⟩
    let μ' (t' : SeqOutcome Latent S.Result (Data r_phys)) := (μ_step (lowerS t')).map (liftOut t')
    let T' (t' : SeqOutcome Latent S.Result (Data r_phys)) : ℝ≥0∞ :=
      (dilation : ℝ≥0∞) * T_step (lowerS t') + (ov : ℝ≥0∞)
    have hpb_of : ∀ t' ∈ ν'.support,
        (P'.prepare (encodePhys L.inPairs encode) o t'.data).regs L.pBase =
        base := fun t' ht' =>
      (P'.prepare_regs_of_not_input (encodePhys L.inPairs encode) (i := L.pBase)
        (by simp [P', reduceSubroutineCode]) o t'.data).trans (hsupp' t' ht').2.1
    have hstep' : ∀ t' ∈ ν'.support,
        t'.data.Bounded w ∧ (∀ i, P'.input i = true → Fits w (encodePhys L.inPairs encode o i)) ∧
        (P'.prepare (encodePhys L.inPairs encode) o t'.data).Bounded w ∧
        ExecCodeDist w P'.code (P'.prepare (encodePhys L.inPairs encode) o t'.data)
          ((μ' t').map StepOutcome.data) (T' t') ∧
        ∀ q' ∈ (μ' t').support, q'.data.Bounded w ∧
          decodeOutPhys L.outPairs decode o q'.data.regs = some q'.result ∧
          Modifies (Block.mk base (space + (r_ds + 1))).footprint t'.data.mem q'.data.mem := by
      intro t' ht'
      obtain ⟨hbdd_p, _, hdoor_p⟩ := hsupp' t' ht'
      obtain ⟨_, hfit_o, _, hcd, hq⟩ := hstep (lowerS t')
        (hmap ▸ (PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩)
      have hfit' : ∀ i, P'.input i = true → Fits w (encodePhys L.inPairs encode o i) := fun i _ =>
        encodePhys_fit hfit_o hin_only i
      have hprep' := P'.prepare_bounded (encodePhys L.inPairs encode) hbdd_p hfit'
      have hpeq := oblivious_prepare_eq φ P L allocSpanPhys encode hin_cov hin_only base o t'.data
      have hwcd := wrapBody_execCodeDistBounded φ hArity (subWidth := false) (fun h => by cases h)
        L.p0_ne_p1 L.p0_ne_pBase L.p1_ne_pBase hlay L.inPairs L.outPairs L.out_ne_base
        (hpb_of t' ht') (fun _ h₁ _ h₂ heq => by
          rw [List.inj_on_of_nodup_map L.in_dst_nodup h₁ h₂ heq])
        (hpeq ▸ hcd)
      refine ⟨hbdd_p, hfit', hprep', hwcd.congr_dist
        (by simp [μ', liftOut, PMF.map_comp, Function.comp_def])
        (by simp only [T', ov, add_comm]; rfl), fun q' hq' => ?_⟩
      supp_cases hq' [μ'] with ⟨q, hqm, rfl⟩
      obtain ⟨hbdd_q, hdec_q, hmod_q⟩ := hq q hqm
      exact ⟨exitData_bounded base L.p0 L.p1 hlay.base_add_fits _ hprep'.1 hbdd_q,
        decodeOutPhys_exitData L.out_nodup hout_cov base _ o q.data ▸ hdec_q,
        embMem_decodePhys hdoor_p ▸ embMem_modifies (r := r_ds) (off := 1) (slots := r_ds + 1)
          (door := 0) hmod_q⟩
    have hmap_next : (ν'.bind fun t' => (μ' t').map (t'.appendStep o)).map lowerS =
        ν_cur.bind fun t => (μ_step t).map (t.appendStep o) := by
      rw [← hmap]
      simp only [μ', liftOut, lowerS, SeqOutcome.appendStep, PMF.bind_map, PMF.map_bind,
        PMF.map_comp, Function.comp_def, decodePhys_exitData]
      rfl
    have hsupp_next : ∀ u ∈ (ν'.bind fun t' => (μ' t').map (t'.appendStep o)).support,
        u.data.Bounded w ∧ u.data.regs L.pBase = base ∧ u.data.mem base = 0 := by
      intro u hu
      supp_cases hu with ⟨t', ht', htu⟩
      rcases htu with ⟨q', hq', rfl⟩
      supp_cases hq' [μ'] with ⟨q, hqm, rfl⟩
      exact ⟨(hstep' t' ht').2.2.2.2 _ ((PMF.mem_support_map_iff ..).mpr ⟨q, hqm, rfl⟩) |>.1,
        exitData_base L.p0_ne_pBase L.p1_ne_pBase _ L.out_ne_base (hpb_of t' ht') q.data,
        exitData_door base L.p0 L.p1 _ _ q.data⟩
    obtain ⟨ν_final', T_rest', hrest, htr, hcost⟩ := ih hmap_next hsupp_next
    refine ⟨ν_final', (∑' t', ν' t' * T' t') + T_rest', .cons hstep' hrest, htr, ?_⟩
    rw [show ∑' t', ν' t' * T' t' = (dilation : ℝ≥0∞) * (∑' t, ν_cur t * T_step t) + ov by
      simpa only [← hmap, Cslib.Probability.PMF.tsum_map_mul, Function.comp_apply, T'] using
        Cslib.Probability.PMF.tsum_mul_affine ν' (T_step ∘ lowerS) dilation ov, hcost]
    simp only [ov, List.length_cons, Nat.cast_add, Nat.cast_mul]
    ring

private theorem oblivSub_setup_exec {B : Basis} {r_ds k_init r_phys w L_addr base : ℕ}
    {P : SubroutineCode B r_ds k_init} {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {params : Fin k_init → ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : Randomized.ObliviousSequenceImpl.{u, v, z} P S w base params)
    (L : SubroutineLayout r_ds k_init r_phys) (allocSpanPhys : Code B r_phys)
    (hcompat : InitParamsCompat P base C.space params)
    (hlay : FitsLayout r_ds w base 1 (r_ds + 1) L_addr)
    (hfit_end : Fits w (base + (C.space + (r_ds + 1))))
    (hsetup_bdd : ∀ {x₁ : Data r_ds},
      x₁.Bounded w → x₁.regs P.baseReg = base → x₁.regs P.frontierReg = base + C.space →
      (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ a ∈ (Block.mk base C.space).footprint, x₁.mem a = 0) →
      ∃ ν₀ : PMF (LatentState C.Latent (Data r_ds)),
        ExecCodeDistBounded w L_addr P.initSetup x₁ (ν₀.map LatentState.data) C.setupTime ∧
        C.initInv ν₀ ∧
        ∀ t ∈ ν₀.support,
          t.data.Bounded w ∧ t.data.regs P.frontierReg = base + C.space ∧
          Modifies (Block.mk base C.space).footprint x₁.mem t.data.mem)
    {x₂ : Data r_phys} (hx₂ : x₂.Bounded w) (hb₂ : x₂.regs L.pBase = base)
    (hfr₂ : x₂.regs L.pFrontier = base + (C.space + (r_ds + 1)))
    (hpar₂ : ∀ j, x₂.regs (L.initPhys j) = params j)
    (hz₂ : ∀ a ∈ (Block.mk base (C.space + (r_ds + 1))).footprint, x₂.mem a = 0) :
    ∃ ν₀' : PMF (LatentState C.Latent (Data r_phys)),
      ExecCodeDist w (reduceSubroutineCode φ P L allocSpanPhys).initSetup x₂
        (ν₀'.map LatentState.data)
        ((initSetupOverhead k_init : ℝ≥0∞) + (dilation : ℝ≥0∞) * C.setupTime) ∧
      ((∀ t' ∈ ν₀'.support,
          t'.data.Bounded w ∧ t'.data.regs L.pBase = base ∧ t'.data.mem base = 0) ∧
        C.initInv (ν₀'.map fun t' => ⟨t'.latent, decodePhys base r_ds t'.data⟩)) ∧
      ∀ t' ∈ ν₀'.support,
        t'.data.Bounded w ∧ t'.data.regs L.pFrontier = base + (C.space + (r_ds + 1)) ∧
        Modifies (Block.mk base (C.space + (r_ds + 1))).footprint x₂.mem t'.data.mem := by
  obtain ⟨ν₀, hex, hinv, hmk⟩ := randSub_setup_exec_gen φ hArity P L allocSpanPhys
    (base_ne_frontier_of_clear_nodup C.clear_nodup) hcompat hlay hfit_end LatentState.data
    (fun _ ν => C.initInv ν) hsetup_bdd hx₂ hb₂ hfr₂ hpar₂ hz₂
  let x₃ := (x₂.set L.p0 (r_ds + 1)).set L.pFrontier (base + C.space)
  refine ⟨ν₀.map fun t => ⟨t.latent, mkSetupOut P L base C.space x₃.regs t.data⟩,
    by simpa only [PMF.map_comp, Function.comp_def] using hex,
    ⟨fun t' ht' => by
      supp_cases ht' with ⟨t, ht, rfl⟩
      have hm := hmk t ht
      exact ⟨hm.1, hm.2.1, hm.2.2.2.1⟩,
     by
      have heq : (fun x : LatentState C.Latent (Data r_ds) =>
          (⟨x.latent, decodePhys base r_ds (mkSetupOut P L base C.space x₃.regs x.data)⟩ :
            LatentState C.Latent (Data r_ds))) = id :=
        funext fun ⟨_, _⟩ => by simp [mkSetupOut, decodePhys_embMem]
      simpa only [PMF.map_comp, Function.comp_def, heq, PMF.map_id] using hinv⟩,
    fun t' ht' => by
      supp_cases ht' with ⟨t, ht, rfl⟩
      have hm := hmk t ht
      exact ⟨hm.1, hm.2.2.1, hm.2.2.2.2⟩⟩

private theorem oblivSub_steps_exec {B : Basis} {r_ds k_init r_phys w L_addr base : ℕ}
    {P : SubroutineCode B r_ds k_init} {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {params : Fin k_init → ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : Randomized.ObliviousSequenceImpl.{u, v, z} P S w base params)
    (L : SubroutineLayout r_ds k_init r_phys) (allocSpanPhys : Code B r_phys)
    (hin_cov : ∀ i, P.input i = true → ∃ p ∈ L.inPairs, p.2 = i)
    (hin_only : ∀ p ∈ L.inPairs, P.input p.2 = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ p ∈ L.outPairs, r₁ p.1 = r₂ p.1) → C.decode o r₁ = C.decode o r₂)
    (hlay : FitsLayout r_ds w base 1 (r_ds + 1) L_addr)
    (hsteps_bdd : ∀ (ops : List S.Op) (ν₀ : PMF (LatentState C.Latent (Data r_ds))),
      S.ValidOpSeq ops → C.initInv ν₀ →
      ∃ (ν_final : PMF (SeqOutcome C.Latent S.Result (Data r_ds))) (T_ops : ℝ≥0∞),
        ExecStepsBounded P S C.Latent w L_addr base C.space C.encode C.decode ops
          (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
        S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
        T_ops ≤ (C.initPotential : ℝ≥0∞) + ((ops.map C.charge).sum : ℝ≥0∞))
    (ops : List S.Op) (ν₀' : PMF (LatentState C.Latent (Data r_phys)))
    (hv : S.ValidOpSeq ops)
    (hinv' : (∀ t' ∈ ν₀'.support,
        t'.data.Bounded w ∧ t'.data.regs L.pBase = base ∧ t'.data.mem base = 0) ∧
      C.initInv (ν₀'.map fun t' => ⟨t'.latent, decodePhys base r_ds t'.data⟩)) :
    ∃ (ν_final' : PMF (SeqOutcome C.Latent S.Result (Data r_phys))) (T_ops' : ℝ≥0∞),
      ExecSteps (reduceSubroutineCode φ P L allocSpanPhys) S C.Latent w base
        (C.space + (r_ds + 1)) (encodePhys L.inPairs C.encode) (decodeOutPhys L.outPairs C.decode)
        ops
        (ν₀'.map SeqOutcome.ofLatentState) ν_final' T_ops' ∧
      S.Contract ops (ν_final'.map SeqOutcome.transcript) ∧
      T_ops' ≤ ((dilation * C.initPotential : ℕ) : ℝ≥0∞) +
        ((ops.map fun o => dilation * C.charge o +
          callOverhead L.inPairs.length L.outPairs.length).sum : ℝ≥0∞) := by
  obtain ⟨ν_final, T_ops, hex, hcontract, hcost⟩ := hsteps_bdd ops _ hv hinv'.2
  obtain ⟨ν_final', T_ops', hex', htr, hT⟩ := lift_execSteps φ hArity P L allocSpanPhys C.encode
    C.decode hin_cov hin_only hout_cov hlay hex (ν' := ν₀'.map SeqOutcome.ofLatentState)
    (by simp [PMF.map_comp, Function.comp_def, SeqOutcome.ofLatentState]) fun t' ht' => by
      supp_cases ht' with ⟨u, hu, rfl⟩
      exact hinv'.1 u hu
  have hsum_eq : (ops.map fun o => dilation * C.charge o +
      callOverhead L.inPairs.length L.outPairs.length).sum =
      dilation * (ops.map C.charge).sum +
        ops.length * callOverhead L.inPairs.length L.outPairs.length := by
    rw [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate, smul_eq_mul]
  refine ⟨ν_final', T_ops', hex', htr ▸ hcontract, ?_⟩
  rw [hT, hsum_eq]
  simp only [Nat.cast_add, Nat.cast_mul]
  exact (add_le_add_left (mul_le_mul_right hcost _) _).trans_eq (by rw [mul_add, add_assoc])

/-- Reduce a fixed-memory `Randomized.ObliviousSequenceImpl` onto layout `L` (`1` persistent
register `L.pBase`, capacity `C.space + (r_ds + 1)`), preserving `S.Contract` verbatim under
`L_addr`-bounded distributional executions (`ExecCodeDistBounded` / `ExecStepsBounded`). -/
@[expose]
noncomputable def reduceObliviousSequence {B : Basis}
    {r_ds k_init r_phys w L_addr base spanTimePhys : ℕ}
    {P : SubroutineCode B r_ds k_init} {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {params : Fin k_init → ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : Randomized.ObliviousSequenceImpl.{u, v, z} P S w base params)
    (L : SubroutineLayout r_ds k_init r_phys) (allocSpanPhys : Code B r_phys)
    (hin_cov : ∀ i, P.input i = true → ∃ p ∈ L.inPairs, p.2 = i)
    (hin_only : ∀ p ∈ L.inPairs, P.input p.2 = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ p ∈ L.outPairs, r₁ p.1 = r₂ p.1) → C.decode o r₁ = C.decode o r₂)
    (hcompat : InitParamsCompat P base C.space params)
    (hlay : FitsLayout r_ds w base 1 (r_ds + 1) L_addr)
    (hfit_end : Fits w (base + (C.space + (r_ds + 1))))
    (hspan : ∀ {x : Data r_phys}, x.Bounded w → x.regs L.pFrontier = base →
      (∀ j, x.regs (L.initPhys j) = params j) →
      ∃ x₁, ExecWithin w allocSpanPhys x x₁ spanTimePhys ∧ x₁.mem = x.mem ∧
        x₁.regs L.pBase = base ∧ x₁.regs L.pFrontier = base + C.space ∧
        (∀ j, x₁.regs (L.initPhys j) = params j))
    (hsetup_bdd : ∀ {x₁ : Data r_ds},
      x₁.Bounded w → x₁.regs P.baseReg = base → x₁.regs P.frontierReg = base + C.space →
      (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ a ∈ (Block.mk base C.space).footprint, x₁.mem a = 0) →
      ∃ ν₀ : PMF (LatentState C.Latent (Data r_ds)),
        ExecCodeDistBounded w L_addr P.initSetup x₁ (ν₀.map LatentState.data) C.setupTime ∧
        C.initInv ν₀ ∧
        ∀ t ∈ ν₀.support,
          t.data.Bounded w ∧ t.data.regs P.frontierReg = base + C.space ∧
          Modifies (Block.mk base C.space).footprint x₁.mem t.data.mem)
    (hsteps_bdd : ∀ (ops : List S.Op) (ν₀ : PMF (LatentState C.Latent (Data r_ds))),
      S.ValidOpSeq ops → C.initInv ν₀ →
      ∃ (ν_final : PMF (SeqOutcome C.Latent S.Result (Data r_ds))) (T_ops : ℝ≥0∞),
        ExecStepsBounded P S C.Latent w L_addr base C.space C.encode C.decode ops
          (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
        S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
        T_ops ≤ (C.initPotential : ℝ≥0∞) + ((ops.map C.charge).sum : ℝ≥0∞)) :
    Randomized.ObliviousSequenceImpl.{u, v, z}
      (reduceSubroutineCode φ P L allocSpanPhys) S w base params where
  Latent := C.Latent
  space := C.space + (r_ds + 1)
  spanTime := spanTimePhys + 2
  setupTime := (initSetupOverhead k_init : ℝ≥0∞) + (dilation : ℝ≥0∞) * C.setupTime
  initPotential := dilation * C.initPotential
  charge o := dilation * C.charge o + callOverhead L.inPairs.length L.outPairs.length
  initInv ν₀' :=
    (∀ t' ∈ ν₀'.support, t'.data.Bounded w ∧ t'.data.regs L.pBase = base ∧ t'.data.mem base = 0) ∧
      C.initInv (ν₀'.map fun t' => ⟨t'.latent, decodePhys base r_ds t'.data⟩)
  encode := encodePhys L.inPairs C.encode
  decode := decodeOutPhys L.outPairs C.decode
  bounded hinv t' ht' := (hinv.1 t' ht').1
  clear_nodup := L.clear_nodup
  params_not_clear := L.params_not_clear
  incCur_eval := incCur_eval_reduced φ P L allocSpanPhys
  span_exec := span_exec_reduced φ L allocSpanPhys hfit_end hspan
  setup_exec := by
    exact oblivSub_setup_exec φ hArity C L allocSpanPhys hcompat hlay hfit_end hsetup_bdd
  steps_exec := by
    exact oblivSub_steps_exec φ hArity C L allocSpanPhys hin_cov hin_only hout_cov hlay hsteps_bdd

end Cslib.DataStructure.WordRAM.RegisterReduce

end
