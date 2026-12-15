/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Randomized
public import CslibFrontier.Computability.WordRAM.AddressSpace.Structured
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Union

/-!
# Flat distributional execution and subprogram assembly for address-space word RAMs

This module builds the flat peak-frontier and exact-PMF halting contract
`Cslib.WordRAM.AddressSpace.ExecProgramDist` on top of the clocked randomized semantics in
`CslibFrontier.Computability.WordRAM.AddressSpace.Randomized`. It serves as the staged
universe-polymorphic (`ι : Type*`), multi-address-space replacement tracked in issue `#13293`,
separate from `CslibFrontier.Computability.WordRAM.Resizable.Clocked`, which is specialized to a
single array in `Type`, weights expected steps by active `runningSet` mass rather than
`(Outcome.haltedSet ι r)ᶜ`, and stores CPU registers inside halted outcomes.

Because `CodeExecPeak` has no `.rand` constructor, any assembled `CodeExecPeak` execution collapses
to a single deterministic `pure` trace (`CodeExecPeak.runRand_pure`). All three subprogram assembly
transfer lemmas (`expectedStepsWithin_assemble`, `safeWithin_assemble`, and
`le_haltedReach_assemble`) follow directly as short corollaries while preserving the full `Data ι r`
state across `pc + c.size`.

## Main definitions

* `Cslib.WordRAM.AddressSpace.Outcome.FrontierLe`: pointwise per-address-space frontier bound on
  non-faulting execution outcomes (`False` on `.fault`).
* `Cslib.WordRAM.AddressSpace.PeakFrontierLe`: every-step non-faulting and per-address-space
  frontier bound on `evalRand`.
* `Cslib.WordRAM.AddressSpace.ExecProgramDist`: flat randomized execution contract bundling
  `PeakFrontierLe`, `expectedTime ≤ T`, and a lower bound by `μ` on limiting halting masses (with
  fault freedom derived via `ExecProgramDist.faultFree`).
* `Cslib.WordRAM.AddressSpace.SafeWithin`: horizon-bounded version of `PeakFrontierLe`.
* `Cslib.WordRAM.AddressSpace.expectedStepsWithin`: finite-horizon truncation of `expectedTime`.
* `Cslib.WordRAM.AddressSpace.haltedReach`: limiting probability of halting with a fixed
  `AddressSpaceStore`.

## Main results

* `Cslib.WordRAM.AddressSpace.PeakFrontierLe.faultFree`,
  `Cslib.WordRAM.AddressSpace.PeakFrontierLe.mono`: fault freedom and pointwise bound weakening.
* `Cslib.WordRAM.AddressSpace.ExecProgramDist.faultFree`,
  `Cslib.WordRAM.AddressSpace.ExecProgramDist.mono`,
  `Cslib.WordRAM.AddressSpace.ExecProgramDist.mono_peak`,
  `Cslib.WordRAM.AddressSpace.ExecProgramDist.iSup_evalRand_halted_eq`,
  `Cslib.WordRAM.AddressSpace.ExecProgramDist.almostSurelyHalts`,
  `Cslib.WordRAM.AddressSpace.ExecProgramDist.mem_support_of_halted`,
  `Cslib.WordRAM.AddressSpace.ExecProgramDist.toSolvesRandAt`: fault freedom, monotonicity, exact
  limiting halting distribution, almost-sure halting, support soundness, and bridge into
  `Program.SolvesRandAt`.
* `Cslib.WordRAM.AddressSpace.not_execProgramDist_halt`: a single `[.halt]` program cannot realize
  a distribution assigning positive mass away from the initial address space store.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak.runRand_pure`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.expectedStepsWithin_assemble`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.safeWithin_assemble`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.le_haltedReach_assemble`: pure-trace collapse and
  subprogram assembly transfer for `CodeExecPeak`.
* `Cslib.WordRAM.AddressSpace.stepRand_jump`, `Cslib.WordRAM.AddressSpace.stepRand_branch_pos`,
  `Cslib.WordRAM.AddressSpace.stepRand_branch_neg`, `Cslib.WordRAM.AddressSpace.eval_stepRand_rand`:
  single-step transition lemmas reused by
  `CslibFrontier.Computability.WordRAM.AddressSpace.CodeDist`.
-/

public section

open scoped ENNReal
open Cslib (ProbComp)

namespace Cslib.WordRAM.AddressSpace

variable {ι : Type*} {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}

/-! ## Frontier bounds and `ExecProgramDist` -/

/-- Pointwise per-address-space frontier upper bound on non-faulting execution outcomes.
Assigning `False` to `.fault` lets a single predicate carry both safety and frontier bounds. -/
@[expose] def Outcome.FrontierLe (peakBound : ι → ℕ) : Outcome ι r → Prop
  | .next s => ∀ t, (s.data.addressSpaces t).frontier ≤ peakBound t
  | .halt stores => ∀ t, (stores t).frontier ≤ peakBound t
  | .fault => False

/-- Enlarge the per-address-space frontier bound pointwise. -/
theorem Outcome.FrontierLe.mono {p₁ p₂ : ι → ℕ} {cfg : Outcome ι r}
    (h : cfg.FrontierLe p₁) (hp : ∀ t, p₁ t ≤ p₂ t) : cfg.FrontierLe p₂ := by
  cases cfg with
  | next _ | halt _ => exact fun t => (h t).trans (hp t)
  | fault => exact h

/-- Every reachable outcome at any step horizon is non-faulting and keeps each address space's
frontier pointwise at most `peakBound`. -/
@[expose] def PeakFrontierLe [DecidableEq ι] (w : ℕ) (p : Program σ B r) (s : State ι r)
    (peakBound : ι → ℕ) : Prop :=
  ∀ (t : ℕ) (cfg : Outcome ι r),
    cfg ∈ (evalRand w p t s).support → cfg.FrontierLe peakBound

/-- `PeakFrontierLe` directly rules out reaching `.fault`. -/
theorem PeakFrontierLe.faultFree [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
    {peakBound : ι → ℕ} (h : PeakFrontierLe w p s peakBound) : RandFaultFree w p s :=
  fun t hf => h t .fault hf

/-- Enlarge the pointwise peak-frontier bound in `PeakFrontierLe`. -/
theorem PeakFrontierLe.mono [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
    {p₁ p₂ : ι → ℕ} (h : PeakFrontierLe w p s p₁) (hp : ∀ t, p₁ t ≤ p₂ t) :
    PeakFrontierLe w p s p₂ :=
  fun t cfg hcfg => (h t cfg hcfg).mono hp

/-- Flat distributional execution contract for `p` starting at state `s` at CPU register width `w`,
bounding per-address-space peak frontiers by `peakBound`, expected steps by `T`, and matching the
exact limiting halting distribution `μ`. -/
structure ExecProgramDist [DecidableEq ι] (w : ℕ) (p : Program σ B r) (s : State ι r)
    (peakBound : ι → ℕ) (T : ℝ≥0∞) (μ : PMF (AddressSpaceStore ι)) : Prop where
  /-- Every reachable outcome is non-faulting with frontiers pointwise at most `peakBound`. -/
  peakLe : PeakFrontierLe w p s peakBound
  /-- Expected running time is at most `T`. -/
  expectedTime_le : expectedTime w p s ≤ T
  /-- Each address space store is halted on with limiting probability at least `μ store`. Because
  `μ` sums to `1`, equality holds everywhere (`ExecProgramDist.iSup_evalRand_halted_eq`). -/
  halted_le : ∀ store : AddressSpaceStore ι,
    μ store ≤ ⨆ t : ℕ, evalRand w p t s (.halt store)

namespace ExecProgramDist

variable [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
  {peakBound peak₁ peak₂ : ι → ℕ} {T T₁ T₂ : ℝ≥0∞} {μ : PMF (AddressSpaceStore ι)}

private theorem halted_fiber_eq (h : ExecProgramDist w p s peakBound T μ) :
    (⨆ t : ℕ, (evalRand w p t s).toOuterMeasure (Outcome.haltedSet ι r)) = 1 ∧
      ∀ store, (⨆ t : ℕ, evalRand w p t s (.halt store)) = μ store := by
  simpa only [PMF.toOuterMeasure_apply_singleton] using
    Cslib.Probability.PMF.iSup_disjoint_fiber_eq μ (fun t => evalRand w p t s)
      (fun store => {Outcome.halt store}) (Outcome.haltedSet ι r)
      (fun store _ _ ht => by
        simpa only [PMF.toOuterMeasure_apply_singleton] using
          absorbing_mass_mono (fun k => runRand_halted w p k store) ht)
      (fun store => Set.singleton_subset_iff.mpr ⟨store, rfl⟩)
      (fun _ _ hne => Set.disjoint_singleton.mpr fun heq => hne (by injection heq))
      (fun store => by simpa only [PMF.toOuterMeasure_apply_singleton] using h.halted_le store)

/-- Randomized execution never reaches `.fault` at any step horizon. -/
theorem faultFree (h : ExecProgramDist w p s peakBound T μ) : RandFaultFree w p s :=
  h.peakLe.faultFree

/-- Relax the expected running-time upper bound. -/
theorem mono (h : ExecProgramDist w p s peakBound T₁ μ) (hT : T₁ ≤ T₂) :
    ExecProgramDist w p s peakBound T₂ μ :=
  ⟨h.peakLe, h.expectedTime_le.trans hT, h.halted_le⟩

/-- Relax the pointwise per-address-space peak-frontier upper bound. -/
theorem mono_peak (h : ExecProgramDist w p s peak₁ T μ) (hp : ∀ t, peak₁ t ≤ peak₂ t) :
    ExecProgramDist w p s peak₂ T μ :=
  ⟨h.peakLe.mono hp, h.expectedTime_le, h.halted_le⟩

/-- `ExecProgramDist` pins the exact limiting halting probability of every store to `μ store`. -/
theorem iSup_evalRand_halted_eq (h : ExecProgramDist w p s peakBound T μ)
    (store₀ : AddressSpaceStore ι) :
    (⨆ t : ℕ, evalRand w p t s (.halt store₀)) = μ store₀ :=
  h.halted_fiber_eq.2 store₀

/-- Every `ExecProgramDist` witness halts almost surely, even when `T = ⊤`. -/
theorem almostSurelyHalts (h : ExecProgramDist w p s peakBound T μ) :
    (⨆ t : ℕ, (evalRand w p t s).toOuterMeasure (Outcome.haltedSet ι r)) = 1 :=
  h.halted_fiber_eq.1

/-- Every halting store reachable at any horizon lies in `μ.support`. -/
theorem mem_support_of_halted (h : ExecProgramDist w p s peakBound T μ) {t : ℕ}
    {store : AddressSpaceStore ι} (hmem : .halt store ∈ (evalRand w p t s).support) :
    store ∈ μ.support := by
  rw [PMF.mem_support_iff] at hmem ⊢
  intro hzero
  have hle : evalRand w p t s (.halt store) ≤ μ store :=
    h.iSup_evalRand_halted_eq store ▸
      le_iSup (fun k => evalRand w p k s (.halt store)) t
  exact hmem (nonpos_iff_eq_zero.mp (hzero ▸ hle))

/-- Lift `ExecProgramDist` witnesses on bounded admissible initial stores whose target distributions
are supported on `spec.post` directly into `Program.SolvesRandAt`. -/
theorem toSolvesRandAt {spec : ProblemSpec σ} {time : AddressSpaceStore ι → ℝ≥0∞}
    (h : ∀ initStores, initStores.Bounded → spec.pre initStores →
      ∃ peakBound μ, ExecProgramDist w p (.init initStores) peakBound (time initStores) μ ∧
        ∀ store ∈ μ.support, spec.post initStores store) :
    p.SolvesRandAt w spec time := by
  intro initStores hb hpre
  obtain ⟨_, _, hexec, hpost⟩ := h initStores hb hpre
  exact ⟨hexec.expectedTime_le, hexec.almostSurelyHalts,
    fun _ fin hfin => hpost fin (hexec.mem_support_of_halted hfin)⟩

end ExecProgramDist

/-- A single `[.halt]` program cannot satisfy `ExecProgramDist` for any distribution assigning
positive mass to an address space store different from `s.data.addressSpaces`. -/
theorem not_execProgramDist_halt [DecidableEq ι] {w : ℕ} {s : State ι r} {peakBound : ι → ℕ}
    {T : ℝ≥0∞} {μ : PMF (AddressSpaceStore ι)} {store : AddressSpaceStore ι}
    (hs : store ∈ μ.support) (hne : store ≠ s.data.addressSpaces) :
    ¬ExecProgramDist (σ := σ) (B := B) w [.halt] s peakBound T μ := by
  intro h
  cases hpc : s.pc with
  | succ k =>
    exact h.faultFree 1 (by simp [evalRand, runRand, stepRand, step, hpc])
  | zero =>
    have hzero : (⨆ t : ℕ, evalRand (σ := σ) (B := B) w [.halt] t s
        (.halt store)) ≤ 0 := iSup_le fun t => le_of_eq <| by
      cases t with
      | zero => simp [evalRand, runRand, PMF.pure_apply]
      | succ t =>
        simp only [evalRand, runRand, stepRand, step, hpc, List.getElem?_cons_zero, pure_bind,
          runRand_halted, ProbComp.eval_pure]
        exact PMF.pure_apply_of_ne _ _ fun heq => hne (by injection heq)
    exact (PMF.mem_support_iff _ _).mp hs
      (nonpos_iff_eq_zero.mp ((h.halted_le store).trans hzero))

/-! ## Finite-horizon Bellman, safety, and reachability primitives -/

/-- Horizon-bounded non-faulting and pointwise peak-frontier invariant on `evalRand`. -/
@[expose] def SafeWithin [DecidableEq ι] (w : ℕ) (p : Program σ B r) (s : State ι r)
    (peakBound : ι → ℕ) (horizon : ℕ) : Prop :=
  ∀ t ≤ horizon, ∀ cfg ∈ (evalRand w p t s).support, cfg.FrontierLe peakBound

/-- Shrink the safety horizon of `SafeWithin`. -/
theorem SafeWithin.anti [DecidableEq ι] {w h₁ h₂ : ℕ} {p : Program σ B r} {s : State ι r}
    {peakBound : ι → ℕ} (h : SafeWithin w p s peakBound h₂) (hle : h₁ ≤ h₂) :
    SafeWithin w p s peakBound h₁ :=
  fun t ht => h t (ht.trans hle)

/-- The initial state of a `SafeWithin` judgment respects `peakBound`. -/
theorem SafeWithin.frontier_le [DecidableEq ι] {w horizon : ℕ} {p : Program σ B r}
    {s : State ι r} {peakBound : ι → ℕ} (h : SafeWithin w p s peakBound horizon) :
    ∀ t, (s.data.addressSpaces t).frontier ≤ peakBound t :=
  h 0 (Nat.zero_le _) (.next s) (by simp [evalRand, runRand])

/-- Finite-horizon expected non-halted steps from `cfg`. -/
@[expose] noncomputable def expectedStepsWithin [DecidableEq ι] (w : ℕ) (p : Program σ B r)
    (N : ℕ) (cfg : Outcome ι r) : ℝ≥0∞ :=
  ∑ t ∈ Finset.range N, (runRand w p t cfg).eval.toOuterMeasure (Outcome.haltedSet ι r)ᶜ

/-- Limiting probability of halting at `store` from `⟨pc, x⟩`. -/
@[expose] noncomputable def haltedReach [DecidableEq ι] (w : ℕ) (p : Program σ B r)
    (store : AddressSpaceStore ι) (pc : ℕ) (x : Data ι r) : ℝ≥0∞ :=
  ⨆ t : ℕ, evalRand w p t ⟨pc, x⟩ (.halt store)

/-- Zero-horizon expected steps vanish. -/
@[simp] theorem expectedStepsWithin_zero [DecidableEq ι] (w : ℕ) (p : Program σ B r)
    (cfg : Outcome ι r) : expectedStepsWithin w p 0 cfg = 0 := by
  simp [expectedStepsWithin]

/-- Halted outcomes accumulate zero non-halted steps. -/
@[simp] theorem expectedStepsWithin_halt [DecidableEq ι] (w : ℕ) (p : Program σ B r) (N : ℕ)
    (store : AddressSpaceStore ι) : expectedStepsWithin w p N (.halt store) = 0 := by
  simp [expectedStepsWithin, Outcome.haltedSet, PMF.toOuterMeasure_pure_apply]

/-- `expectedStepsWithin` is monotone in the truncation horizon `N`. -/
theorem expectedStepsWithin_mono [DecidableEq ι] (w : ℕ) (p : Program σ B r)
    (cfg : Outcome ι r) : Monotone fun N => expectedStepsWithin w p N cfg :=
  fun _ _ hN => Finset.sum_le_sum_of_subset (Finset.range_mono hN)

/-- The supremum of `expectedStepsWithin` over all finite horizons recovers `expectedTime`. -/
theorem iSup_expectedStepsWithin [DecidableEq ι] (w : ℕ) (p : Program σ B r) (s : State ι r) :
    (⨆ N : ℕ, expectedStepsWithin w p N (.next s)) = expectedTime w p s :=
  ENNReal.tsum_eq_iSup_nat.symm

/-- Every finite truncation `expectedStepsWithin` is bounded above by `expectedTime`. -/
theorem expectedStepsWithin_le_expectedTime [DecidableEq ι] (w : ℕ) (p : Program σ B r) (N : ℕ)
    (s : State ι r) : expectedStepsWithin w p N (.next s) ≤ expectedTime w p s :=
  iSup_expectedStepsWithin w p s ▸ le_iSup (fun K => expectedStepsWithin w p K (.next s)) N

/-- One-step Bellman equation for `expectedStepsWithin` decrementing the horizon `N`. -/
theorem expectedStepsWithin_next_succ [DecidableEq ι] (w : ℕ) (p : Program σ B r) (N : ℕ)
    (s : State ι r) :
    expectedStepsWithin w p (N + 1) (.next s) =
      1 + ∑' cfg', (stepRand w p (.next s)).eval cfg' * expectedStepsWithin w p N cfg' := by
  rw [expectedStepsWithin, Finset.sum_range_succ', add_comm]
  have hmem : (Outcome.next s : Outcome ι r) ∈ (Outcome.haltedSet ι r)ᶜ := fun ⟨_, h⟩ => by cases h
  simp only [runRand, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply, hmem, ↓reduceIte,
    ProbComp.eval_bind, PMF.toOuterMeasure_bind_apply]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  simp only [expectedStepsWithin, Finset.mul_sum]

/-! ## Single-step helpers -/

/-- Single-step pure transition of `stepRand` on `Instr.jump`. -/
theorem stepRand_jump [DecidableEq ι] {w pc target : ℕ}
    {p : Program σ B r} {x : Data ι r} (hp : p[pc]? = some (.jump target)) :
    stepRand w p (.next ⟨pc, x⟩) = pure (.next ⟨target, x⟩) := by
  simp [stepRand, step, hp]

/-- Single-step pure transition of `stepRand` on a taken `Instr.branch`. -/
theorem stepRand_branch_pos [DecidableEq ι] {w pc target : ℕ}
    {p : Program σ B r} {cond : Cond r} {x : Data ι r}
    (hp : p[pc]? = some (.branch cond target)) (hc : cond.Holds ⟨x.regs, fun _ => 0⟩) :
    stepRand w p (.next ⟨pc, x⟩) = pure (.next ⟨target, x⟩) := by
  simp [stepRand, step, hp, hc]

/-- Single-step pure transition of `stepRand` on a fall-through `Instr.branch`. -/
theorem stepRand_branch_neg [DecidableEq ι] {w pc target : ℕ}
    {p : Program σ B r} {cond : Cond r} {x : Data ι r}
    (hp : p[pc]? = some (.branch cond target)) (hc : ¬cond.Holds ⟨x.regs, fun _ => 0⟩) :
    stepRand w p (.next ⟨pc, x⟩) = pure (.next ⟨pc + 1, x⟩) := by
  simp [stepRand, step, hp, hc]

/-- Universe-polymorphic law of a non-faulting `Instr.rand` step. -/
theorem eval_stepRand_rand [DecidableEq ι] {w pc : ℕ} {p : Program σ B r}
    {x : Data ι r} {dst src : Fin r}
    (hp : p[pc]? = some (.rand dst src)) (hfit : Fits w (x.regs src)) :
    (stepRand w p (.next ⟨pc, x⟩)).eval =
      (ProbComp.unifFin (x.regs src)).eval.map fun k => .next ⟨pc + 1, x.set dst k.val⟩ := by
  simp only [stepRand, hp, hfit, ↓reduceIte, ProbComp.eval_freeMBind, ProbComp.eval_pure]
  rfl

/-- Propagate `SafeWithin` backward across any pure step to `.next`. -/
theorem safeWithin_of_pure [DecidableEq ι] {w horizon : ℕ} {p : Program σ B r}
    {s s₁ : State ι r} {peakBound : ι → ℕ}
    (hfr : ∀ t, (s.data.addressSpaces t).frontier ≤ peakBound t)
    (hstep : stepRand w p (.next s) = pure (.next s₁))
    (hnext : ∀ k, k + 1 ≤ horizon → SafeWithin w p s₁ peakBound k) :
    SafeWithin w p s peakBound horizon := by
  rintro (_ | k) ht cfg hcfg
  · exact (by simpa [evalRand, runRand] using hcfg : cfg = .next s) ▸ hfr
  · rw [evalRand, runRand, hstep, pure_bind] at hcfg
    exact hnext k ht k le_rfl cfg hcfg

/-- Propagate `SafeWithin` backward across a non-faulting `Instr.rand` instruction. -/
theorem safeWithin_of_rand [DecidableEq ι] {w pc horizon : ℕ} {p : Program σ B r}
    {x : Data ι r} {peakBound : ι → ℕ} {dst src : Fin r}
    (hfr : ∀ t, (x.addressSpaces t).frontier ≤ peakBound t)
    (hp : p[pc]? = some (.rand dst src)) (hfit : Fits w (x.regs src))
    (hnext : ∀ (k : Fin (x.regs src + 1)) (m : ℕ), m + 1 ≤ horizon →
      SafeWithin w p ⟨pc + 1, x.set dst k.val⟩ peakBound m) :
    SafeWithin w p ⟨pc, x⟩ peakBound horizon := by
  rintro (_ | m) ht cfg hcfg
  · exact (by simpa [evalRand, runRand] using hcfg : cfg = .next ⟨pc, x⟩) ▸ hfr
  · rw [evalRand, runRand, ProbComp.eval_bind, eval_stepRand_rand hp hfit, PMF.bind_map,
      PMF.mem_support_bind_iff] at hcfg
    obtain ⟨k, _, hcfg'⟩ := hcfg
    exact hnext k m ht m le_rfl cfg hcfg'

/-- Strictly decrement the truncation horizon across a pure step to `.next`. -/
theorem expectedStepsWithin_succ_of_pure [DecidableEq ι] {w n : ℕ} {p : Program σ B r}
    {s s₁ : State ι r} (hstep : stepRand w p (.next s) = pure (.next s₁)) :
    expectedStepsWithin w p (n + 1) (.next s) = 1 + expectedStepsWithin w p n (.next s₁) := by
  rw [expectedStepsWithin_next_succ, hstep, ProbComp.eval_pure,
    Cslib.Probability.PMF.tsum_pure_mul]

/-- Upper-bound `expectedStepsWithin` across a pure step to `.next`. -/
theorem expectedStepsWithin_le_of_pure [DecidableEq ι] {w N : ℕ} {p : Program σ B r}
    {s s₁ : State ι r} (hstep : stepRand w p (.next s) = pure (.next s₁)) :
    expectedStepsWithin w p N (.next s) ≤ 1 + expectedStepsWithin w p N (.next s₁) := by
  cases N with
  | zero => simp
  | succ n =>
    exact (expectedStepsWithin_succ_of_pure hstep).trans_le
      (add_le_add le_rfl (expectedStepsWithin_mono w p _ (Nat.le_succ n)))

/-- Propagate `haltedReach` backward across a pure step to `.next`. -/
theorem haltedReach_le_of_pure [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {store : AddressSpaceStore ι} {s s₁ : State ι r}
    (hstep : stepRand w p (.next s) = pure (.next s₁)) :
    haltedReach w p store s₁.pc s₁.data ≤ haltedReach w p store s.pc s.data :=
  iSup_le fun t => le_iSup_of_le (t + 1) <| by simp [evalRand, runRand, hstep]

/-- Propagate `haltedReach` backward across a non-faulting `Instr.rand` step. -/
theorem haltedReach_le_of_rand [DecidableEq ι] {w pc : ℕ} {p : Program σ B r}
    {store : AddressSpaceStore ι} {x : Data ι r} {dst src : Fin r}
    (hp : p[pc]? = some (.rand dst src)) (hfit : Fits w (x.regs src)) :
    (∑' k : Fin (x.regs src + 1), (ProbComp.unifFin (x.regs src)).eval k *
      haltedReach w p store (pc + 1) (x.set dst k.val)) ≤ haltedReach w p store pc x := by
  have hsum (t : ℕ) : (∑' k : Fin (x.regs src + 1), (ProbComp.unifFin (x.regs src)).eval k *
      evalRand w p t ⟨pc + 1, x.set dst k.val⟩ (.halt store)) =
      evalRand w p (t + 1) ⟨pc, x⟩ (.halt store) := by
    simp only [evalRand, runRand, ProbComp.eval_bind, eval_stepRand_rand hp hfit, PMF.bind_map,
      PMF.bind_apply]
    rfl
  calc (∑' k, (ProbComp.unifFin (x.regs src)).eval k *
        haltedReach w p store (pc + 1) (x.set dst k.val))
      = ⨆ t : ℕ, ∑' k, (ProbComp.unifFin (x.regs src)).eval k *
          evalRand w p t ⟨pc + 1, x.set dst k.val⟩ (.halt store) := by
        simp_rw [haltedReach, ENNReal.mul_iSup]
        exact ENNReal.tsum_iSup_of_monotone fun k _ _ ht =>
          mul_le_mul_right (absorbing_mass_mono (fun m => runRand_halted w p m store) ht) _
    _ = ⨆ t : ℕ, evalRand w p (t + 1) ⟨pc, x⟩ (.halt store) := by simp_rw [hsum]
    _ ≤ ⨆ t : ℕ, evalRand w p t ⟨pc, x⟩ (.halt store) :=
        iSup_le fun t => le_iSup (fun k => evalRand w p k ⟨pc, x⟩ (.halt store)) (t + 1)

/-! ## Pure-trace collapse and assembly transfer for `CodeExecPeak` -/

private def PureRun [DecidableEq ι] (w : ℕ) (p : Program σ B r) (k : ℕ)
    (s₁ s₂ : State ι r) (peak : ι → ℕ) : Prop :=
  runRand w p k (.next s₁) = pure (.next s₂) ∧
    ∀ j ≤ k, ∃ s, runRand w p j (.next s₁) = pure (.next s) ∧
      ∀ t, (s.data.addressSpaces t).frontier ≤ peak t

private theorem pureRun_refl [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {s : State ι r} {peak : ι → ℕ} (hfr : ∀ t, (s.data.addressSpaces t).frontier ≤ peak t) :
    PureRun w p 0 s s peak :=
  ⟨rfl, fun _ hj => ⟨s, Nat.le_zero.mp hj ▸ rfl, hfr⟩⟩

private theorem pureRun_step [DecidableEq ι] {w k : ℕ} {p : Program σ B r}
    {s₁ s₂ s₃ : State ι r} {peak : ι → ℕ}
    (hstep : stepRand w p (.next s₁) = pure (.next s₂))
    (hfr : ∀ t, (s₁.data.addressSpaces t).frontier ≤ peak t)
    (hrest : PureRun w p k s₂ s₃ peak) :
    PureRun w p (k + 1) s₁ s₃ peak := by
  refine ⟨by rw [runRand, hstep, pure_bind, hrest.1], fun j hj => ?_⟩
  cases j with
  | zero => exact ⟨s₁, rfl, hfr⟩
  | succ j =>
    rw [runRand, hstep, pure_bind]
    exact hrest.2 j (Nat.le_of_succ_le_succ hj)

private theorem pureRun_step_same [DecidableEq ι] {w k : ℕ} {p : Program σ B r}
    {s₁ s₂ s₃ : State ι r} {peak : ι → ℕ}
    (hstep : stepRand w p (.next s₁) = pure (.next s₂)) (hdata : s₂.data = s₁.data)
    (hrest : PureRun w p k s₂ s₃ peak) :
    PureRun w p (k + 1) s₁ s₃ peak := by
  obtain ⟨s, hs, hfr⟩ := hrest.2 0 (Nat.zero_le _)
  cases (PFunctor.FreeM.pure_inj _ _).mp hs
  exact pureRun_step hstep (hdata ▸ hfr) hrest

private theorem pureRun_trans [DecidableEq ι] {w k₁ k₂ : ℕ} {p : Program σ B r}
    {s₁ s₂ s₃ : State ι r} {p₁ p₂ : ι → ℕ}
    (h₁ : PureRun w p k₁ s₁ s₂ p₁) (h₂ : PureRun w p k₂ s₂ s₃ p₂) :
    PureRun w p (k₁ + k₂) s₁ s₃ (fun t => max (p₁ t) (p₂ t)) := by
  refine ⟨by rw [runRand_add, h₁.1, pure_bind, h₂.1], fun j hj => ?_⟩
  by_cases hjk : j ≤ k₁
  · obtain ⟨s, hs, hfr⟩ := h₁.2 j hjk
    exact ⟨s, hs, fun t => (hfr t).trans (Nat.le_max_left _ _)⟩
  · obtain ⟨m, rfl⟩ : ∃ m, j = k₁ + m := ⟨j - k₁, by omega⟩
    rw [runRand_add, h₁.1, pure_bind]
    obtain ⟨s, hs, hfr⟩ := h₂.2 m (by omega)
    exact ⟨s, hs, fun t => (hfr t).trans (Nat.le_max_right _ _)⟩

private theorem pureRun_iter [DecidableEq ι] {w n₁ n₂ pc bodyPc bodySize loopSize : ℕ}
    {p : Program σ B r} {x : Data ι r} {mid post : Data ι r → (ι → ℕ) → Prop}
    (hstep : stepRand w p (.next ⟨pc, x⟩) = pure (.next ⟨bodyPc, x⟩))
    (hback : p[bodyPc + bodySize]? = some (.jump pc))
    (hb : ∃ k₁ y p₁, k₁ ≤ n₁ ∧ mid y p₁ ∧ PureRun w p k₁ ⟨bodyPc, x⟩
      ⟨bodyPc + bodySize, y⟩ p₁)
    (hl : ∀ y p₁, mid y p₁ → ∃ k₂ z p₂, k₂ ≤ n₂ ∧ post z (fun t => max (p₁ t) (p₂ t)) ∧
      PureRun w p k₂ ⟨pc, y⟩ ⟨pc + loopSize, z⟩ p₂) :
    ∃ k z pk, k ≤ n₁ + n₂ + 2 ∧ post z pk ∧
      PureRun w p k ⟨pc, x⟩ ⟨pc + loopSize, z⟩ pk := by
  obtain ⟨k₁, y, p₁, hk₁, hy, hr₁⟩ := hb
  obtain ⟨k₂, z, p₂, hk₂, hz, hr₂⟩ := hl y p₁ hy
  exact ⟨k₁ + (k₂ + 1) + 1, z, _, by omega, hz, pureRun_step_same hstep rfl
    (pureRun_trans hr₁ (pureRun_step_same (stepRand_jump hback) rfl hr₂))⟩

/-- An assembled `CodeExecPeak` subprogram executes purely in `k ≤ bound` steps to
`.next ⟨pc + c.size, y⟩` for some `(y, peak)` satisfying `mid`, keeping every intermediate state at
step `j ≤ k` a `.next` state with frontiers pointwise at most `peak`. -/
theorem CodeExecPeak.runRand_pure [DecidableEq ι] {w bound pc : ℕ} {c : Code σ B r}
    {x : Data ι r} {mid : Data ι r → (ι → ℕ) → Prop} (h : CodeExecPeak w c x mid bound)
    {p : Program σ B r} (hp : Cslib.Program.Contains p pc (c.assemble pc)) :
    ∃ (k : ℕ) (y : Data ι r) (peak : ι → ℕ), k ≤ bound ∧ mid y peak ∧
      runRand w p k (.next ⟨pc, x⟩) = pure (.next ⟨pc + c.size, y⟩) ∧
      ∀ j ≤ k, ∃ s, runRand w p j (.next ⟨pc, x⟩) = pure (.next s) ∧
        ∀ t, (s.data.addressSpaces t).frontier ≤ peak t := by
  change ∃ k y peak, k ≤ bound ∧ mid y peak ∧ PureRun w p k ⟨pc, x⟩ ⟨pc + c.size, y⟩ peak
  induction h generalizing pc with
  | skip hx => exact ⟨0, _, _, le_rfl, hx, pureRun_refl fun _ => le_rfl⟩
  | op heval hx =>
    exact ⟨1, _, _, le_rfl, hx, pureRun_step
      (by simp [stepRand, step, Atom.toInstr, hp.head, heval])
      (fun _ => Nat.le_max_left _ _) (pureRun_refl fun _ => Nat.le_max_right _ _)⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨k₁, y, p₁, hk₁, hy, hr₁⟩ := ih₁ hp.append_left
    obtain ⟨k₂, z, p₂, hk₂, hz, hr₂⟩ := ih₂ y p₁ hy (contains_seq_right hp)
    exact ⟨k₁ + k₂, z, _, Nat.add_le_add hk₁ hk₂, hz, by
      simpa only [Cslib.Program.Code.size, Nat.add_assoc] using pureRun_trans hr₁ hr₂⟩
  | @branch_pos _ pos neg _ _ _ hc _ ih =>
    have hpc : pc + neg.size + 2 + pos.size = pc + (neg.size + pos.size + 2) := by omega
    obtain ⟨k, y, pk, hk, hy, hr⟩ := ih (contains_branch_pos hp)
    exact ⟨k + 1, y, pk, Nat.add_le_add_right hk 1, hy,
      pureRun_step_same (stepRand_branch_pos hp.head hc) rfl
        (by simpa only [Cslib.Program.Code.size, hpc] using hr)⟩
  | branch_neg hc _ ih =>
    obtain ⟨k, y, pk, hk, hy, hr⟩ := ih hp.cons_tail.append_left
    obtain ⟨_, hs, hfy⟩ := hr.2 k le_rfl
    cases (PFunctor.FreeM.pure_inj _ _).mp (hs.symm.trans hr.1)
    have hr' := pureRun_trans hr (pureRun_step_same (stepRand_jump (contains_branch_jump hp)) rfl
      (pureRun_refl fun _ => le_rfl))
    have hpk : (fun t => max (pk t) (y.addressSpaces t).frontier) = pk :=
      funext fun t => Nat.max_eq_left (hfy t)
    exact ⟨k + 1 + 1, y, pk, by omega, hy, pureRun_step_same (stepRand_branch_neg hp.head hc) rfl
      (by simpa only [Cslib.Program.Code.size, Nat.add_assoc, hpk] using hr')⟩
  | loop_exit hc hx =>
    exact ⟨2, _, _, le_rfl, hx, pureRun_step_same (stepRand_branch_neg hp.head hc) rfl
      (pureRun_step_same (stepRand_jump hp.cons_tail.head) rfl (by
        simpa only [Cslib.Program.Code.size, Nat.add_assoc] using pureRun_refl fun _ => le_rfl))⟩
  | loopUntil_exit hc hx =>
    exact ⟨1, _, _, le_rfl, hx, pureRun_step_same (stepRand_branch_pos hp.head hc) rfl (by
      simpa only [Cslib.Program.Code.size, Nat.add_assoc] using pureRun_refl fun _ => le_rfl)⟩
  | loop_iter hc _ _ ihb ihl =>
    exact pureRun_iter (stepRand_branch_pos hp.head hc) (contains_loop_back hp)
      (ihb (contains_loop_body hp)) (fun y p₁ hy => ihl y p₁ hy hp)
  | loopUntil_iter hc _ _ ihb ihl =>
    exact pureRun_iter (stepRand_branch_neg hp.head hc) (contains_loopUntil_back hp)
      (ihb hp.cons_tail.append_left) (fun y p₁ hy => ihl y p₁ hy hp)
  | mono _ hpost hb ih =>
    obtain ⟨k, y, pk, hk, hy, hr⟩ := ih hp
    exact ⟨k, y, pk, hk.trans hb, hpost y pk hy, hr⟩

/-- Finite-horizon Bellman inequality for an assembled `CodeExecPeak` subprogram. -/
theorem CodeExecPeak.expectedStepsWithin_assemble [DecidableEq ι] {w bound pc N : ℕ}
    {c : Code σ B r} {x : Data ι r} {mid : Data ι r → (ι → ℕ) → Prop}
    (h : CodeExecPeak w c x mid bound) {p : Program σ B r}
    (hp : Cslib.Program.Contains p pc (c.assemble pc)) :
    expectedStepsWithin w p N (.next ⟨pc, x⟩) ≤
      (bound : ℝ≥0∞) + ⨆ (y : Data ι r) (_ : ∃ peak, mid y peak),
        expectedStepsWithin w p N (.next ⟨pc + c.size, y⟩) := by
  obtain ⟨k, y, peak, hk, hy, hrun, _⟩ := h.runRand_pure hp
  have hprefix (j : ℕ) (hj : j ≤ bound) : expectedStepsWithin w p j (.next ⟨pc, x⟩) ≤
      (bound : ℝ≥0∞) :=
    (Finset.sum_le_sum fun _ _ => Cslib.Probability.PMF.toOuterMeasure_le_one _ _).trans <| by
      simpa using hj
  rcases le_total N k with hNk | hkN
  · exact (hprefix N (hNk.trans hk)).trans le_self_add
  · obtain ⟨m, rfl⟩ : ∃ m, N = k + m := ⟨N - k, by omega⟩
    rw [expectedStepsWithin, Finset.sum_range_add]
    refine add_le_add (hprefix k hk) ?_
    have htail : ∑ j ∈ Finset.range m,
        (runRand w p (k + j) (.next ⟨pc, x⟩)).eval.toOuterMeasure (Outcome.haltedSet ι r)ᶜ =
        expectedStepsWithin w p m (.next ⟨pc + c.size, y⟩) :=
      Finset.sum_congr rfl fun _ _ => by rw [runRand_add, hrun, pure_bind]
    exact htail ▸ (expectedStepsWithin_mono w p _ (Nat.le_add_left m k)).trans
      (le_iSup₂_of_le (i := y) (j := Exists.intro peak hy) le_rfl)

/-- Horizon-bounded safety and peak-frontier transfer for an assembled `CodeExecPeak` subprogram. -/
theorem CodeExecPeak.safeWithin_assemble [DecidableEq ι] {w bound pc horizon : ℕ}
    {c : Code σ B r} {x : Data ι r} {peakBound : ι → ℕ} {mid : Data ι r → (ι → ℕ) → Prop}
    (h : CodeExecPeak w c x mid bound) (hpeak : ∀ y peak, mid y peak → ∀ t, peak t ≤ peakBound t)
    {p : Program σ B r} (hp : Cslib.Program.Contains p pc (c.assemble pc))
    (hcont : ∀ y peak, mid y peak → SafeWithin w p ⟨pc + c.size, y⟩ peakBound horizon) :
    SafeWithin w p ⟨pc, x⟩ peakBound horizon := by
  intro t ht cfg hcfg
  obtain ⟨k, y, peak, _, hy, hrun, hsteps⟩ := h.runRand_pure hp
  rcases le_total t k with htk | hkt
  · obtain ⟨s, hs, hfr⟩ := hsteps t htk
    rw [evalRand, hs, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hcfg
    exact hcfg ▸ fun i => (hfr i).trans (hpeak y peak hy i)
  · obtain ⟨m, rfl⟩ : ∃ m, t = k + m := ⟨t - k, by omega⟩
    rw [evalRand, runRand_add, hrun, pure_bind] at hcfg
    exact hcont y peak hy m (by omega) cfg hcfg

/-- Halting-reachability transfer for an assembled `CodeExecPeak` subprogram. -/
theorem CodeExecPeak.le_haltedReach_assemble [DecidableEq ι] {w bound pc : ℕ} {c : Code σ B r}
    {x : Data ι r} {store : AddressSpaceStore ι} {mid : Data ι r → (ι → ℕ) → Prop}
    (h : CodeExecPeak w c x mid bound) {p : Program σ B r}
    (hp : Cslib.Program.Contains p pc (c.assemble pc)) :
    (⨅ (y : Data ι r) (_ : ∃ peak, mid y peak), haltedReach w p store (pc + c.size) y) ≤
      haltedReach w p store pc x := by
  obtain ⟨k, y, peak, _, hy, hrun, _⟩ := h.runRand_pure hp
  refine (iInf₂_le y ⟨peak, hy⟩).trans <| iSup_le fun t =>
    le_iSup_of_le (k + t) (le_of_eq ?_)
  simp only [evalRand, runRand_add, hrun, pure_bind]

end Cslib.WordRAM.AddressSpace

end
