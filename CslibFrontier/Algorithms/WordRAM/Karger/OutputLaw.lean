/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Karger.Graph
public import CslibFrontier.Algorithms.Lean.Karger.Contraction
public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Computability.WordRAM.Randomized.Law
public import CslibFrontier.Computability.WordRAM.Time

/-!
# Compiled minimum-cut programs from an output law

The basic Karger and recursive Karger–Stein programs share the same final step: compile a
structured code whose observed word has a law supported on non-trivial cut weights. This module
transports that law to halted configurations, retaining supported-path halt and random-call
bounds, bounded data and the exact memory frame. Their amplification loops also share the update
of the best cut weight after each trial.

## Main results

* `Cslib.Algorithms.WordRAM.Karger.program_of_law`: compiled halt, call, cut and probability
  contracts from the existing `ExecRandLaw`.
* `Cslib.Algorithms.WordRAM.Karger.minUpdate_exec`: the running-minimum update on any registers,
  with its register frame.
* `Cslib.Algorithms.WordRAM.Karger.minRunsLoop_law`: an amplification loop whose trials fold
  fresh answers of one law into the best value observes `Lean.Karger.minRuns`.

## References

Extracted unchanged from the Karger word-RAM endpoint proof; the algorithm-specific mathematics
belongs to its specification law.
-/

public section

namespace Cslib.Algorithms.WordRAM.Karger

open Cslib.WeightedCut Cslib.WordRAM

/-- A compiled program whose output word has the law `μ`, supported on the weights of non-trivial
cuts of `W`, halts on every path with such a weight, and outputs `minCut W` with at least the
probability that `μ` gives it; it fails to do so with at most the probability that `μ` gives the
other values. -/
theorem program_of_law {r R T T' n w : ℕ} {c : Code .standard r} {out : Fin r}
    {input : List ℕ} {F : Finset ℕ} {W : Fin n → Fin n → ℕ} {μ : PMF ℕ}
    (h : ExecRandLaw w c (.init input) (fun y => Modifies F (Data.init (r := r) input).mem y.mem)
      T R (fun y => y.regs out) μ) (hT : T + 1 ≤ T') (hfit : InputFits w input)
    (hμ : ∀ v ∈ μ.support, ∃ C : Finset (Fin n), IsNonTrivialCut C ∧ v = cutWeight W C) :
    RandHaltsWithin w (c.program out) (.init input) T' ∧
    RandCallsBounded w (c.program out) (.init input) T' R ∧
    (∀ cfg ∈ (runRand w (c.program out) T' (.running (.init input))).support,
      ∃ (y : Data r) (C : Finset (Fin n)),
        cfg = .halted (cutWeight W C) y ∧ y.Bounded w ∧ IsNonTrivialCut C ∧
        minCut W ≤ cutWeight W C ∧ Modifies F (Data.init (r := r) input).mem y.mem) ∧
    μ.toOuterMeasure {v | (v : ℕ∞) = minCut W} ≤
      (evalRand w (c.program out) T' (.init input)).toOuterMeasure
        {cfg | ∃ v y, cfg = .halted v y ∧ (v : ℕ∞) = minCut W} ∧
    (evalRand w (c.program out) T' (.init input)).toOuterMeasure
        {cfg | ∀ v y, cfg = .halted v y → (v : ℕ∞) ≠ minCut W} ≤
      μ.toOuterMeasure {v | (v : ℕ∞) ≠ minCut W} := by
  obtain ⟨hhalt, hcalls, hpost, hlaw⟩ :=
    h.program out hT (fun | .halted v _ => v | _ => 0) fun _ _ => rfl
  refine ⟨hhalt, hcalls, fun cfg hcfg => ?_, ?_, ?_⟩
  · obtain ⟨y, rfl, hmod⟩ := hpost cfg hcfg
    obtain ⟨C, hC, hv⟩ := hμ (y.regs out) <| by
      rw [← hlaw, PMF.mem_support_map_iff]
      exact ⟨_, by rwa [support_evalRand], rfl⟩
    exact ⟨y, C, by rw [hv], (runRand_bounded_init hfit hcfg).2, hC, minCut_le_cutWeight W hC,
      hmod⟩
  · rw [← hlaw, PMF.toOuterMeasure_map_apply]
    refine PMF.toOuterMeasure_mono _ fun cfg ⟨hv, hcfg⟩ => ?_
    obtain ⟨y, rfl, -⟩ := hpost cfg (by rwa [support_evalRand] at hcfg)
    exact ⟨y.regs out, y, rfl, hv⟩
  · rw [← hlaw, PMF.toOuterMeasure_map_apply]
    refine PMF.toOuterMeasure_mono _ fun cfg ⟨hne, hcfg⟩ hv => ?_
    obtain ⟨y, rfl, -⟩ := hpost cfg (by rwa [support_evalRand] at hcfg)
    exact hne (y.regs out) y rfl hv

/-- The running-minimum update shared by the amplification loops, on any registers: on the first
trial (`trial` equal to the zero register) it records `val` in `best`, and afterwards the smaller
of `val` and `best`. It runs within five instructions and changes no other register or memory. -/
theorem minUpdate_exec {r w : ℕ} {trial zero val best : Fin r} (hbz : best ≠ zero)
    {x : Data r} (hz : x.regs zero = 0) :
    ∃ y, ExecWithin (B := .standard) w ram[
        if trial = zero then [ best ← val ] else [
          if val < best then [ best ← val ] else [ zero ← #0 ] ]] x y 5 ∧
      y.mem = x.mem ∧
      y.regs best = (if x.regs trial = 0 then x.regs val else min (x.regs val) (x.regs best)) ∧
      ∀ i, i ≠ best → y.regs i = x.regs i := by
  have hset (v : ℕ) : ∀ i, i ≠ best → (x.set best v).regs i = x.regs i := fun i hi => by
    simp only [Data.set_regs, Function.update_of_ne hi]
  have e_copy : ExecWithin (B := .standard) w ram[ best ← val ] x (x.set best (x.regs val)) 1 :=
    (Exec.copy (B := .standard) (w := w) (d := best) (s := val) (x := x)).within
  by_cases hi0 : x.regs trial = 0
  · exact ⟨_, (ExecWithin.branch_pos (by simp [Cond.holds_eq, hz, hi0]) e_copy).mono (by omega),
      rfl, by simp [hi0], hset _⟩
  have hc : ¬(Cond.eq trial zero).Holds x := by simp [Cond.holds_eq, hz, hi0]
  by_cases hlt : x.regs val < x.regs best
  · exact ⟨_, (ExecWithin.branch_neg hc
      (ExecWithin.branch_pos (cond := .lt val best) hlt e_copy)).mono
      (by omega), rfl, by simp [hi0, Nat.min_eq_left hlt.le], hset _⟩
  · refine ⟨_, (ExecWithin.branch_neg hc (ExecWithin.branch_neg (cond := .lt val best) hlt
      (ExecWithin.const (fits_zero w)))).mono (by omega), rfl, ?_, fun i _ => ?_⟩
    · simp [Data.set_regs, Function.update_of_ne hbz, hi0, Nat.min_eq_right (not_lt.mp hlt)]
    · rcases eq_or_ne i zero with rfl | hiz
      · simp [hz]
      · simp only [Data.set_regs, Function.update_of_ne hiz]

/-- The amplification loop shared by the Karger programs. Suppose each of `R ≥ 1` trials `i` of
`body` keeps the invariant, runs within `T` instructions and `Q` `rand` calls, and observes in
`best` a fresh answer of law `μ`, taken as is on the first trial and as the minimum with `best`
after. Then `rem` remaining trials from trial `i` observe `Lean.Karger.minRuns rem` (from the first
trial) or `rem` more `Lean.Karger.minStep`s from `best`, within `S ≥ T + 2` instructions per
trial. -/
theorem minRunsLoop_law {r w R T S Q : ℕ} {body : Code .standard r} {trial trials best : Fin r}
    {Inv : ℕ → Data r → Prop} {μ : PMF ℕ} (hR : 1 ≤ R) (hT : T + 2 ≤ S)
    (htrial : ∀ i x, Inv i x → x.regs trial = i) (htrials : ∀ i x, Inv i x → x.regs trials = R)
    (hbody : ∀ i x, i < R → Inv i x → ExecRandLaw w body x (Inv (i + 1)) T Q
      (fun y => y.regs best) (μ.map fun v => if i = 0 then v else min v (x.regs best))) :
    ∀ (rem i : ℕ) (x : Data r), i + rem = R → Inv i x →
      ExecRandLaw w ram[while trial < trials do [ ⟪body⟫ ]] x (Inv R) (rem * S + 2) (rem * Q)
        (fun y => y.regs best)
        (OracleComp.evalWith (fun _ => μ)
          (if i = 0 then Lean.Karger.minRuns rem
            else OracleComp.iterate rem Lean.Karger.minStep (x.regs best))) := by
  intro rem
  induction rem with
  | zero =>
    intro i x hiR hinv
    obtain rfl : i = R := by omega
    rw [ite_eq_right (by omega)]
    exact (ExecRandLaw.loop_exit
      (by simp [Cond.holds_lt, htrial _ _ hinv, htrials _ _ hinv]) hinv).mono
      (fun _ h => h) (by omega) (Nat.zero_le _)
  | succ rem ih =>
    intro i x hiR hinv
    have hc : (Cond.lt trial trials).Holds x := by
      simp [Cond.holds_lt, htrial _ _ hinv, htrials _ _ hinv]; omega
    refine ((ExecRandLaw.loop_iter hc (hbody i x (by omega) hinv)
      (κ := fun b => OracleComp.evalWith (fun _ => μ)
        (OracleComp.iterate rem Lean.Karger.minStep b)) fun y hy => by
          simpa only [ite_eq_right (Nat.succ_ne_zero i)] using ih (i + 1) y (by omega) hy
      ).congr_law ?_).mono (fun _ h => h) (by rw [add_one_mul]; omega)
      (by rw [add_one_mul]; omega)
    by_cases hi : i = 0 <;>
      simp [hi, Lean.Karger.minRuns, OracleComp.iterate_succ_bind, Lean.Karger.minStep,
        Function.comp_def]

end Cslib.Algorithms.WordRAM.Karger
