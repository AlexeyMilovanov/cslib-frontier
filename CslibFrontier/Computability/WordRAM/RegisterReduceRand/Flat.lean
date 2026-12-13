/-
Copyright (c) 2026 Renfei Zhou, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RegisterReduce
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
import CslibFrontier.Foundations.Relation.RelatesWithinSteps
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.SuppCases

/-!
# Flat randomized lifting for the word-RAM three-register reduction

Companion randomized flat-program simulation layer for
`CslibFrontier.Computability.WordRAM.RegisterReduce`.

## Main definitions

* `Cslib.WordRAM.RegisterReduce.RandAccessBounded`: fault-free randomized reachability with every
  executed data access strictly below address frontier `L`.
* `Cslib.WordRAM.RegisterReduce.liftHaltedEvent`: lifted halting event via `decode`.
* `Cslib.WordRAM.RegisterReduce.haltedEvent`: source halting event.

## Main results

* `Cslib.WordRAM.RegisterReduce.reduceProgram_faultFree`: randomized flat `reduceProgram` is
  fault-free whenever source runs satisfy `RandAccessBounded`.
* `Cslib.WordRAM.RegisterReduce.reduceProgram_iSup_halted_eq`: exact supremum halting-event
  probability preservation for randomized flat `reduceProgram`.
* `Cslib.WordRAM.RegisterReduce.reduceProgram_almostSurelyHalts`: almost-sure halting preservation.
* `Cslib.WordRAM.RegisterReduce.randFaultFree_of_accessBounded`: `RandAccessBounded` implies
  `RandFaultFree`.
* `Cslib.WordRAM.RegisterReduce.reduceProgram_expectedTime_le`: expected-time bound
  `expectedTime ≤ 14 * T + 6` for randomized flat `reduceProgram`.
* `Cslib.WordRAM.RegisterReduce.randAccessBounded_of_faultFree`: `RandFaultFree` from `w`-bounded
  input implies `RandAccessBounded` at frontier `2 ^ w`.
* `Cslib.WordRAM.RegisterReduce.reduceProgram_expectedTime_le_of_bitSpace`,
  `Cslib.WordRAM.RegisterReduce.reduceProgram_expectedTime_le_succ_width`: no-headroom
  expected-time corollaries.
-/

public section

namespace Cslib.WordRAM.RegisterReduce

open Cslib.WordRAM
open Cslib.Probability
open scoped ENNReal

section Flat

variable {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B)

/-- Every reachable running configuration from `s` never faults under `stepRand` and keeps all
`op` memory accesses strictly below `L`. -/
@[expose] def RandAccessBounded (w L : ℕ) (p : Program B r) (s : State r) : Prop :=
  ∀ t u, RandCfg.running u ∈ (evalRand w p t s).support →
    RandCfg.faulted ∉ (stepRand w p (.running u)).eval.support ∧
      ∀ o, p[u.pc]? = some (.op o) → o.BoundedAccess L u.data

/-- Predicate lifting a halting event `A : ℕ × Data r → Prop` across `decode base off slots`. -/
@[expose] def liftHaltedEvent (base off slots : ℕ) (A : ℕ × Data r → Prop) : Set (RandCfg 3) :=
  {cfg | ∃ v d, cfg = .halted v d ∧ A (v, decode base off slots d)}

/-- Source halting event corresponding to `A : ℕ × Data r → Prop`. -/
@[expose] def haltedEvent (A : ℕ × Data r → Prop) : Set (RandCfg r) :=
  {cfg | ∃ v d, cfg = .halted v d ∧ A (v, d)}

private def liftRandCfg {r : ℕ} (base off slots door : ℕ) (offs : ℕ → ℕ) :
    RandCfg r → RandCfg 3
  | .running z => .running ⟨offs z.pc, emb base off slots door z.data⟩
  | .halted v d0 => .halted v (embWith base off slots door v 0 d0)
  | .faulted => .faulted

private theorem runs_prefix_of_le {w' k d : ℕ} {prog : Program B 3} {a b : State 3}
    (h : Runs w' prog a b d) (hk : k ≤ d) : ∃ mid, Runs w' prog a mid k :=
  let ⟨mid, h1, _⟩ := Relation.RelatesInSteps.add_iff.mp (Nat.add_sub_cancel' hk ▸ h)
  ⟨mid, h1⟩

private theorem rand_step_sim_mid {w' : ℕ} {prog : Program B 3} {s' z : State 3} {d T : ℕ}
    (hr : Runs w' prog s' z d) (hT : T ≤ d) :
    ∀ cfg ∈ (evalRand w' prog T s').support, ∃ q, cfg = .running q := by
  obtain ⟨mid, hm⟩ := runs_prefix_of_le hr hT
  intro cfg hc
  rw [evalRand, runRand_eq_pure_running_of_runs hm, ProbComp.eval_pure] at hc
  exact ⟨mid, (PMF.mem_support_pure_iff _ _).mp hc⟩

private theorem rand_step_sim_det (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L basePC : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {p : Program B r}
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p))
    {u t : State r} (hb : ∀ o, p[u.pc]? = some (.op o) → o.BoundedAccess L u.data)
    (hst : Next w p u t) (hsr : stepRand w p (.running u) = pure (.running t)) :
    let w' := targetWidth subWidth w
    let offs := programOffset φ subWidth off slots basePC p
    ∃ d, 1 ≤ d ∧ d ≤ dilation ∧
      (∀ T < d, ∀ cfg ∈ (evalRand w' prog T ⟨offs u.pc, emb base off slots door u.data⟩).support,
        ∃ z, cfg = .running z) ∧
      (runRand w' prog d (.running ⟨offs u.pc, emb base off slots door u.data⟩)).eval =
        (stepRand w p (.running u)).eval.map (liftRandCfg base off slots door offs) := by
  obtain ⟨d, hd1, hd2, hr⟩ := next_step_sim φ hArity hw hlay (door := door) hprog hst hb
  refine ⟨d, hd1, hd2, fun T hT => rand_step_sim_mid hr hT.le, ?_⟩
  rw [runRand_eq_pure_running_of_runs hr, hsr, ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
  rfl

private theorem rand_step_sim_rand_pre (subWidth : Bool) (w base off slots door L basePC : ℕ)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {p : Program B r}
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p))
    {u : State r} {dst src : Fin r} (hpc : p[u.pc]? = some (.rand dst src))
    (hfit : Fits w (u.data.regs src)) :
    let w' := targetWidth subWidth w
    let offs := programOffset φ subWidth off slots basePC p
    let s' : State 3 := ⟨offs u.pc, emb base off slots door u.data⟩
    (∀ T ≤ 3, ∀ cfg ∈ (evalRand w' prog T s').support, ∃ q, cfg = .running q) ∧
      (∀ rem, (runRand w' prog (4 + rem) (.running s')).eval =
        (ProbComp.unifFin (u.data.regs src)).eval.bind fun k =>
          (runRand w' prog rem (.running ⟨offs u.pc + 3 + 1,
            embWith base off slots door k.val 0 u.data⟩)).eval) ∧
      (∀ k : ℕ, Runs w' prog ⟨offs u.pc + 3 + 1, embWith base off slots door k 0 u.data⟩
        ⟨offs (u.pc + 1), emb base off slots door (u.data.set dst k)⟩ 5) := by
  obtain ⟨hc, hsucc⟩ := contains_emitRand φ subWidth off slots basePC p hprog hpc
  have h1 := size_loadReg φ off src r0 ▸ (loadReg_r0_execBoundedExact φ hlay u.data src
    (door := door) (v0 := 0) (v1 := 0)).toExec.runs hc.append_left
  have hrest := hc.append_right
  rw [Cslib.Program.Code.length_assemble,
    show Cslib.Program.Code.size (loadReg φ off src r0) = 3 from rfl] at hrest
  refine ⟨fun _ hT => rand_step_sim_mid h1 hT, fun rem => ?_, fun k => ?_⟩
  · rw [show 4 + rem = 3 + 1 + rem by omega, runRand_add, runRand_add,
      show emb base off slots door u.data = embWith base off slots door 0 0 u.data from rfl,
      runRand_eq_pure_running_of_runs h1, pure_bind, runRand_succ,
      stepRand_rand_of_fits hrest.head (by simpa [embWith] using fits_targetWidth hfit)]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      runRand_zero, set_embWith_r0]
    rfl
  · rw [hsucc]
    simpa [storeReg, clearScratch, Code.size, Cslib.Program.Code.size, Nat.add_assoc] using
      (storeAndClear_exec φ hlay u.data dst (door := door) (v := k) (v1' := 0)).toExec.runs
        (by simpa [Code.assemble, compileRand] using hrest.cons_tail)

private theorem rand_step_sim (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L basePC : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {p : Program B r}
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p))
    {u : State r} (hnf : RandCfg.faulted ∉ (stepRand w p (.running u)).eval.support)
    (hb : ∀ o, p[u.pc]? = some (.op o) → o.BoundedAccess L u.data) :
    let w' := targetWidth subWidth w
    let offs := programOffset φ subWidth off slots basePC p
    ∃ d, 1 ≤ d ∧ d ≤ dilation ∧
      (∀ T < d, ∀ cfg ∈ (evalRand w' prog T ⟨offs u.pc, emb base off slots door u.data⟩).support,
        ∃ z, cfg = .running z) ∧
      (runRand w' prog d (.running ⟨offs u.pc, emb base off slots door u.data⟩)).eval =
        (stepRand w p (.running u)).eval.map (liftRandCfg base off slots door offs) := by
  rcases hpc : p[u.pc]? with _ | instr
  · exact absurd (by simp [stepRand_none hpc]) hnf
  cases instr with
  | op o =>
    rcases ho : o.eval w u.data with _ | y
    · exact absurd (by simp [stepRand_op_fault hpc ho]) hnf
    exact rand_step_sim_det φ hArity hw hlay hprog hb (by simp [Next, step, hpc, ho])
      (stepRand_op hpc ho)
  | jump _ =>
    exact rand_step_sim_det φ hArity hw hlay hprog hb (by simp [Next, step, hpc])
      (stepRand_jump hpc)
  | branch _ _ =>
    exact rand_step_sim_det φ hArity hw hlay hprog hb (by simp [Next, step, hpc])
      (stepRand_branch hpc)
  | halt i =>
    have hc := contains_emitHalt φ subWidth off slots basePC p hprog hpc
    have hld := (loadReg_r0_execBoundedExact φ hlay u.data i (door := door) (v0 := 0)
      (v1 := 0)).toExec.runs hc.append_left
    have htail := hc.append_right
    rw [size_loadReg] at hld
    rw [Code.length_assemble, size_loadReg] at htail
    refine ⟨4, by decide, by decide, fun T hT => rand_step_sim_mid hld (by omega), ?_⟩
    rw [show (4 : ℕ) = 3 + 1 from rfl, runRand_add, show emb base off slots door u.data =
      embWith base off slots door 0 0 u.data from rfl, runRand_eq_pure_running_of_runs hld,
      pure_bind, runRand_succ, stepRand_halt htail.head, pure_bind, runRand_zero, stepRand_halt hpc]
    simp [embWith, liftRandCfg]
  | rand dst src =>
    by_cases hfit : Fits w (u.data.regs src)
    · obtain ⟨hlow, hpre, hmid_eq⟩ :=
        rand_step_sim_rand_pre φ subWidth w base off slots door L basePC hlay hprog hpc hfit
      refine ⟨9, by decide, by decide, fun T hT cfg hcfg => ?_, ?_⟩
      · by_cases hT3 : T ≤ 3
        · exact hlow T hT3 cfg hcfg
        · rw [show T = 4 + (T - 4) by omega, evalRand, hpre] at hcfg
          supp_cases hcfg with ⟨k, hcf⟩
          obtain ⟨z, hz⟩ := runs_prefix_of_le (k := T - 4) (hmid_eq k.val) (by omega)
          rw [runRand_eq_pure_running_of_runs hz, ProbComp.eval_pure,
            PMF.mem_support_pure_iff] at hcf
          exact ⟨z, hcf⟩
      · rw [show (9 : ℕ) = 4 + 5 from rfl, hpre 5, stepRand_rand_of_fits hpc hfit]
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
        refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
        rw [runRand_eq_pure_running_of_runs (hmid_eq k.val), ProbComp.eval_pure]
        rfl
    · exact absurd (by simp [stepRand_rand_of_not_fits hpc hfit]) hnf

private theorem evalRand_haltedEvent_mono {k : ℕ} (w' : ℕ) (prog : Program B k) (s : State k)
    (E : Set (RandCfg k)) (hE : ∀ cfg ∈ E, ∃ v d, cfg = .halted v d) :
    Monotone fun T => (evalRand w' prog T s).toOuterMeasure E := fun _ _ hab => by
  simp only [PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun cfg => ?_
  by_cases hc : cfg ∈ E
  · obtain ⟨v, d, rfl⟩ := hE cfg hc
    simpa [hc] using evalRand_halted_mono w' prog s v d hab
  · simp [hc]

private theorem randAccessBounded_step {w L : ℕ} {p : Program B r} {s u : State r}
    (hb : RandAccessBounded w L p s)
    (hu : RandCfg.running u ∈ (stepRand w p (.running s)).eval.support) :
    RandAccessBounded w L p u := fun t z hz => hb (t + 1) z (by
  simp only [evalRand, runRand_succ, ProbComp.eval_bind, PMF.mem_support_bind_iff]
  exact ⟨.running u, hu, hz⟩)

private theorem evalRand_unfold_src {w : ℕ} (p : Program B r) (s : State r) (t : ℕ) :
    evalRand w p (t + 1) s = (stepRand w p (.running s)).eval.bind fun
      | .running z => evalRand w p t z
      | .halted v d0 => PMF.pure (.halted v d0)
      | .faulted => PMF.pure .faulted := by
  rw [evalRand, runRand_succ, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun cfg _ => ?_
  cases cfg <;> simp [evalRand, runRand_halted, runRand_faulted]

private theorem evalRand_unfold_tgt {w w' base off slots door d rem : ℕ} {p : Program B r}
    {prog : Program B 3} {offs : ℕ → ℕ} {s : State r}
    (hstep : (runRand w' prog d (.running ⟨offs s.pc, emb base off slots door s.data⟩)).eval =
      (stepRand w p (.running s)).eval.map (liftRandCfg base off slots door offs)) :
    evalRand w' prog (d + rem) ⟨offs s.pc, emb base off slots door s.data⟩ =
      (stepRand w p (.running s)).eval.bind fun
        | .running z => evalRand w' prog rem ⟨offs z.pc, emb base off slots door z.data⟩
        | .halted v d0 => PMF.pure (.halted v (embWith base off slots door v 0 d0))
        | .faulted => PMF.pure .faulted := by
  rw [evalRand, runRand_add, ProbComp.eval_bind, hstep, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun cfg _ => ?_
  cases cfg with
  | running => rfl
  | halted | faulted => simp [liftRandCfg, runRand_halted, runRand_faulted]

private theorem pure_halted_outerMeasure_eq {base off slots door v : ℕ} (hoff : off + r ≤ slots)
    (d0 : Data r) (A : ℕ × Data r → Prop) :
    (PMF.pure (RandCfg.halted v (embWith base off slots door v 0 d0))).toOuterMeasure
        (liftHaltedEvent base off slots A) =
      (PMF.pure (RandCfg.halted v d0)).toOuterMeasure (haltedEvent A) := by
  by_cases hA : A (v, d0) <;>
    simp [hA, PMF.toOuterMeasure_pure_apply, liftHaltedEvent, haltedEvent, decode_embWith hoff]

private theorem bind_stepRand_outerMeasure_le {w : ℕ} {p : Program B r} {s : State r}
    {α β : Type} {f : RandCfg r → PMF α} {g : RandCfg r → PMF β} {E₁ : Set α} {E₂ : Set β}
    (hnf : RandCfg.faulted ∉ (stepRand w p (.running s)).eval.support)
    (hrun : ∀ z, RandCfg.running z ∈ (stepRand w p (.running s)).eval.support →
      (f (.running z)).toOuterMeasure E₁ ≤ (g (.running z)).toOuterMeasure E₂)
    (hhalt : ∀ v d0, (f (.halted v d0)).toOuterMeasure E₁ ≤ (g (.halted v d0)).toOuterMeasure E₂) :
    ((stepRand w p (.running s)).eval.bind f).toOuterMeasure E₁ ≤
      ((stepRand w p (.running s)).eval.bind g).toOuterMeasure E₂ := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun cfg => ?_
  by_cases hcfg : cfg ∈ (stepRand w p (.running s)).eval.support
  · cases cfg with
    | running z => exact mul_le_mul_of_nonneg_left (hrun z hcfg) bot_le
    | halted v d0 => exact mul_le_mul_of_nonneg_left (hhalt v d0) bot_le
    | faulted => exact absurd hcfg hnf
  · rw [not_not.mp ((PMF.mem_support_iff _ _).not.mp hcfg), zero_mul, zero_mul]

private theorem compileProgramAt_rand_upper (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L basePC : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {p : Program B r}
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p)) :
    ∀ t s, RandAccessBounded w L p s →
      let s' : State 3 := ⟨programOffset φ subWidth off slots basePC p s.pc,
        emb base off slots door s.data⟩
      RandCfg.faulted ∉ (evalRand (targetWidth subWidth w) prog t s').support ∧
        ∀ A, (evalRand (targetWidth subWidth w) prog t s').toOuterMeasure
            (liftHaltedEvent base off slots A) ≤
          (evalRand w p t s).toOuterMeasure (haltedEvent A) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro s hs
    have hs0 := hs 0 s (by simp [evalRand])
    obtain ⟨d, hd1, _, hmid, hstep⟩ :=
      rand_step_sim φ hArity hw hlay (door := door) hprog hs0.1 hs0.2
    by_cases hlt : t < d
    · refine ⟨fun hf => ?_, fun A => ?_⟩
      · obtain ⟨_, h⟩ := hmid t hlt _ hf
        cases h
      rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff.mpr]
      · exact bot_le
      · intro cfg
        by_cases hc : cfg ∈ (evalRand (targetWidth subWidth w) prog t
            ⟨programOffset φ subWidth off slots basePC p s.pc,
              emb base off slots door s.data⟩).support
        · obtain ⟨_, rfl⟩ := hmid t hlt cfg hc
          simp [liftHaltedEvent]
        · simp [not_not.mp ((PMF.mem_support_iff _ _).not.mp hc)]
    · have hge : d ≤ t := Nat.le_of_not_lt hlt
      have heval := Nat.add_sub_cancel' hge ▸ evalRand_unfold_tgt (rem := t - d) hstep
      have hsrc := Nat.sub_add_cancel (by omega : 1 ≤ t) ▸ evalRand_unfold_src (w := w) p s (t - 1)
      refine ⟨?_, fun A => ?_⟩
      · rw [heval, PMF.mem_support_bind_iff]
        rintro ⟨cfg, hcfg, hf'⟩
        cases cfg with
        | running z => exact (ih (t - d) (by omega) z (randAccessBounded_step hs hcfg)).1 hf'
        | halted => simp at hf'
        | faulted => exact hs0.1 hcfg
      · rw [heval, hsrc]
        refine bind_stepRand_outerMeasure_le hs0.1 (fun z hcfg => ?_)
          (fun v d0 => (pure_halted_outerMeasure_eq hlay.off_add_le d0 A).le)
        exact ((ih (t - d) (by omega) z (randAccessBounded_step hs hcfg)).2 A).trans
          (evalRand_haltedEvent_mono w p z (haltedEvent A)
            (fun _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩) (by omega))

private theorem compileProgramAt_rand_lower (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L basePC : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {p : Program B r}
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p)) :
    ∀ t s A, RandAccessBounded w L p s →
      (evalRand w p t s).toOuterMeasure (haltedEvent A) ≤
        (evalRand (targetWidth subWidth w) prog (dilation * t)
          ⟨programOffset φ subWidth off slots basePC p s.pc,
            emb base off slots door s.data⟩).toOuterMeasure (liftHaltedEvent base off slots A) := by
  intro t
  induction t with
  | zero =>
    intro s A _
    simp [evalRand, PMF.toOuterMeasure_pure_apply, haltedEvent]
  | succ t ih =>
    intro s A hs
    have hs0 := hs 0 s (by simp [evalRand])
    obtain ⟨d, _, hd2, _, hstep⟩ := rand_step_sim φ hArity hw hlay (door := door) hprog hs0.1 hs0.2
    have hstep_le : d + dilation * t ≤ dilation * (t + 1) := by
      simp only [dilation] at hd2 ⊢
      omega
    refine le_trans ?_ (evalRand_haltedEvent_mono (targetWidth subWidth w) prog _
      (liftHaltedEvent base off slots A) (fun _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩) hstep_le)
    dsimp only
    rw [evalRand_unfold_src, evalRand_unfold_tgt (rem := dilation * t) hstep]
    exact bind_stepRand_outerMeasure_le hs0.1
      (fun z hcfg => ih z A (randAccessBounded_step hs hcfg))
      (fun v d0 => (pure_halted_outerMeasure_eq hlay.off_add_le d0 A).symm.le)

private theorem evalRand_reduceProgram_shift {subWidth : Bool} {w L : ℕ} {input : List ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    (p : Program B r) (t : ℕ) :
    evalRand (targetWidth subWidth w) (reduceProgram φ subWidth p) (initBaseSteps + t)
        (.init input) =
      evalRand (targetWidth subWidth w) (reduceProgram φ subWidth p) t
        ⟨initBaseSteps, emb (r := r) (input.length + 1) 0 r 0 (.init input)⟩ := by
  have hfit : Fits (targetWidth subWidth w) (input.length + 1) := by
    have := hlay.base_add_fits
    fits
  simp only [evalRand, runRand_add,
    runRand_eq_pure_running_of_runs (reduceProgram_init_runs φ subWidth hfit p), pure_bind]

/-- Randomized flat `reduceProgram` is fault-free whenever source runs satisfy
`RandAccessBounded`. -/
theorem reduceProgram_faultFree (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {p : Program B r} (hb : RandAccessBounded w L p (.init input)) :
    RandFaultFree (targetWidth subWidth w) (reduceProgram φ subWidth p) (.init input) := by
  intro T
  rw [← ProbComp.support_eval]
  by_cases hT : T < initBaseSteps
  · have hfit : Fits (targetWidth subWidth w) (input.length + 1) := by
      have := hlay.base_add_fits
      fits
    obtain ⟨_, hm⟩ := runs_prefix_of_le (reduceProgram_init_runs φ subWidth hfit p) hT.le
    rw [runRand_eq_pure_running_of_runs hm, ProbComp.eval_pure]
    simp
  · rw [show T = initBaseSteps + (T - initBaseSteps) by omega]
    change RandCfg.faulted ∉ (evalRand _ _ _ _).support
    rw [evalRand_reduceProgram_shift φ hlay p]
    have h1 := (compileProgramAt_rand_upper φ hArity hw hlay (door := 0)
      (reduceProgram_contains φ subWidth p) (T - initBaseSteps) (.init input) hb).1
    simpa [State.init, programOffset_zero] using h1

private theorem haltedSet_eq_liftHaltedEvent (n m : ℕ) :
    RandCfg.haltedSet 3 = liftHaltedEvent (r := r) n 0 m (fun _ => True) := by
  ext cfg
  simp [RandCfg.haltedSet, liftHaltedEvent]

private theorem haltedSet_eq_haltedEvent :
    RandCfg.haltedSet r = haltedEvent (fun _ => True) := by
  ext cfg
  simp [RandCfg.haltedSet, haltedEvent]

/-- Exact halting-event probability preservation for randomized flat `reduceProgram`. -/
theorem reduceProgram_iSup_halted_eq (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {p : Program B r} (hb : RandAccessBounded w L p (.init input)) (A : ℕ × Data r → Prop) :
    (⨆ T : ℕ, (evalRand (targetWidth subWidth w) (reduceProgram φ subWidth p) T
        (.init input)).toOuterMeasure (liftHaltedEvent (input.length + 1) 0 r A)) =
      (⨆ T : ℕ, (evalRand w p T (.init input)).toOuterMeasure (haltedEvent A)) := by
  have hprog := reduceProgram_contains φ subWidth p
  have hmono := evalRand_haltedEvent_mono (targetWidth subWidth w) (reduceProgram φ subWidth p)
    (.init input) (liftHaltedEvent (input.length + 1) 0 r A) (fun _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩)
  apply le_antisymm
  · refine iSup_le fun T => (hmono (Nat.le_add_left T initBaseSteps)).trans ?_
    dsimp only
    rw [evalRand_reduceProgram_shift φ hlay p T]
    have h1 := (compileProgramAt_rand_upper φ hArity hw hlay (door := 0) hprog T
      (.init input) hb).2 A
    rw [State.init, show programOffset φ subWidth 0 r initBaseSteps p 0 = initBaseSteps by
      simp [programOffset_zero]] at h1
    exact h1.trans (le_iSup (fun n => (evalRand w p n (.init input)).toOuterMeasure
      (haltedEvent A)) T)
  · refine iSup_le fun T => ?_
    have h2 := compileProgramAt_rand_lower φ hArity hw hlay (door := 0) hprog T (.init input) A hb
    rw [State.init, show programOffset φ subWidth 0 r initBaseSteps p 0 = initBaseSteps by
      simp [programOffset_zero]] at h2
    refine h2.trans ?_
    rw [← evalRand_reduceProgram_shift φ hlay p (dilation * T)]
    exact le_iSup (fun n => (evalRand (targetWidth subWidth w) (reduceProgram φ subWidth p) n
      (.init input)).toOuterMeasure (liftHaltedEvent (input.length + 1) 0 r A))
      (initBaseSteps + dilation * T)

/-- Fault-freeness and almost-sure halting preservation for randomized flat `reduceProgram`. -/
theorem reduceProgram_almostSurelyHalts (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {p : Program B r} (hb : RandAccessBounded w L p (.init input))
    (hash : AlmostSurelyHalts w p (.init input)) :
    AlmostSurelyHalts (targetWidth subWidth w) (reduceProgram φ subWidth p) (.init input) := by
  refine ⟨reduceProgram_faultFree φ hArity hw hlay hb, ?_⟩
  rw [haltedSet_eq_liftHaltedEvent, reduceProgram_iSup_halted_eq φ hArity hw hlay hb,
    ← haltedSet_eq_haltedEvent]
  exact hash.2

/-- `RandAccessBounded` implies `RandFaultFree`. -/
theorem randFaultFree_of_accessBounded {w L : ℕ} {p : Program B r} {s : State r}
    (hb : RandAccessBounded w L p s) : RandFaultFree w p s := by
  intro t
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    rw [← ProbComp.support_eval, runRand_succ, ProbComp.eval_bind, PMF.mem_support_bind_iff]
    rintro ⟨cfg, hcfg, hf'⟩
    cases cfg with
    | running u => exact ih (randAccessBounded_step hb hcfg) (ProbComp.support_eval _ ▸ hf')
    | halted => simp [runRand_halted] at hf'
    | faulted => exact (hb 0 s (by simp [evalRand])).1 hcfg

private theorem tsum_nat_le_mul_add {f g : ℕ → ℝ≥0∞} {d c : ℕ} (hd : 0 < d)
    (hf1 : ∀ i < c, f i ≤ 1) (hfg : ∀ t (j : Fin d), f (c + (d * t + j.val)) ≤ g t) :
    ∑' t, f t ≤ (d : ℝ≥0∞) * ∑' t, g t + c := by
  rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (k := c) (f := f), add_comm]
  refine add_le_add ?_ ?_
  · let e : ℕ × Fin d ≃ ℕ :=
      { toFun := fun p => d * p.1 + p.2.val
        invFun := fun n => (n / d, ⟨n % d, Nat.mod_lt _ hd⟩)
        left_inv := fun ⟨q, r⟩ => Prod.ext
          (by
            dsimp only
            stride_omega)
          (Fin.ext (by
            dsimp only
            stride_omega))
        right_inv := fun n => Nat.div_add_mod n d }
    rw [← e.tsum_eq, tsum_prod', ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun t => ?_
    rw [tsum_fintype]
    calc ∑ j : Fin d, f (d * t + j.val + c)
        ≤ ∑ _j : Fin d, g t := Finset.sum_le_sum fun j _ => by simpa [Nat.add_comm] using hfg t j
      _ = (d : ℝ≥0∞) * g t := by simp [Finset.card_univ]
  · calc ∑ i ∈ Finset.range c, f i
        ≤ ∑ _i ∈ Finset.range c, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun i hi => hf1 i (Finset.mem_range.mp hi)
      _ = c := by simp

/-- Expected-time dilation `expectedTime ≤ 14 * T + 6` for randomized flat `reduceProgram`
(certifies expected time and fault-freeness given source access bound `hb` and layout `hlay`). -/
theorem reduceProgram_expectedTime_le (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {p : Program B r} (hb : RandAccessBounded w L p (.init input)) :
    RandFaultFree (targetWidth subWidth w) (reduceProgram φ subWidth p) (.init input) ∧
      expectedTime (targetWidth subWidth w) (reduceProgram φ subWidth p) (.init input) ≤
        (dilation : ℝ≥0∞) * expectedTime w p (.init input) + initBaseSteps := by
  let w' := targetWidth subWidth w
  let p' := reduceProgram φ subWidth p
  have hff' := reduceProgram_faultFree φ hArity hw hlay hb
  have hff := randFaultFree_of_accessBounded hb
  have hrun_le (t : ℕ) (j : Fin dilation) :
      (evalRand w' p' (initBaseSteps + (dilation * t + j.val)) (.init input)).toOuterMeasure
          (RandCfg.runningSet 3) ≤
        (evalRand w p t (.init input)).toOuterMeasure (RandCfg.runningSet r) := by
    have hsum1 := hff'.running_add_halted_eq_one (initBaseSteps + (dilation * t + j.val))
    have hsum2 := hff.running_add_halted_eq_one t
    have h2 := compileProgramAt_rand_lower φ hArity hw hlay (door := 0)
      (reduceProgram_contains φ subWidth p) t (.init input) (fun _ => True) hb
    rw [State.init, show programOffset φ subWidth 0 r initBaseSteps p 0 = initBaseSteps by
      simp [programOffset_zero]] at h2
    have hhal : (evalRand w p t (.init input)).toOuterMeasure (RandCfg.haltedSet r) ≤
        (evalRand w' p' (initBaseSteps + (dilation * t + j.val)) (.init input)).toOuterMeasure
          (RandCfg.haltedSet 3) := by
      rw [haltedSet_eq_haltedEvent, haltedSet_eq_liftHaltedEvent,
        evalRand_reduceProgram_shift φ hlay p]
      exact h2.trans (evalRand_haltedEvent_mono w' p' _
        (liftHaltedEvent (r := r) (input.length + 1) 0 r fun _ => True)
        (fun _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩) (Nat.le_add_right _ _))
    have hle1 : (evalRand w p t (.init input)).toOuterMeasure (RandCfg.haltedSet r) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (hsum2 ▸ le_add_self) ENNReal.one_lt_top)
    exact ENNReal.le_of_add_le_add_right hle1
      ((add_le_add_right hhal _).trans_eq (hsum1.trans hsum2.symm))
  exact ⟨hff', tsum_nat_le_mul_add (d := dilation) (c := initBaseSteps) (by decide)
    (fun i _ => PMF.toOuterMeasure_le_one _ _) hrun_le⟩

/-- `RandFaultFree` from `w`-bounded input implies `RandAccessBounded` at frontier `2 ^ w`. -/
theorem randAccessBounded_of_faultFree {w : ℕ} {p : Program B r} {input : List ℕ}
    (hfit : InputFits w input) (hff : RandFaultFree w p (.init input)) :
    RandAccessBounded w (2 ^ w) p (.init input) := by
  intro t u hu
  refine ⟨fun hf => hff (t + 1) ?_, fun _ _ => Op.BoundedAccess.of_bounded
    (runRand_bounded_init (cfg := .running u) hfit (ProbComp.support_eval _ ▸ hu))⟩
  rw [← ProbComp.support_eval, runRand_add, ProbComp.eval_bind, PMF.mem_support_bind_iff]
  exact ⟨.running u, hu, by simpa [runRand_succ] using hf⟩

/-- No-headroom randomized flat-program fault-freeness and expected-time corollary under contiguous
`S`-word memory (`S * w ≤ 2 ^ w`), `2 ≤ w`, and `2 * r < 2 ^ w`. -/
theorem reduceProgram_expectedTime_le_of_bitSpace (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w S : ℕ} {input : List ℕ} (hin : input.length + 1 ≤ S)
    (hSw : S * w ≤ 2 ^ w) (hw2 : 2 ≤ w) (hrw : 2 * r < 2 ^ w)
    {p : Program B r} (hb : RandAccessBounded w S p (.init input)) :
    RandFaultFree w (reduceProgram φ false p) (.init input) ∧
      expectedTime w (reduceProgram φ false p) (.init input) ≤
        (dilation : ℝ≥0∞) * expectedTime w p (.init input) + initBaseSteps :=
  reduceProgram_expectedTime_le φ hArity (subWidth := false) (fun hc => by cases hc)
    (FitsLayout.of_bitSpace (Nat.zero_add r).le hin hSw hw2 hrw) hb

/-- No-headroom randomized flat-program fault-freeness and expected-time corollary at word width
`w + 1`, assuming `WidthSuccSpec B w`, `InputFits w input`, `RandFaultFree w p (.init input)`, and
`r < 2 ^ w`. -/
theorem reduceProgram_expectedTime_le_succ_width (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w : ℕ} (hw : WidthSuccSpec B w) (hrw : r < 2 ^ w)
    {input : List ℕ} (hfit : InputFits w input) {p : Program B r}
    (hff : RandFaultFree w p (.init input)) :
    RandFaultFree (w + 1) (reduceProgram φ true p) (.init input) ∧
      expectedTime (w + 1) (reduceProgram φ true p) (.init input) ≤
        (dilation : ℝ≥0∞) * expectedTime w p (.init input) + initBaseSteps :=
  reduceProgram_expectedTime_le φ hArity (subWidth := true) (fun _ => hw)
    (FitsLayout.of_succWidth (Nat.zero_add r).le hfit.1 hrw)
    (randAccessBounded_of_faultFree hfit hff)

end Flat

end Cslib.WordRAM.RegisterReduce
