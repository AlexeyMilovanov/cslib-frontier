/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.WordRAM.RegisterReduceRand
public import CslibFrontierTests.WordRAMDataStructureRegisterReduce

/-!
# Witness Tests for Randomized Fixed-Memory Data-Structure Register Reductions

Instantiates `reduceRandStateTransition` and `reduceObliviousSequence` from
`CslibFrontier.DataStructure.WordRAM.RegisterReduceRand` on concrete `7`-register randomized
subroutines compiled onto the shared `5`-register layout `layout7to5`, and checks their exposed
record fields in an external `module` without `import all`.
-/

@[expose] public section

namespace CslibFrontierTests.WordRAMDataStructureRegisterReduceRand

open Cslib Cslib.WordRAM Cslib.WordRAM.RegisterReduce
open Cslib.DataStructure Cslib.DataStructure.WordRAM
open Cslib.DataStructure.WordRAM.RegisterReduce
open Cslib.DataStructure.SeedCoupled (CoupledState LatentState StepOutcome SeqOutcome)
open CslibFrontierTests.WordRAMDataStructureRegisterReduce
  (layout7to5 span5 span5_exec sevenRegDetCert)
open scoped ENNReal

/-! ## 1. Fixed-memory randomized `StateTransitionImpl`: `Fin 7 → Fin 5` at same width `w = 6` -/

/-- Specification returning any Boolean-coded bit `0` or `1`. -/
abbrev coinSpec : StateTransitionSpec.{0, 0, 0} where
  State := PUnit
  Op := PUnit
  Result _ := ℕ
  valid _ _ := True
  step _ _ _ a := a ≤ 1

/-- `7`-register randomized subroutine loading bound `1` from `mem[base]` (via persistent `reg 6`)
and drawing a uniform bit in `{0, 1}` into `reg 5`. -/
def sevenRegRandSub : SubroutineCode .standard 7 0 where
  allocSpan := span5.rename (Fin.castLE (by decide))
  initSetup := .seq (.op (.const 6 1)) (.op (.store 3 6))
  code := .seq (.op (.load 5 6)) (.rand 5 5)
  frontierReg := 4
  baseReg := 3
  initParams j := j.elim0
  curReg := 2
  zeroReg := 0
  oneReg := 1
  incCur := addOp exactAdditiveSimStandard 2 2 1
  input _ := false
  output := 5

private theorem sevenRegRand_setup_bdd {x₁ : Data 7} (hb₁ : x₁.regs 3 = 1) :
    ExecCodeDistBounded 6 2 sevenRegRandSub.initSetup x₁
      (PMF.pure ((x₁.set 6 1).write 1 1)) (2 : ℝ≥0∞) := by
  have h1 : ExecBoundedExact (B := .standard) 6 2 (.op (.const 6 1)) x₁ (x₁.set 6 1) 1 :=
    .op trivial (by simp [Op.eval, Data.put_of_fits (by decide : Fits 6 1)])
  have h2 : ExecBoundedExact (B := .standard) 6 2 (.op (.store 3 6))
      (x₁.set 6 1) ((x₁.set 6 1).write 1 1) 1 :=
    .op (by simp [Op.BoundedAccess, Data.set, hb₁]) (by simp [Op.eval, Data.set, hb₁])
  simpa [sevenRegRandSub] using ExecCodeDistBounded.of_execBoundedExact (h1.seq h2)

private noncomputable def sevenRegRandStepPMF (x : Data 7) : PMF (Data 7) :=
  (ProbComp.unifFin 1).eval.map fun k : Fin 2 => x.set 5 k.val

private theorem sevenRegRand_step_bdd {x : Data 7} (h6 : x.regs 6 = 1) (hm1 : x.mem 1 = 1) :
    ExecCodeDistBounded 6 2 sevenRegRandSub.code x (sevenRegRandStepPMF x) (2 : ℝ≥0∞) := by
  let x1 := x.set 5 1
  have h1 : ExecBoundedExact (B := .standard) 6 2 (.op (.load 5 6)) x x1 1 :=
    .op (by simp [Op.BoundedAccess, h6]) (by simp [Op.eval, h6, hm1, x1])
  let m2 : ProbComp (Data 7 × ℕ) :=
    (fun k : Fin 2 => (x1.set 5 k.val, 1)) <$> ProbComp.unifFin 1
  have h2 : ExecRandBounded (B := .standard) 6 2 (.rand 5 5) x1 m2 := by
    dsimp only [m2]
    rw [map_eq_bind_pure_comp]
    exact ExecRandBounded.rand (by simp only [x1, Data.set, Function.update_self]; decide)
  have hd2 := ExecCodeDistBounded.of_execRandBounded h2
  have hseq := ExecCodeDistBounded.seq (c₂ := .rand 5 5)
    (μ₂ := fun _ => (Prod.fst <$> m2).eval)
    (T₂ := fun _ => ProbComp.expect m2 (fun z => (z.2 : ℝ≥0∞)))
    (ExecCodeDistBounded.of_execBoundedExact h1)
    (fun y hy => by
      rw [PMF.mem_support_pure_iff] at hy
      subst hy
      exact hd2)
  have hμ : (PMF.pure x1).bind (fun _ => (Prod.fst <$> m2).eval) = sevenRegRandStepPMF x := by
    rw [PMF.pure_bind]
    simp only [m2, sevenRegRandStepPMF, Functor.map_map, x1, Data.set,
      Function.update_idem, ProbComp.eval_map]
  have hT : ((1 : ℕ) : ℝ≥0∞) +
      ∑' y, PMF.pure x1 y * ProbComp.expect m2 (fun z => (z.2 : ℝ≥0∞)) = 2 := by
    simp [m2, ProbComp.expect_map, ProbComp.expect_const, one_add_one_eq_two]
  rw [hμ, hT] at hseq
  exact hseq

/-- Randomized `StateTransitionImpl` certificate for `sevenRegRandSub` at `w = 6`, `base = 1`. -/
noncomputable def sevenRegRandCert :
    Randomized.StateTransitionImpl sevenRegRandSub coinSpec 6 1 Fin.elim0 .unit where
  Seed := Unit
  seedLaw := PMF.pure ()
  space := 1
  spanTime := 3
  setupTime := 2
  initPotential := 0
  charge _ _ := 2
  rep _ _ x := x.Bounded 6 ∧ x.regs 6 = 1 ∧ x.mem 1 = 1
  potential _ _ := 0
  encode _ _ := 0
  argMatch _ _ := True
  decode _ regs := some (regs 5)
  bounded hr := hr.1
  arguments_fit _ _ _ _ := by decide
  encode_matches _ _ := trivial
  rep_supported hreg hmem hb' hr :=
    ⟨hb', (hreg 6 rfl).trans hr.2.1, (hmem 1 (by decide)).trans hr.2.2⟩
  potential_supported _ _ _ := rfl
  clear_nodup := by decide
  params_not_clear j := j.elim0
  incCur_eval {x} h1 hfit := by
    dsimp only [sevenRegRandSub] at h1 hfit ⊢
    rw [← h1] at hfit
    simpa [h1] using eval_addOp exactAdditiveSimStandard 2 2 1 x hfit
  span_exec hx hfr hp := sevenRegDetCert.span_exec hx hfr hp
  setup_exec {x₁} hx₁ hb₁ hfr₁ _ _ := by
    dsimp only [sevenRegRandSub] at hb₁ hfr₁
    refine ⟨PMF.pure ((), (x₁.set 6 1).write 1 1),
      by simpa using (sevenRegRand_setup_bdd hb₁).toExecCodeDist,
      fun θ => by cases θ; simp, fun p hp => ?_⟩
    rw [PMF.mem_support_pure_iff] at hp
    subst hp
    refine ⟨by simp [sevenRegRandSub, Data.write, Data.set, hfr₁],
      ⟨((hx₁.set (by decide)).write (by decide)), by simp [Data.write, Data.set],
        by simp [Data.write]⟩, le_rfl, fun a ha => ?_⟩
    have hne : a ≠ 1 := by simp only [Block.mem_footprint, Block.Owns] at ha; omega
    simp [Data.write, hne]
  step_exec _ ν _ _ hsupp := by
    let μ (t : CoupledState Unit PUnit (Data 7)) :=
      (sevenRegRandStepPMF t.data).map fun y => (⟨(), .unit, y⟩ : CoupledState Unit PUnit (Data 7))
    refine ⟨μ, fun _ => 2, fun t ht => ?_, fun θ => by
      cases θ
      simp only [PMF.pure_apply, ↓reduceIte, mul_one]
      exact (PMF.map CoupledState.seed (ν.bind μ)).coe_le_one (),
      fun _ => ⟨.unit, fun _ _ => rfl⟩, by simp⟩
    obtain ⟨_, ⟨hb, h6, hm1⟩, _⟩ := hsupp t ht
    refine ⟨by simpa [μ, PMF.map_comp, Function.comp_def, show (fun x : Data 7 => x) = id from rfl,
        PMF.map_id] using (sevenRegRand_step_bdd h6 hm1).toExecCodeDist, fun q hq => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
    obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact ⟨k.val, Nat.le_of_lt_succ k.isLt, by simp [Data.set],
      ⟨hb.set (by simp only [Fits]; omega), by simp [Data.set, h6], hm1⟩, Modifies.refl _ _⟩

/-- Same-width (`w = 6`, `L_addr = 2 < 64`) non-vacuous reduction of `sevenRegRandCert` from `7`
registers down to `5` physical registers (`1` persistent register `pBase = 3`). -/
noncomputable def sevenRegRandSubReduced :
    Randomized.StateTransitionImpl (reduceSubroutineCode exactAdditiveSimStandard
      sevenRegRandSub layout7to5 span5) coinSpec 6 1 Fin.elim0 .unit :=
  reduceRandStateTransition exactAdditiveSimStandard arity_le_two_standard
    sevenRegRandCert layout7to5 span5
    (fun _ _ _ => trivial) (fun _ h => by cases h)
    (fun _ _ _ h => congrArg some (h (5, 0) List.mem_cons_self))
    (InitParamsCompat.of_nodup sevenRegRandSub 1 1 Fin.elim0 (by decide))
    (L_addr := 2)
    (FitsLayout.of_bound (by decide) (by decide : Fits 6 (1 + 8)) (by decide))
    (by decide : Fits 6 (1 + (1 + (7 + 1))))
    (fun hx hfr _ => span5_exec hx hfr)
    (fun {x₁} hx₁ hb₁ hfr₁ _ _ => by
      dsimp only [sevenRegRandSub, sevenRegRandCert] at hb₁ hfr₁
      refine ⟨PMF.pure ((), (x₁.set 6 1).write 1 1),
        by simpa [sevenRegRandCert] using sevenRegRand_setup_bdd hb₁,
        fun θ => by cases θ; dsimp only [sevenRegRandCert]; simp, fun p hp => ?_⟩
      simp only [PMF.mem_support_pure_iff] at hp
      subst hp
      refine ⟨by simp [sevenRegRandSub, sevenRegRandCert, Data.write, Data.set, hfr₁],
        ⟨((hx₁.set (by decide)).write (by decide)), by simp [Data.write, Data.set],
          by simp [Data.write]⟩, le_rfl, fun a ha => ?_⟩
      have hne : a ≠ 1 := by
        simp only [sevenRegRandCert, Block.mem_footprint, Block.Owns] at ha
        omega
      simp [Data.write, hne])
    (fun _ ν _ _ hsupp => by
      let μ (t : CoupledState sevenRegRandCert.Seed coinSpec.State (Data 7)) :
          PMF (CoupledState sevenRegRandCert.Seed coinSpec.State (Data 7)) :=
        (sevenRegRandStepPMF t.data).map fun y => ⟨(), .unit, y⟩
      refine ⟨μ, fun _ => 2, fun t ht => ?_, fun θ => by
        cases θ
        exact ((PMF.map CoupledState.seed (ν.bind μ)).coe_le_one ()).trans
          (by change (1 : ℝ≥0∞) ≤ 1 * (PMF.pure ()) (); simp),
        fun _ => ⟨.unit, fun _ _ => rfl⟩, by simp [sevenRegRandCert]⟩
      obtain ⟨_, ⟨hb, h6, hm1⟩, _⟩ := hsupp t ht
      refine ⟨by simpa [μ, PMF.map_comp, Function.comp_def,
          show (fun x : Data 7 => x) = id from rfl, PMF.map_id] using
          sevenRegRand_step_bdd h6 hm1, fun q hq => ?_⟩
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
      obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
      exact ⟨k.val, Nat.le_of_lt_succ k.isLt, by simp [sevenRegRandCert, Data.set],
        ⟨hb.set (by simp only [Fits]; omega), by simp [Data.set, h6], hm1⟩, Modifies.refl _ _⟩)

/-! ## 2. Fixed-memory `Randomized.ObliviousSequenceImpl`: `Fin 7 → Fin 5` at `w = 6` -/

/-- Oblivious-sequence specification accepting transcripts of bits `0` or `1`. -/
abbrev coinOblivSpec : DataStructure.ObliviousSequenceSpec.{0, 0} where
  Op := PUnit
  Result _ := ℕ
  ValidOpSeq _ := True
  Contract ops μ := ∀ tr ∈ μ.support, tr.length = ops.length ∧ ∀ e ∈ tr, e.2 ≤ 1

private theorem sevenRegObliv_steps_bdd :
    ∀ (ops : List coinOblivSpec.Op) (pref : List (Sigma coinOblivSpec.Result))
      (ν : PMF (SeqOutcome Unit coinOblivSpec.Result (Data 7))),
      (∀ t ∈ ν.support, t.data.Bounded 6 ∧ t.data.regs 6 = 1 ∧ t.data.mem 1 = 1 ∧
        t.transcript.length = pref.length ∧ ∀ e ∈ t.transcript, e.2 ≤ 1) →
      ∃ νf : PMF (SeqOutcome Unit coinOblivSpec.Result (Data 7)),
        ExecStepsBounded sevenRegRandSub coinOblivSpec Unit 6 2 1 1 (fun _ _ => 0)
          (fun _ r => some (r 5)) ops ν νf ((ops.length * 2 : ℕ) : ℝ≥0∞) ∧
        ∀ t ∈ νf.support,
          t.transcript.length = pref.length + ops.length ∧ ∀ e ∈ t.transcript, e.2 ≤ 1
  | [], pref, ν, hν => ⟨ν, by simpa using ExecStepsBounded.nil ν,
      fun t ht => by simpa using (hν t ht).2.2.2⟩
  | o :: rest, pref, ν, hν => by
    let μs (t : SeqOutcome Unit coinOblivSpec.Result (Data 7)) :
        PMF (StepOutcome Unit (coinOblivSpec.Result o) (Data 7)) :=
      (ProbComp.unifFin 1).eval.map fun k : Fin 2 => ⟨(), t.data.set 5 k.val, k.val⟩
    let ν' := ν.bind fun t => (μs t).map (t.appendStep o)
    have hν' : ∀ u ∈ ν'.support, u.data.Bounded 6 ∧ u.data.regs 6 = 1 ∧ u.data.mem 1 = 1 ∧
        u.transcript.length = (pref ++ [Sigma.mk o 0]).length ∧ ∀ e ∈ u.transcript, e.2 ≤ 1 := by
      intro u hu
      obtain ⟨t, ht, htu⟩ := (PMF.mem_support_bind_iff ..).mp hu
      obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).mp htu
      obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
      obtain ⟨hb, h6, hm1, hlen, htr⟩ := hν t ht
      refine ⟨hb.set (by simp only [Fits]; omega), by simp [SeqOutcome.appendStep, Data.set, h6],
        hm1, by simp [SeqOutcome.appendStep, hlen], fun e he => ?_⟩
      simp only [SeqOutcome.appendStep, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact htr e he
      · exact Nat.le_of_lt_succ k.isLt
    obtain ⟨νf, hrest, htrf⟩ := sevenRegObliv_steps_bdd rest (pref ++ [⟨o, 0⟩]) ν' hν'
    have hstep : ∀ t ∈ ν.support,
        t.data.Bounded 6 ∧
        (∀ i, sevenRegRandSub.input i = true → Fits 6 0) ∧
        (sevenRegRandSub.prepare (fun _ _ => 0) o t.data).Bounded 6 ∧
        ExecCodeDistBounded 6 2 sevenRegRandSub.code
          (sevenRegRandSub.prepare (fun _ _ => 0) o t.data)
          ((μs t).map StepOutcome.data) (2 : ℝ≥0∞) ∧
        ∀ q ∈ (μs t).support,
          q.data.Bounded 6 ∧ some (q.data.regs 5) = some q.result ∧
          Modifies (Block.mk 1 1).footprint t.data.mem q.data.mem := by
      intro t ht
      obtain ⟨hb, h6, hm1, _, _⟩ := hν t ht
      have hp : sevenRegRandSub.prepare (fun _ _ => 0) o t.data = t.data := by
        ext i <;> rfl
      refine ⟨hb, fun _ _ => by decide, hp ▸ hb, by
        rw [hp]
        simpa [μs, sevenRegRandStepPMF, PMF.map_comp, Function.comp_def] using
          sevenRegRand_step_bdd h6 hm1, fun q hq => ?_⟩
      obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
      exact ⟨hb.set (by simp only [Fits]; omega), by simp [Data.set], Modifies.refl _ _⟩
    have hc := ExecStepsBounded.cons (T_step := fun _ => (2 : ℝ≥0∞)) hstep hrest
    have hsum : (∑' t, ν t * (2 : ℝ≥0∞)) + ((rest.length * 2 : ℕ) : ℝ≥0∞) =
        (((o :: rest).length * 2 : ℕ) : ℝ≥0∞) := by
      rw [ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]
      simp [List.length_cons, Nat.succ_mul, add_comm]
    rw [hsum] at hc
    exact ⟨νf, hc, fun t ht => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htrf t ht⟩

/-- Same-width (`w = 6`, `L_addr = 2 < 64`) non-vacuous reduction of `coinOblivSpec` from `7`
registers down to `5` (`1` persistent register), preserving `Contract` verbatim. -/
noncomputable def sevenRegOblivSubReduced :
    Randomized.ObliviousSequenceImpl (reduceSubroutineCode exactAdditiveSimStandard
      sevenRegRandSub layout7to5 span5)
      coinOblivSpec 6 1 Fin.elim0 :=
  let hsetup : ∀ {x₁ : Data 7}, x₁.Bounded 6 → x₁.regs 3 = 1 → x₁.regs 4 = 2 →
      (∀ j : Fin 0, x₁.regs j.elim0 = j.elim0) →
      (∀ a ∈ (Block.mk 1 1).footprint, x₁.mem a = 0) →
      ∃ ν₀ : PMF (LatentState Unit (Data 7)),
        ExecCodeDistBounded 6 2 sevenRegRandSub.initSetup x₁ (ν₀.map LatentState.data) 2 ∧
        (∀ t ∈ ν₀.support, t.data.Bounded 6 ∧ t.data.regs 6 = 1 ∧ t.data.mem 1 = 1) ∧
        ∀ t ∈ ν₀.support, t.data.Bounded 6 ∧ t.data.regs 4 = 2 ∧
          Modifies (Block.mk 1 1).footprint x₁.mem t.data.mem := fun {x₁} hx₁ hb₁ hfr₁ _ _ => by
    refine ⟨PMF.pure ⟨(), (x₁.set 6 1).write 1 1⟩,
      by simpa using sevenRegRand_setup_bdd hb₁, fun t ht => ?_, fun t ht => ?_⟩
    · rw [PMF.mem_support_pure_iff] at ht; subst ht
      exact ⟨(hx₁.set (by decide)).write (by decide), by simp [Data.write, Data.set],
        by simp [Data.write]⟩
    · rw [PMF.mem_support_pure_iff] at ht; subst ht
      refine ⟨(hx₁.set (by decide)).write (by decide), by simp [Data.write, Data.set, hfr₁],
        fun a ha => by
          have hne : a ≠ 1 := by simp only [Block.mem_footprint, Block.Owns] at ha; omega
          simp [Data.write, hne]⟩
  let hsteps : ∀ (ops : List coinOblivSpec.Op) (ν₀ : PMF (LatentState Unit (Data 7))),
      coinOblivSpec.ValidOpSeq ops →
      (∀ t ∈ ν₀.support, t.data.Bounded 6 ∧ t.data.regs 6 = 1 ∧ t.data.mem 1 = 1) →
      ∃ (νf : PMF (SeqOutcome Unit coinOblivSpec.Result (Data 7))) (T : ℝ≥0∞),
        ExecStepsBounded sevenRegRandSub coinOblivSpec Unit 6 2 1 1 (fun _ _ => 0)
          (fun _ r => some (r 5)) ops (ν₀.map SeqOutcome.ofLatentState) νf T ∧
        coinOblivSpec.Contract ops (νf.map SeqOutcome.transcript) ∧
        T ≤ ((0 : ℕ) : ℝ≥0∞) + (((ops.map fun _ => (2 : ℕ)).sum : ℕ) : ℝ≥0∞) :=
      fun ops ν₀ _ hinv => by
    obtain ⟨νf, hex, htr⟩ := sevenRegObliv_steps_bdd ops [] (ν₀.map SeqOutcome.ofLatentState)
      fun t ht => by
        obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
        obtain ⟨hb, h6, hm1⟩ := hinv u hu
        exact ⟨hb, h6, hm1, rfl, fun _ h => by cases h⟩
    refine ⟨νf, _, hex, fun tr htrm => ?_, by simp⟩
    obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff ..).mp htrm
    simpa using htr t ht
  let C : Randomized.ObliviousSequenceImpl sevenRegRandSub coinOblivSpec 6 1 Fin.elim0 :=
    { Latent := Unit, space := 1, spanTime := 3, setupTime := 2, charge := fun _ => 2
      initInv := fun ν => ∀ t ∈ ν.support, t.data.Bounded 6 ∧ t.data.regs 6 = 1 ∧ t.data.mem 1 = 1
      encode := fun _ _ => 0, decode := fun _ r => some (r 5)
      bounded := fun h t ht => (h t ht).1, clear_nodup := by decide
      params_not_clear := fun j => j.elim0, incCur_eval := sevenRegRandCert.incCur_eval
      span_exec := sevenRegRandCert.span_exec
      setup_exec := fun hx₁ hb₁ hfr₁ hp hz =>
        let ⟨ν₀, he, hi, hs⟩ := hsetup hx₁ hb₁ hfr₁ hp hz
        ⟨ν₀, he.toExecCodeDist, hi, hs⟩
      steps_exec := fun ops ν₀ hv hi =>
        let ⟨νf, T, he, hc, ht⟩ := hsteps ops ν₀ hv hi
        ⟨νf, T, he.mono_step fun h => h.toExecCodeDist, hc, ht⟩ }
  reduceObliviousSequence exactAdditiveSimStandard arity_le_two_standard C layout7to5 span5
    (fun _ hi => by cases hi) (fun _ h => by cases h)
    (fun _ _ _ h => congrArg some (h (5, 0) List.mem_cons_self))
    (InitParamsCompat.of_nodup sevenRegRandSub 1 1 Fin.elim0 (by decide))
    (L_addr := 2)
    (FitsLayout.of_bound (by decide) (by decide : Fits 6 (1 + 8)) (by decide))
    (by decide : Fits 6 (1 + (1 + (7 + 1))))
    (fun hx hfr _ => span5_exec hx hfr) hsetup hsteps

/-! ## 3. External-`module` field and interface checks (without `import all`) -/

/-- `reduceRandStateTransition` exposes seed metadata, capacity, cost scaling, and contract fields
to external `module` callers. -/
theorem sevenRegRandSubReduced_fields :
    sevenRegRandSubReduced.Seed = sevenRegRandCert.Seed ∧
      sevenRegRandSubReduced.seedLaw = sevenRegRandCert.seedLaw ∧
      sevenRegRandSubReduced.seedSlack = sevenRegRandCert.seedSlack ∧
      sevenRegRandSubReduced.singleState = sevenRegRandCert.singleState ∧
      sevenRegRandSubReduced.space = sevenRegRandCert.space + 8 ∧
      sevenRegRandSubReduced.spanTime = sevenRegRandCert.spanTime + 2 ∧
      sevenRegRandSubReduced.setupTime =
        (initSetupOverhead 0 : ℝ≥0∞) + (dilation : ℝ≥0∞) * sevenRegRandCert.setupTime ∧
      sevenRegRandSubReduced.initPotential = dilation * sevenRegRandCert.initPotential ∧
      sevenRegRandSubReduced.charge .unit .unit =
        dilation * sevenRegRandCert.charge .unit .unit + callOverhead 0 1 ∧
      sevenRegRandSubReduced.rep = (fun θ => subRep layout7to5 (sevenRegRandCert.rep θ) 6 1) ∧
      sevenRegRandSubReduced.encode .unit 0 = 0 ∧
      sevenRegRandSubReduced.argMatch .unit (fun _ => 0) ∧
      sevenRegRandSubReduced.decode .unit (fun q => if q = 0 then 1 else 0) = some 1 ∧
      sevenRegRandSubReduced.potential () ⟨fun _ => 0, fun _ => 0⟩ = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => trivial, rfl, rfl⟩

/-- `reduceObliviousSequence` exposes `Latent`, capacity, cost scaling, `initInv`, and I/O fields
to external `module` callers. -/
theorem sevenRegOblivSubReduced_fields :
    sevenRegOblivSubReduced.Latent = Unit ∧
      sevenRegOblivSubReduced.space = 9 ∧
      sevenRegOblivSubReduced.spanTime = 5 ∧
      sevenRegOblivSubReduced.setupTime =
        (initSetupOverhead 0 : ℝ≥0∞) + (dilation : ℝ≥0∞) * 2 ∧
      sevenRegOblivSubReduced.initPotential = 0 ∧
      sevenRegOblivSubReduced.charge .unit = dilation * 2 + callOverhead 0 1 ∧
      sevenRegOblivSubReduced.encode .unit 0 = 0 ∧
      sevenRegOblivSubReduced.decode .unit (fun q => if q = 0 then 1 else 0) = some 1 ∧
      (∀ ν₀', sevenRegOblivSubReduced.initInv ν₀' →
        ∀ t' ∈ ν₀'.support, t'.data.Bounded 6 ∧ t'.data.regs 3 = 1 ∧ t'.data.mem 1 = 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h.1⟩

end CslibFrontierTests.WordRAMDataStructureRegisterReduceRand
