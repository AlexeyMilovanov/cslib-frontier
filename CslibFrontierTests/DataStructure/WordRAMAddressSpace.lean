/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.WordRAM.AddressSpace.Randomized.RegisterReduce

set_option linter.privateModule false

/-!
# Three-Address-Space Word RAM State-Transition Bridge Tests

Concrete private satisfying witnesses and anonymous `example` checks (exporting zero public
declarations) exercising `CslibFrontier.DataStructure.WordRAM.AddressSpace`:

1. A deterministic resizable (`.full`) append-only buffer over `Basis.exact` instantiating
   `StateTransitionImpl.ofFn`, `DSCode.not_readsWidth_mapSimulates`, `.toStandard`, `StepExec`,
   `toImpl`, `toAmortized`, `seq_amortized`, `seq_program_amortized`, `not_execProgramSteps_halt`,
   `.toRandomized`, `Randomized.StateTransitionImpl.toObliviousSequenceImpl`,
   `ObliviousSequenceImpl.seq_toExecProgramDist`, and `Randomized.not_execProgramSteps_halt`.
2. A randomized fixed-capacity (`.fixed`) register reusing `DSCode` with `CodeExecDist.rand` to
   sample and resample a uniform latent bit in `Fin 2`, instantiating
   `Randomized.StateTransitionImpl.ofFn`, `seq_toExecProgramDist`, and
   `Randomized.StateTransitionImpl.not_execProgramSteps_halt`.
3. Two-register reductions (`RegisterReduce`) covering a 3-register `.full` latch (`w = 4 <
   stateWidth = 6`, `outWidth = 2`, `initInput` width `5`, `initFrontier = 1`, nonzero potential),
   the `bufImpl`, `bufObliv`, and `coinImpl` witnesses, and an `r = 0, w = 0` boundary, exercising
   width-read preservation, `reduceStateTransition`, `reduceStateTransitionGrow`,
   `reduceRandStateTransition`, `reduceRandStateTransitionGrow`, `reduceObliviousSequence`, and
   `reduceObliviousSequenceGrow` through `seq_program_amortized` and `seq_toExecProgramDist`.
-/

namespace CslibFrontierTests.DataStructure.WordRAMAddressSpace

open Cslib Cslib.WordRAM.AddressSpace Cslib.DataStructure
open Cslib.WordRAM (AddressSpace AddressSpaceStore Basis Cond Fits fits_zero ResizeMode)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.SeedCoupled (CoupledState LatentState SeqOutcome)
open scoped ENNReal

private theorem seqOp {resizeMode : ResizeMode} {B : Basis} {r w n₂ : ℕ}
    {o : Op (ThreeAddressSpaceSig (.readWrite resizeMode)) B r}
    {c₂ : Code (ThreeAddressSpaceSig (.readWrite resizeMode)) B r}
    {x y : Data ThreeAddressSpacePort r}
    {post : Data ThreeAddressSpacePort r → (ThreeAddressSpacePort → ℕ) → Prop}
    (ho : o.eval w x = some y)
    (hc : CodeExecPeak w c₂ y
      (fun z pk => post z fun p =>
        max (max (x.addressSpaces p).frontier (y.addressSpaces p).frontier) (pk p)) n₂) :
    CodeExecPeak w (.seq (.op o) c₂) x post (n₂ + 1) :=
  (CodeExecPeak.seq (CodeExecPeak.op (post := fun z pk =>
      z = y ∧ pk = fun p => max (x.addressSpaces p).frontier (y.addressSpaces p).frontier)
      ho ⟨rfl, rfl⟩)
    fun _ _ ⟨hy, hp⟩ => hy ▸ hp ▸ hc).mono (fun _ _ h => h) (Nat.add_comm 1 n₂).le

private theorem bounded_tag_val (v : Fin 16) : (AddressSpace.ofList 8 [0, v.val]).Bounded := by
  refine AddressSpace.bounded_ofList_iff.mpr fun x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact fits_zero 8
  · exact Nat.lt_trans v.isLt (by decide)

private theorem bounded_tag_one : (AddressSpace.ofList 8 [1]).Bounded := by
  refine AddressSpace.bounded_ofList_iff.mpr fun x hx => ?_
  simp only [List.mem_singleton] at hx
  exact hx ▸ by decide

/-! ### Witness 1: Deterministic resizable (`.full`) append-only buffer -/

private inductive BufOp where
  | push (v : Fin 16)
  | len

private abbrev BufResult : BufOp → Type
  | .push _ => PUnit
  | .len => ℕ

private def bufStep (n : ℕ) : (o : BufOp) → ℕ × BufResult o
  | .push _ => (n + 1, .unit)
  | .len => (n, n)

private abbrev bufSpec : StateTransitionSpec := StateTransitionSpec.ofFn bufStep

private def bufCode : DSCode .full .exact 2 where
  initCode := .skip
  opCode :=
    .seq (.op (.load 0 .input 0))
      (.branch (.eq 0 1)
        (.seq (.op (.grow 0 .state rfl))
          (.seq (.op (.const 1 1))
            (.seq (.op (.load 1 .input 1))
              (.op (.store .state rfl 0 1)))))
        (.seq (.op (.addressSpaceLen 1 .state))
          (.seq (.op (.const 0 0))
            (.op (.store .output rfl 0 1)))))

private def bufEncode : BufOp → AddressSpace
  | .push v => AddressSpace.ofList 8 [0, v.val]
  | .len => AddressSpace.ofList 8 [1]

private def bufOutLen : BufOp → ℕ
  | .push _ => 0
  | .len => 1

private def bufDecode : (o : BufOp) → AddressSpace → Option (BufResult o)
  | .push _, _ => some .unit
  | .len, out => out.read? 0

private theorem buf_init_exec (_ : Fits 8 0) :
    ∃ fin : AddressSpaceStore ThreeAddressSpacePort,
      HaltsPeak 8 bufCode.initProg
        (.init (callStore (zeroAddressSpace 8 0) (.empty 8) 8 0))
        (fun store peak => store = fin ∧ ∀ p, peak p ≤ threeAddressSpacePeak 0 0 0 p) (0 + 1) ∧
      ((fin .state).Bounded ∧ (fin .state).width = 8 ∧ (fin .state).frontier = 0) ∧
      0 ≤ 0 :=
  ⟨callStore (zeroAddressSpace 8 0) (.empty 8) 8 0,
    .halt rfl ⟨rfl, fun p => by cases p <;> exact le_rfl⟩,
    ⟨bounded_zeroAddressSpace 8 0, rfl, rfl⟩, le_rfl⟩

private theorem buf_push_exec {n : ℕ} {st : AddressSpace} (v : Fin 16)
    (hb : st.Bounded) (hw : st.width = 8) (hf : st.frontier = n) (hfit : Fits 8 (n + 1)) :
    ∃ y : Data ThreeAddressSpacePort 2,
      CodeExecPeak 8 bufCode.opCode (.init (callStore st (bufEncode (.push v)) 8 0))
        (fun z peak => z = y ∧ ∀ p, peak p ≤ threeAddressSpacePeak (n + 1) 2 0 p) 6 ∧
      (y.addressSpaces .state).Bounded ∧ (y.addressSpaces .state).width = 8 ∧
      (y.addressSpaces .state).frontier = n + 1 := by
  have hv8 : Fits 8 v.val := Nat.lt_trans v.isLt (by decide)
  have h1fit : Fits 8 1 := by decide
  let s0 := callStore st (bufEncode (.push v)) 8 0
  let x1 : Data ThreeAddressSpacePort 2 := (Data.init (r := 2) s0).set 0 0
  let st' : AddressSpace := ⟨8, n + 1, Function.update st.mem n v.val⟩
  let y : Data ThreeAddressSpacePort 2 :=
    ⟨Function.update (Function.update (fun _ : Fin 2 => 0) 0 n) 1 v.val,
      Function.update s0 .state st'⟩
  have h1 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
      8 (.load 0 .input 0) (Data.init (r := 2) s0) = some x1 := by
    simp [Op.eval, x1, s0, callStore, threeAddressSpaceStore, packDSStore, Data.init, bufEncode,
      AddressSpace.ofList, AddressSpace.read?, Data.put, fits_zero]
  refine ⟨y, ?_, ⟨fun a ha => ?_, fun a ha => ?_⟩, by simp [y, st'], by simp [y, st']⟩
  · refine seqOp h1 (.branch_pos (by simp [Cond.Holds, x1, Data.init, Data.set]) ?_)
    let xg : Data ThreeAddressSpacePort 2 :=
      (x1.setAddressSpace .state ⟨st.width, st.frontier + 1,
        Function.update st.mem st.frontier 0⟩).set 0 n
    have hg : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
        8 (.grow 0 .state rfl) x1 = some xg := by
      simp [Op.eval, xg, x1, Data.init, Data.set, s0, callStore, threeAddressSpaceStore,
        packDSStore, AddressSpace.push?, hf, hfit, fits_zero]
    have h2 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
        8 (.const 1 1) xg = some (xg.set 1 1) := by
      simp [Op.eval, Data.put, h1fit]
    have h3 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
        8 (.load 1 .input 1) (xg.set 1 1) = some ((xg.set 1 1).set 1 v.val) := by
      simp [Op.eval, xg, x1, Data.init, Data.set, Data.setAddressSpace, s0, callStore,
        threeAddressSpaceStore, packDSStore, bufEncode, AddressSpace.ofList, AddressSpace.read?,
        Data.put, hv8]
    have h4 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
        8 (.store .state rfl 0 1) ((xg.set 1 1).set 1 v.val) = some y := by
      ext i
      · simp [Op.eval, xg, x1, y, Data.init, Data.set, Data.setAddressSpace, s0, callStore,
          threeAddressSpaceStore, AddressSpace.write?, hw, hf, hv8,
          Function.update_idem, st']
    refine seqOp hg (seqOp h2 (seqOp h3 (.op h4 ⟨rfl, fun p => by
      cases p <;> simp [y, st', xg, x1, s0, callStore, threeAddressSpaceStore, packDSStore,
        Data.init, Data.set, Data.setAddressSpace, bufEncode, AddressSpace.ofList, zeroAddressSpace,
        threeAddressSpacePeak, hf]⟩)))
  · by_cases hEq : a = n
    · simpa [y, st', hEq] using hv8
    · simp only [y, st', Function.update_self] at ha ⊢
      rw [Function.update_of_ne hEq]
      simpa only [hw] using hb.1 a (by omega)
  · simp only [y, st', Function.update_self] at ha ⊢
    simpa only [Function.update_of_ne (show a ≠ n by omega)] using hb.2 a (by omega)

private theorem buf_len_exec {n : ℕ} {st : AddressSpace}
    (hb : st.Bounded) (hw : st.width = 8) (hf : st.frontier = n) (hfit : Fits 8 n) :
    ∃ y : Data ThreeAddressSpacePort 2,
      CodeExecPeak 8 bufCode.opCode (.init (callStore st (bufEncode .len) 8 1))
        (fun z peak => z = y ∧ ∀ p, peak p ≤ threeAddressSpacePeak n 1 1 p) 6 ∧
      bufDecode .len (y.addressSpaces .output) = some n ∧
      (y.addressSpaces .state).Bounded ∧ (y.addressSpaces .state).width = 8 ∧
      (y.addressSpaces .state).frontier = n := by
  let s0 := callStore st (bufEncode .len) 8 1
  let x1 : Data ThreeAddressSpacePort 2 := (Data.init (r := 2) s0).set 0 1
  let out' : AddressSpace := ⟨8, 1, Function.update (fun _ => 0) 0 n⟩
  let y : Data ThreeAddressSpacePort 2 :=
    ⟨((x1.set 1 n).set 0 0).regs, Function.update s0 .output out'⟩
  have h1 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
      8 (.load 0 .input 0) (Data.init (r := 2) s0) = some x1 := by
    simp [Op.eval, x1, s0, callStore, threeAddressSpaceStore, packDSStore, Data.init, bufEncode,
      AddressSpace.ofList, AddressSpace.read?, Data.put, show Fits 8 1 by decide]
  have h2 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
      8 (.addressSpaceLen 1 .state) x1 = some (x1.set 1 n) := by
    simp [Op.eval, x1, Data.init, Data.set, s0, callStore, threeAddressSpaceStore, packDSStore,
      Data.put, hf, hfit]
  have h3 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
      8 (.const 0 0) (x1.set 1 n) = some ((x1.set 1 n).set 0 0) := by
    simp [Op.eval, Data.put, fits_zero]
  have h4 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
      8 (.store .output rfl 0 1) ((x1.set 1 n).set 0 0) = some y := by
    simp [Op.eval, x1, y, out', Data.init, Data.set, Data.setAddressSpace, s0, callStore,
      threeAddressSpaceStore, packDSStore, zeroAddressSpace, AddressSpace.write?, hfit]
  have hst : y.addressSpaces .state = st := by
    simp [y, s0, callStore, threeAddressSpaceStore, packDSStore]
  refine ⟨y, ?_, by simp [y, bufDecode, out', AddressSpace.read?], hst ▸ hb, hst ▸ hw, hst ▸ hf⟩
  exact seqOp h1 (.branch_neg (by simp [Cond.Holds, x1, Data.init, Data.set])
    (seqOp h2 (seqOp h3 (.op h4 ⟨rfl, fun p => by
      cases p <;> simp [y, out', x1, s0, callStore, threeAddressSpaceStore, packDSStore, Data.init,
        Data.set, bufEncode, AddressSpace.ofList, zeroAddressSpace, threeAddressSpacePeak, hf]⟩))))

private abbrev bufImpl : StateTransitionImpl bufCode bufSpec 8 8 0 :=
  StateTransitionImpl.ofFn
    (spaceBound := id)
    (peakSpaceBound := fun n o => match o with | .push _ => n + 1 | .len => n)
    (initTime := 0)
    (charge := fun _ _ => 6)
    (rep := fun n st => st.Bounded ∧ st.width = 8 ∧ st.frontier = n)
    (initInput := AddressSpace.empty 8)
    (encodeOp := bufEncode)
    (outLen := bufOutLen)
    (decodeOp := bufDecode)
    (initInput_bounded := AddressSpace.bounded_empty 8)
    (encodeOp_bounded := fun o _ =>
      match o with | .push v => bounded_tag_val v | .len => bounded_tag_one)
    (bounded := fun ⟨hb, hw, _⟩ => ⟨hb, hw⟩)
    (frontier_le := fun ⟨_, _, hf⟩ => hf.le)
    (init_exec := buf_init_exec)
    (step_exec := fun o ⟨hb, hw, hf⟩ _ hfit =>
      match o with
      | .push v =>
        let ⟨y, he, hr⟩ := buf_push_exec v hb hw hf hfit
        ⟨y.addressSpaces, 6,
          he.program_halts.mono (fun _ _ ⟨_, hs, rfl, hp⟩ => ⟨hs.symm, hp⟩) le_rfl,
          rfl, hr, le_rfl⟩
      | .len =>
        let ⟨y, he, hd, hr⟩ := buf_len_exec hb hw hf hfit
        ⟨y.addressSpaces, 6,
          he.program_halts.mono (fun _ _ ⟨_, hs, rfl, hp⟩ => ⟨hs.symm, hp⟩) le_rfl,
          hd, hr, le_rfl⟩)

example : ¬bufCode.toStandard.ReadsWidth :=
  DSCode.not_readsWidth_mapSimulates .exactStandard fun h => by
    rcases h with h | h <;> simp [bufCode, Code.ReadsWidth, Atom.ReadsWidth, Op.ReadsWidth] at h

example :
    let ops : List BufOp := [.push ⟨5, by decide⟩, .len]
    ∃ fin₀ tr s_fin st_fin t_ops,
      HaltsPeak 8 bufCode.toStandard.initProg (.init bufImpl.toStandard.initStore)
        (fun store peak => store = fin₀ ∧ ∀ p, peak p ≤ bufImpl.toStandard.initPeakBound p) 1 ∧
      bufImpl.toStandard.ExecSteps 0 (fin₀ .state) ops tr s_fin st_fin t_ops ∧
      t_ops ≤ 12 := by
  obtain ⟨fin₀, tr, s_fin, st_fin, t_ops, hinit, _, hsteps, hops, htr, _, hbound⟩ :=
    bufImpl.toStandard.seq_amortized [.push ⟨5, by decide⟩, .len] (fits_zero 8)
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩
      ⟨by decide, fun s₁ a hs => by
        obtain ⟨rfl, _⟩ := Prod.ext_iff.mp ((bufSpec.step_iff_stepFn _ _ s₁ a).mp hs)
        exact ⟨by decide, fun _ _ _ => trivial⟩⟩
  obtain ⟨_, _, htr_eq⟩ := (bufSpec.validTranscript_iff_run 0 tr s_fin).mp htr
  rw [hops] at htr_eq
  rw [htr_eq] at hbound
  exact ⟨fin₀, tr, s_fin, st_fin, t_ops, hinit, hsteps, by
    simpa [bufSpec, bufStep, StateTransitionImpl.mapSimulates] using hbound⟩

example :
    ∃ fin₀ tr s_fin st_fin t_prog,
      HaltsPeak 8 bufCode.initProg (.init bufImpl.initStore)
        (fun store peak => store = fin₀ ∧ ∀ p, peak p ≤ bufImpl.initPeakBound p) 1 ∧
      bufImpl.ExecProgramSteps bufCode.opProg 0 (fin₀ .state)
        [.push ⟨5, by decide⟩, .len] tr s_fin st_fin t_prog ∧
      t_prog ≤ 14 := by
  obtain ⟨fin₀, tr, s_fin, st_fin, t_prog, hinit, _, hsteps, hops, htr, _, hbound⟩ :=
    bufImpl.seq_program_amortized [.push ⟨5, by decide⟩, .len] (fits_zero 8)
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩
      ⟨by decide, fun s₁ a hs => by
        obtain ⟨rfl, _⟩ := Prod.ext_iff.mp ((bufSpec.step_iff_stepFn _ _ s₁ a).mp hs)
        exact ⟨by decide, fun _ _ _ => trivial⟩⟩
  obtain ⟨_, _, htr_eq⟩ := (bufSpec.validTranscript_iff_run 0 tr s_fin).mp htr
  rw [hops] at htr_eq
  rw [htr_eq] at hbound
  simp only [bufSpec, StateTransitionSpec.canonicalTranscript, StateTransitionSpec.stepFn,
    StateTransitionSpec.totalCostTranscript, bufStep] at hbound
  exact ⟨fin₀, tr, s_fin, st_fin, t_prog, hinit, hsteps, by omega⟩

example :
    let client : bufImpl.withPeakFits.Client ℕ :=
      .liftBind (.push ⟨5, by decide⟩) fun _ => .liftBind .len .pure
    ∃ st_fin traces s_fin tr,
      DataStructure.Executes bufImpl.StepExec client (zeroAddressSpace 8 0) 1 st_fin traces ∧
      bufImpl.withPeakFits.ClientRun (0 : ℕ) client 1 s_fin tr ∧
      bufImpl.toImpl.rep s_fin st_fin ∧
      DataStructure.total id traces ≤ 12 := by
  intro client
  have hrep₀ : bufImpl.toImpl.rep (0 : ℕ) (zeroAddressSpace 8 0) :=
    ⟨bounded_zeroAddressSpace 8 0, rfl, rfl⟩
  have hvalid : bufImpl.withPeakFits.DemonicValid (0 : ℕ) client := by
    refine .liftBind _ _ ⟨trivial, by decide⟩ fun s₁ a hstep => ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hstep
    exact .liftBind _ _ ⟨trivial, by decide⟩ fun s₂ b _ => .pure s₂ b
  obtain ⟨ans, st_fin, traces, s_fin, tr, hex, hrun, hrep_f, _, hcost⟩ :=
    bufImpl.toAmortized.exists_demonic client hrep₀ hvalid
  dsimp only [client] at hex hrun ⊢
  match ans, s_fin, tr, hex, hrun, hrep_f, hcost with
  | _, _, _, hex, hrun@(.liftBind _ _ _ _ hstep₁ (.liftBind _ _ _ _ hstep₂ (.pure _ _))),
      hrep_f, hcost =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hstep₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hstep₂
    exact ⟨st_fin, traces, (1 : ℕ), _, hex, hrun, hrep_f, hcost⟩

example {st st_fin : AddressSpace} {tr : bufSpec.Transcript} {s_fin t_prog : ℕ} :
    ¬bufImpl.ExecProgramSteps [.halt] 1 st [.len] tr s_fin st_fin t_prog :=
  bufImpl.not_execProgramSteps_halt fun _ a hstep ⟨hdec, _⟩ => by
    obtain ⟨_, rfl⟩ := Prod.ext_iff.mp ((bufSpec.step_iff_stepFn 1 .len _ a).mp hstep)
    simp [bufDecode, bufOutLen, zeroAddressSpace, AddressSpace.read?, bufSpec, bufStep,
      StateTransitionSpec.stepFn] at hdec

private theorem buf_validTranscript_le : ∀ {s₀ s : ℕ} {tr : bufSpec.Transcript},
    bufSpec.ValidTranscript s₀ tr s → s ≤ s₀ + tr.ops.length
  | _, _, [], .nil _ => le_rfl
  | s₀, _, ⟨o, _, s₁⟩ :: tr, .cons _ _ hstep hrest => by
    have ih := buf_validTranscript_le hrest
    obtain ⟨hs', _⟩ := Prod.ext_iff.mp ((bufSpec.step_iff_stepFn s₀ o s₁ _).mp hstep)
    cases o <;>
      simp only [bufSpec, bufStep, StateTransitionSpec.stepFn,
        StateTransitionSpec.Transcript.ops, List.map_cons, List.length_cons] at hs' ih ⊢ <;>
      omega

private noncomputable def bufObliv :=
  bufImpl.toRandomized.toObliviousSequenceImpl
    (fun pref => pref.length) (fun pref _ => pref.length + 1) (fun _ => 6)
    (fun _ _ htr => by
      dsimp only [StateTransitionImpl.toRandomized, id]
      have h := buf_validTranscript_le htr
      omega)
    (fun _ _ o htr _ => by
      have h := buf_validTranscript_le htr
      cases o <;> dsimp only [StateTransitionImpl.toRandomized] <;> omega)
    (fun _ _ _ => le_rfl)

example :
    let S := bufSpec.toObliviousSequenceSpec 0
    ∃ (ν₀ : PMF (LatentState bufObliv.Latent (AddressSpaceStore ThreeAddressSpacePort)))
      (ν_final : PMF (SeqOutcome bufObliv.Latent S.Result
        (AddressSpaceStore ThreeAddressSpacePort)))
      (T_prog : ℝ≥0∞),
      S.Contract [.push ⟨5, by decide⟩, .len] (ν_final.map SeqOutcome.transcript) ∧
      Randomized.ExecProgramSteps S bufObliv.Latent 8 8 8 bufObliv.spaceBound
        bufObliv.peakSpaceBound bufObliv.encodeOp bufObliv.outLen bufObliv.decodeOp
        bufCode.opProg [] [.push ⟨5, by decide⟩, .len]
        (ν₀.map SeqOutcome.ofLatentState) ν_final T_prog ∧
      T_prog ≤ 14 := by
  have hf1 : Fits 8 1 := by decide
  have hf2 : Fits 8 2 := by decide
  obtain ⟨ν₀, ν_final, T_prog, _, hex, _, hcon, hcost⟩ :=
    bufObliv.seq_toExecProgramDist [.push ⟨5, by decide⟩, .len] (fits_zero 8)
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩ ⟨hf1, hf2, trivial⟩
  refine ⟨ν₀, ν_final, T_prog, hcon, hex, ?_⟩
  simp only [bufObliv, StateTransitionImpl.toRandomized,
    Randomized.StateTransitionImpl.toObliviousSequenceImpl,
    Randomized.ObliviousSequenceImpl.totalCharge, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_cons, List.length_nil, Nat.cast_zero, zero_add] at hcost
  norm_num at hcost
  exact hcost

example (store : AddressSpaceStore ThreeAddressSpacePort) (T_prog : ℝ≥0∞) :
    let S := bufSpec.toObliviousSequenceSpec 0
    let t₀ : SeqOutcome bufObliv.Latent S.Result (AddressSpaceStore ThreeAddressSpacePort) :=
      ⟨⟨(), 0, []⟩, store, []⟩
    let t₁ : SeqOutcome bufObliv.Latent S.Result (AddressSpaceStore ThreeAddressSpacePort) :=
      ⟨⟨(), 0, []⟩, store, [⟨.len, 1⟩]⟩
    ¬Randomized.ExecProgramSteps (resizeMode := .full) (B := .exact) (r := 2)
      S bufObliv.Latent 8 8 8 bufObliv.spaceBound bufObliv.peakSpaceBound
      bufObliv.encodeOp bufObliv.outLen bufObliv.decodeOp
      [.halt] [] [.len] (PMF.pure t₀) (PMF.pure t₁) T_prog :=
  Randomized.not_execProgramSteps_halt (t := ⟨⟨(), 0, []⟩, store, []⟩) (by simp)
    fun a hdec _ u hu hpref => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hu
      have ha0 : a = 0 := Option.some.inj <| by
        simpa [bufObliv, StateTransitionImpl.toRandomized,
          Randomized.StateTransitionImpl.toObliviousSequenceImpl, bufDecode, bufOutLen,
          zeroAddressSpace, AddressSpace.read?] using hdec.symm
      subst ha0
      simp at hpref

/-! ### Witness 2: Genuine randomized fixed-capacity (`.fixed`) witness using `CodeExecDist.rand` -/

private def coinCode : DSCode .fixed .standard 2 where
  initCode :=
    .seq (.op (.const 1 1))
      (.seq (.rand 1 1)
        (.op (.store .state rfl 0 1)))
  opCode :=
    .seq (.op (.const 1 1))
      (.seq (.rand 1 1)
        (.seq (.op (.store .state rfl 0 1))
          (.seq (.op (.const 1 1))
            (.op (.store .output rfl 0 1)))))

private abbrev pingSpec : StateTransitionSpec :=
  StateTransitionSpec.ofFn fun (_ : Unit) (_ : Unit) => ((), (1 : ℕ))

private def coinInitData (k : Fin 2) : Data ThreeAddressSpacePort 2 :=
  let init := callStore (zeroAddressSpace 8 1) (.empty 8) 8 0
  ⟨Function.update (fun _ : Fin 2 => 0) 1 k.val,
    Function.update init .state ⟨8, 1, Function.update (fun _ => 0) 0 k.val⟩⟩

private def coinStepData (st : AddressSpace) (k : Fin 2) : Data ThreeAddressSpacePort 2 :=
  let s0 := callStore st (.empty 8) 8 1
  let s1 := Function.update s0 .state ⟨8, 1, Function.update st.mem 0 k.val⟩
  ⟨Function.update (fun _ : Fin 2 => 0) 1 1,
    Function.update s1 .output ⟨8, 1, Function.update (fun _ => 0) 0 1⟩⟩

private theorem coin_init_code :
    CodeExecDist 8 coinCode.initCode (.init (callStore (zeroAddressSpace 8 1) (.empty 8) 8 0))
      (threeAddressSpacePeak 1 0 0) 3 ((ProbComp.unifFin 1).eval.map coinInitData) := by
  let init := callStore (zeroAddressSpace 8 1) (.empty 8) 8 0
  have hpeak : ∀ p, (init p).frontier ≤ threeAddressSpacePeak 1 0 0 p := fun p => by
    cases p <;> exact le_rfl
  have h1 : Fits 8 1 := by decide
  let x1 : Data ThreeAddressSpacePort 2 := (Data.init (r := 2) init).set 1 1
  have hrest : CodeExecDist (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
      8 (.seq (.rand 1 1) (.op (.store .state rfl 0 1)))
      x1 (threeAddressSpacePeak 1 0 0) 2
      ((ProbComp.unifFin 1).eval.map coinInitData) := by
    let postFn (z : Data ThreeAddressSpacePort 2) : Data ThreeAddressSpacePort 2 :=
      ⟨Function.update (fun _ : Fin 2 => 0) 1 (z.regs 1),
        Function.update init .state ⟨8, 1, Function.update (fun _ => 0) 0 (z.regs 1)⟩⟩
    have hrand : CodeExecDist (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
        8 (.rand 1 1) x1 (threeAddressSpacePeak 1 0 0) 1
        ((ProbComp.unifFin 1).eval.map fun k => x1.set 1 k.val) :=
      CodeExecDist.rand hpeak h1
    refine (CodeExecDist.seq_const (B₂ := 1) (μ₂ := fun z => PMF.pure (postFn z)) hrand
      (fun z hz => ?_) (fun _ _ => le_rfl)).congr_dist ?_ (by norm_num)
    · obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      have hk8 : Fits 8 k.val := Nat.lt_trans k.isLt (by decide)
      have hev : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
          8 (.store .state rfl 0 1) (x1.set 1 k.val) = some (postFn (x1.set 1 k.val)) := by
        simp [Op.eval, x1, postFn, Data.init, Data.set, Data.setAddressSpace, init, callStore,
          threeAddressSpaceStore, packDSStore, zeroAddressSpace, AddressSpace.write?, hk8,
          Function.update_idem]
      simpa only [Nat.cast_one] using CodeExecDist.of_codeExecPeak (.op hev ⟨rfl, fun p => by
        cases p <;> simp [x1, postFn, init, Data.set, Data.init, callStore, threeAddressSpaceStore,
          packDSStore, zeroAddressSpace, AddressSpace.empty, threeAddressSpacePeak]⟩)
    · rw [PMF.bind_map]
      exact PMF.bind_pure_comp (fun k : Fin 2 => postFn (x1.set 1 k.val)) (ProbComp.unifFin 1).eval
  have h0 : CodeExecDist (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
      8 (.op (.const 1 1)) (.init init) (threeAddressSpacePeak 1 0 0) 1 (PMF.pure x1) := by
    simpa only [Nat.cast_one] using
      CodeExecDist.of_codeExecPeak (w := 8) (x := Data.init (r := 2) init)
        (.op (by simp [Op.eval, Data.put, h1, x1]) ⟨rfl, fun p => max_le (hpeak p) (hpeak p)⟩)
  exact (CodeExecDist.seq_pure h0 hrest).congr_dist rfl (by norm_num)

private theorem coin_step_code {st : AddressSpace} (hw : st.width = 8) (hf : st.frontier = 1) :
    CodeExecDist 8 coinCode.opCode (.init (callStore st (.empty 8) 8 1))
      (threeAddressSpacePeak 1 0 1) 5 ((ProbComp.unifFin 1).eval.map (coinStepData st)) := by
  let s0 := callStore st (.empty 8) 8 1
  have h1 : Fits 8 1 := by decide
  have hpeak : ∀ q, (s0 q).frontier ≤ threeAddressSpacePeak 1 0 1 q := fun q => by
    cases q <;> simp [s0, callStore, threeAddressSpaceStore, packDSStore, zeroAddressSpace,
      threeAddressSpacePeak, AddressSpace.empty, hf]
  let x1 : Data ThreeAddressSpacePort 2 := (Data.init (r := 2) s0).set 1 1
  have hrest : CodeExecDist (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
      8 (.seq (.rand 1 1) (.seq (.op (.store .state rfl 0 1))
      (.seq (.op (.const 1 1)) (.op (.store .output rfl 0 1)))))
      x1 (threeAddressSpacePeak 1 0 1) 4
      ((ProbComp.unifFin 1).eval.map (coinStepData st)) := by
    let postFn (z : Data ThreeAddressSpacePort 2) : Data ThreeAddressSpacePort 2 :=
      let s1 := Function.update s0 .state ⟨8, 1, Function.update st.mem 0 (z.regs 1)⟩
      ⟨Function.update (fun _ : Fin 2 => 0) 1 1,
        Function.update s1 .output ⟨8, 1, Function.update (fun _ => 0) 0 1⟩⟩
    have hrand : CodeExecDist (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
        8 (.rand 1 1) x1 (threeAddressSpacePeak 1 0 1) 1
        ((ProbComp.unifFin 1).eval.map fun k => x1.set 1 k.val) :=
      CodeExecDist.rand hpeak h1
    refine (CodeExecDist.seq_const (B₂ := 3) (μ₂ := fun z => PMF.pure (postFn z)) hrand
      (fun z hz => ?_) (fun _ _ => le_rfl)).congr_dist ?_ (by norm_num)
    · obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      have hk8 : Fits 8 k.val := Nat.lt_trans k.isLt (by decide)
      let st1 : AddressSpace := ⟨8, 1, Function.update st.mem 0 k.val⟩
      let x2 : Data ThreeAddressSpacePort 2 := (x1.set 1 k.val).setAddressSpace .state st1
      have hpeak2 : ∀ q, (x2.addressSpaces q).frontier ≤ threeAddressSpacePeak 1 0 1 q := by
        intro q
        cases q <;> simp [x2, x1, st1, s0, Data.setAddressSpace, Data.set, Data.init, callStore,
          threeAddressSpaceStore, packDSStore, zeroAddressSpace, threeAddressSpacePeak,
          AddressSpace.empty]
      have hev1 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
          8 (.store .state rfl 0 1) (x1.set 1 k.val) = some x2 := by
        simp [Op.eval, x1, x2, st1, Data.init, Data.set, Data.setAddressSpace, s0, callStore,
          threeAddressSpaceStore, packDSStore, AddressSpace.write?, hw, hf, hk8]
      have hev3 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
          8 (.store .output rfl 0 1) (x2.set 1 1) = some (postFn (x1.set 1 k.val)) := by
        simp [Op.eval, x1, x2, st1, postFn, Data.init, Data.set, Data.setAddressSpace, s0,
          callStore, threeAddressSpaceStore, packDSStore, zeroAddressSpace, AddressSpace.write?,
          h1, Function.update_idem]
      refine (CodeExecDist.seq_pure
          (.of_codeExecPeak (.op hev1 ⟨rfl, fun q => max_le (hpeak q) (hpeak2 q)⟩))
        (CodeExecDist.seq_pure
          (.of_codeExecPeak (.op (y := x2.set 1 1) (by simp [Op.eval, Data.put, h1])
            ⟨rfl, fun q => max_le (hpeak2 q) (hpeak2 q)⟩))
          (.of_codeExecPeak (.op hev3 ⟨rfl, fun q => max_le (hpeak2 q) (by
            cases q <;> simp [postFn, s0, callStore, threeAddressSpaceStore, packDSStore,
              AddressSpace.empty, threeAddressSpacePeak])⟩)))).congr_dist rfl (by norm_num)
    · rw [PMF.bind_map]
      exact PMF.bind_pure_comp (fun k : Fin 2 => postFn (x1.set 1 k.val)) (ProbComp.unifFin 1).eval
  have h0 : CodeExecDist (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
      8 (.op (.const 1 1)) (.init s0) (threeAddressSpacePeak 1 0 1) 1 (PMF.pure x1) := by
    simpa only [Nat.cast_one] using
      CodeExecDist.of_codeExecPeak (w := 8) (x := Data.init (r := 2) s0)
        (.op (by simp [Op.eval, Data.put, h1, x1]) ⟨rfl, fun p => max_le (hpeak p) (hpeak p)⟩)
  exact (CodeExecDist.seq_pure h0 hrest).congr_dist rfl (by norm_num)

private def coinRep (θ : Fin 2) (_ : Unit) (st : AddressSpace) : Prop :=
  st.Bounded ∧ st.width = 8 ∧ st.frontier = 1 ∧ st.mem 0 = θ.val

private theorem coin_init_exec (_ : Fits 8 1) :
    ∃ ν₀ : PMF (Fin 2 × AddressSpaceStore ThreeAddressSpacePort),
      Randomized.CodeExecStore 8 coinCode.initCode
        (callStore (zeroAddressSpace 8 1) (.empty 8) 8 0)
        (threeAddressSpacePeak 1 0 0) 3 (ν₀.map Prod.snd) ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ 1 * (ProbComp.unifFin 1).eval θ) ∧
      ∀ p ∈ ν₀.support, coinRep p.1 () (p.2 .state) ∧ 0 ≤ 0 := by
  let ν₀ := (ProbComp.unifFin 1).eval.map fun k => (k, (coinInitData k).addressSpaces)
  refine ⟨ν₀, .of_codeExecDist coin_init_code ?_,
    fun θ => by simp [ν₀, PMF.map_comp], fun _ hp => ?_⟩
  · rw [PMF.map_comp, PMF.map_comp]
    rfl
  obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  have hst : (coinInitData k).addressSpaces .state = ⟨8, 1, Function.update (fun _ => 0) 0 k.val⟩ :=
    by simp [coinInitData]
  refine ⟨⟨⟨fun a ha => ?_, fun a ha => ?_⟩, by simp [hst], by simp [hst], by simp [hst]⟩, le_rfl⟩
  · simp only [hst] at ha ⊢
    obtain rfl : a = 0 := by omega
    exact Nat.lt_trans k.isLt (by decide)
  · simp only [hst] at ha ⊢
    simp [show a ≠ 0 by omega]

private theorem coin_step_exec {s : Unit} (_ : Unit) (ν : PMF (Fin 2 × AddressSpace))
    (_ : pingSpec.valid s ()) (_ : Fits 8 1)
    (_ : ∀ θ, (ν.map Prod.fst) θ ≤ 1 * (ProbComp.unifFin 1).eval θ)
    (hsupp : ∀ p ∈ ν.support, coinRep p.1 s p.2) :
    ∃ (μ_step : Fin 2 × AddressSpace → PMF (Fin 2 × AddressSpaceStore ThreeAddressSpacePort))
      (T_step : Fin 2 × AddressSpace → ℝ≥0∞),
      (∀ p ∈ ν.support,
        Randomized.CodeExecStore 8 coinCode.opCode (callStore p.2 (.empty 8) 8 1)
          (threeAddressSpacePeak 1 0 1) (T_step p) ((μ_step p).map Prod.snd) ∧
        ∀ q ∈ (μ_step p).support,
          (q.2 .output).read? 0 = some (pingSpec.stepFn s ()).2 ∧
          coinRep q.1 (pingSpec.stepFn s ()).1 (q.2 .state)) ∧
      (∀ θ', ((ν.bind μ_step).map Prod.fst) θ' ≤ 1 * (ProbComp.unifFin 1).eval θ') ∧
      (∑' p, ν p * (T_step p + ∑' q, μ_step p q * ((0 : ℕ) : ℝ≥0∞))) ≤
        ((5 : ℕ) : ℝ≥0∞) + ∑' p, ν p * ((0 : ℕ) : ℝ≥0∞) := by
  let μ_step (p : Fin 2 × AddressSpace) :=
    (ProbComp.unifFin 1).eval.map fun k => (k, (coinStepData p.2 k).addressSpaces)
  refine ⟨μ_step, fun _ => 5, fun p hp => ?_, fun θ' => ?_,
    by simp [ENNReal.tsum_mul_right, ν.tsum_coe]⟩
  · obtain ⟨hb, hw, hf, _⟩ := hsupp p hp
    refine ⟨.of_codeExecDist (coin_step_code hw hf) ?_, fun _ hq => ?_⟩
    · rw [PMF.map_comp, PMF.map_comp]
      rfl
    · obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      have hst : (coinStepData p.2 k).addressSpaces .state =
          ⟨8, 1, Function.update p.2.mem 0 k.val⟩ := by simp [coinStepData]
      refine ⟨by simp [coinStepData, AddressSpace.read?],
        ⟨fun a ha => ?_, fun a ha => ?_⟩, by simp [hst], by simp [hst], by simp [hst]⟩
      · simp only [hst] at ha ⊢
        obtain rfl : a = 0 := by omega
        exact Nat.lt_trans k.isLt (by decide)
      · simp only [hst] at ha ⊢
        simp [show a ≠ 0 by omega, hb.2 a (by omega)]
  · have hconst : (fun p => (μ_step p).map Prod.fst) = fun _ => (ProbComp.unifFin 1).eval :=
      funext fun _ => by
        rw [PMF.map_comp]
        exact PMF.map_id _
    rw [PMF.map_bind, hconst, PMF.bind_const, one_mul]

private noncomputable abbrev coinImpl : Randomized.StateTransitionImpl coinCode pingSpec 8 8 () :=
  Randomized.StateTransitionImpl.ofFn
    (Seed := Fin 2)
    (seedLaw := fun _ => (ProbComp.unifFin 1).eval)
    (seedSlack_ne_top := ENNReal.one_ne_top)
    (spaceBound := fun _ => 1)
    (peakSpaceBound := fun _ _ => 1)
    (initFrontier := 1)
    (initTime := 3)
    (charge := fun _ _ => 5)
    (rep := coinRep)
    (initInput := AddressSpace.empty 8)
    (encodeOp := fun _ => AddressSpace.empty 8)
    (outLen := fun _ => 1)
    (decodeOp := fun _ out => out.read? 0)
    (initInput_bounded := AddressSpace.bounded_empty 8)
    (encodeOp_bounded := fun _ _ => AddressSpace.bounded_empty 8)
    (bounded := fun ⟨hb, hw, _, _⟩ => ⟨hb, hw⟩)
    (frontier_le := fun ⟨_, _, hf, _⟩ => hf.le)
    (init_exec := coin_init_exec)
    (step_exec := coin_step_exec)

example :
    ∃ (ν₀ : PMF (coinImpl.Seed × AddressSpaceStore ThreeAddressSpacePort))
      (ν_final : PMF (CoupledState coinImpl.Seed Unit (AddressSpaceStore ThreeAddressSpacePort)))
      (T_prog C_ops : ℝ≥0∞),
      ExecProgramDist 8 coinCode.initProg ⟨0, .init coinImpl.initStore⟩ coinImpl.initPeakBound 4
        (ν₀.map Prod.snd) ∧
      coinImpl.ExecProgramSteps coinCode.opProg [(), ()] (ν₀.map (CoupledState.lift ()))
        ν_final T_prog C_ops ∧
      T_prog ≤ C_ops + 2 := by
  have h1 : Fits 8 1 := by decide
  obtain ⟨ν₀, ν_final, T_prog, C_ops, hinit, _, hex, _, hamort⟩ :=
    coinImpl.seq_toExecProgramDist [(), ()] h1
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩
      ⟨h1, fun _ _ _ => ⟨h1, fun _ _ _ => trivial⟩⟩
  refine ⟨ν₀, ν_final, T_prog, C_ops, ?_, hex, ?_⟩
  · norm_num at hinit
    exact hinit
  · norm_num at hamort ⊢
    simpa using hamort

example {store : AddressSpaceStore ThreeAddressSpacePort}
    {ν_final : PMF (CoupledState coinImpl.Seed Unit (AddressSpaceStore ThreeAddressSpacePort))}
    {T_prog C_ops : ℝ≥0∞} :
    ¬coinImpl.ExecProgramSteps [.halt] [()] (PMF.pure ⟨(0 : Fin 2), (), store⟩)
      ν_final T_prog C_ops :=
  coinImpl.not_execProgramSteps_halt (t := ⟨(0 : Fin 2), (), store⟩) (by simp)
    fun _ _ a hstep ⟨hdec, _⟩ => by
      obtain ⟨_, rfl⟩ := Prod.ext_iff.mp ((pingSpec.step_iff_stepFn () () _ a).mp hstep)
      simp [zeroAddressSpace, AddressSpace.read?, pingSpec] at hdec

/-! ### Witness 3: Two-register reductions (`RegisterReduce`) -/

section RegisterReduce

open Cslib.WordRAM.RegisterReduce
  (exactAdditiveSimExact exactAdditiveSimStandard arity_le_two_exact arity_le_two_standard)
open Cslib.WordRAM.AddressSpace.RegisterReduce
  (dilation clearCost growZeroCost growZeroPrefix growZeroPrefix_init_execPeak
    growZeroPrefix_size emb shiftPeak)
open Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce

private def latchCode : DSCode .full .exact 3 where
  initCode := .seq (.op (.const 2 1)) (.op (.store .state rfl 0 2))
  opCode := .seq (.op (.load 2 .state 0)) (.op (.store .output rfl 0 2))

private def latchRep (_ : Unit) (st : AddressSpace) : Prop :=
  st.Bounded ∧ st.width = 6 ∧ st.frontier = 1 ∧ st.mem 0 = 1

private abbrev latchImpl : StateTransitionImpl latchCode pingSpec 4 6 () :=
  StateTransitionImpl.ofFn
    (spaceBound := fun _ => 1)
    (peakSpaceBound := fun _ _ => 1)
    (initFrontier := 1)
    (initTime := 2)
    (initPotential := 1)
    (charge := fun _ _ => 2)
    (rep := latchRep)
    (potential := fun _ => 1)
    (outWidth := 2)
    (initInput := AddressSpace.empty 5)
    (encodeOp := fun _ => AddressSpace.empty 5)
    (outLen := fun _ => 1)
    (decodeOp := fun _ out => out.read? 0)
    (initInput_bounded := AddressSpace.bounded_empty 5)
    (encodeOp_bounded := fun _ _ => AddressSpace.bounded_empty 5)
    (bounded := fun ⟨hb, hw, _, _⟩ => ⟨hb, hw⟩)
    (frontier_le := fun ⟨_, _, hf, _⟩ => hf.le)
    (init_exec := fun _ => by
      let s0 := callStore (zeroAddressSpace 6 1) (.empty 5) 2 0
      let x1 : Data ThreeAddressSpacePort 3 := (Data.init (r := 3) s0).set 2 1
      let st1 : AddressSpace := ⟨6, 1, Function.update (fun _ => 0) 0 1⟩
      let y : Data ThreeAddressSpacePort 3 := x1.setAddressSpace .state st1
      have h1 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
          4 (.const 2 1) (Data.init (r := 3) s0) = some x1 := by
        simp [Op.eval, Data.put, x1, show Fits 4 1 by decide]
      have h2 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
          4 (.store .state rfl 0 2) x1 = some y := by
        simp [Op.eval, x1, y, st1, s0, Data.init, Data.set, Data.setAddressSpace, callStore,
          threeAddressSpaceStore, packDSStore, zeroAddressSpace, AddressSpace.write?,
          show Fits 6 1 by decide]
      have he : CodeExecPeak 4 latchCode.initCode (.init s0)
          (fun z peak => z = y ∧ ∀ p, peak p ≤ threeAddressSpacePeak 1 0 0 p) 2 :=
        seqOp h1 (.op h2 ⟨rfl, fun p => by
          cases p <;> simp [y, st1, x1, s0, Data.setAddressSpace, Data.set, Data.init, callStore,
            threeAddressSpaceStore, packDSStore, zeroAddressSpace, AddressSpace.empty,
            threeAddressSpacePeak]⟩)
      refine ⟨y.addressSpaces,
        he.program_halts.mono (fun _ _ ⟨_, hs, rfl, hp⟩ => ⟨hs.symm, hp⟩) le_rfl,
        ⟨⟨fun a ha => ?_, fun a ha => ?_⟩, by simp [y, Data.setAddressSpace, st1],
          by simp [y, Data.setAddressSpace, st1], by simp [y, Data.setAddressSpace, st1]⟩, le_rfl⟩
      · simp only [y, Data.setAddressSpace, Function.update_self, st1] at ha ⊢
        obtain rfl : a = 0 := by omega
        decide
      · simp only [y, Data.setAddressSpace, Function.update_self, st1] at ha ⊢
        simp [show a ≠ 0 by omega])
    (step_exec := fun {s st} _ ⟨hb, hw, hf, hm⟩ _ _ => by
      let s0 := callStore st (.empty 5) 2 1
      let x1 : Data ThreeAddressSpacePort 3 := (Data.init (r := 3) s0).set 2 1
      let out1 : AddressSpace := ⟨2, 1, Function.update (fun _ => 0) 0 1⟩
      let y : Data ThreeAddressSpacePort 3 := x1.setAddressSpace .output out1
      have h1 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
          4 (.load 2 .state 0) (Data.init (r := 3) s0) = some x1 := by
        simp [Op.eval, x1, s0, Data.init, callStore, threeAddressSpaceStore, packDSStore,
          AddressSpace.read?, Data.put, hf, hm, show Fits 4 1 by decide]
      have h2 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
          4 (.store .output rfl 0 2) x1 = some y := by
        simp [Op.eval, x1, y, out1, s0, Data.init, Data.set, Data.setAddressSpace, callStore,
          threeAddressSpaceStore, packDSStore, zeroAddressSpace, AddressSpace.write?,
          show Fits 2 1 by decide]
      have hst : y.addressSpaces .state = st := by
        simp [y, x1, s0, Data.setAddressSpace, Data.set, Data.init, callStore,
          threeAddressSpaceStore, packDSStore]
      have he : CodeExecPeak 4 latchCode.opCode (.init s0)
          (fun z peak => z = y ∧ ∀ p, peak p ≤ threeAddressSpacePeak 1 0 1 p) 2 :=
        seqOp h1 (.op h2 ⟨rfl, fun p => by
          cases p <;> simp [y, out1, x1, s0, Data.setAddressSpace, Data.set, Data.init, callStore,
            threeAddressSpaceStore, packDSStore, zeroAddressSpace, AddressSpace.empty,
            threeAddressSpacePeak, hf]⟩)
      refine ⟨y.addressSpaces, 2,
        he.program_halts.mono (fun _ _ ⟨_, hs, rfl, hp⟩ => ⟨hs.symm, hp⟩) le_rfl,
        by simp [y, out1, Data.setAddressSpace, AddressSpace.read?],
        hst.symm ▸ ⟨hb, hw, hf, hm⟩, le_rfl⟩)

example :
    ¬(reduceDSCode exactAdditiveSimExact latchCode).ReadsWidth ∧
      ¬(reduceDSCodeGrow exactAdditiveSimExact bufCode).ReadsWidth :=
  ⟨reduceDSCode_not_readsWidth exactAdditiveSimExact fun h => by
      rcases h with h | h <;>
        simp [latchCode, Code.ReadsWidth, Atom.ReadsWidth, Op.ReadsWidth] at h,
    reduceDSCodeGrow_not_readsWidth exactAdditiveSimExact fun h => by
      rcases h with h | h <;> simp [bufCode, Code.ReadsWidth, Atom.ReadsWidth, Op.ReadsWidth] at h⟩

example :
    let C' := reduceStateTransition exactAdditiveSimExact arity_le_two_exact (by decide) latchImpl
    C'.initFrontier = 4 ∧
      ∃ fin₀ tr s_fin st_fin t_prog,
        HaltsPeak 4 (reduceDSCode exactAdditiveSimExact latchCode).initProg
          (.init C'.initStore)
          (fun store peak => store = fin₀ ∧ ∀ p, peak p ≤ C'.initPeakBound p) 25 ∧
        C'.ExecProgramSteps (reduceDSCode exactAdditiveSimExact latchCode).opProg
          () (fin₀ .state) [()] tr s_fin st_fin t_prog ∧
        st_fin.frontier = 4 ∧ st_fin.mem 2 = 0 ∧ st_fin.mem 3 = 1 ∧ t_prog ≤ 25 := by
  intro C'
  have hf4 : Fits 4 (1 + 3) := by decide
  obtain ⟨fin₀, tr, s_fin, st_fin, t_prog, hinit, _, hsteps, hops, htr, ⟨hzp, _, _, hf, hm⟩,
    hbound⟩ := C'.seq_program_amortized [()] hf4 ⟨trivial, fun _ _ _ => trivial⟩
      ⟨hf4, fun _ _ _ => trivial⟩
  obtain ⟨_, _, htr_eq⟩ := (pingSpec.validTranscript_iff_run () tr s_fin).mp htr
  rw [hops] at htr_eq
  rw [htr_eq] at hbound
  simp only [C', reduceStateTransition, DSSim.liftDet, reduceDSSim, dilation, clearCost, pingSpec,
    StateTransitionSpec.canonicalTranscript, StateTransitionSpec.totalCostTranscript] at hbound
  have hfr : st_fin.frontier = 4 := by
    have hge := hzp.1
    dsimp only [reduceDSSim, dropBank] at hf
    omega
  exact ⟨rfl, fin₀, tr, s_fin, st_fin, t_prog, hinit, hsteps, hfr, hzp.2 2 (by decide), hm,
    by omega⟩

example :
    let C' := reduceStateTransitionGrow exactAdditiveSimExact arity_le_two_exact
      (by decide) latchImpl
    C'.initFrontier = 1 ∧
      ∃ fin₀ tr s_fin st_fin t_prog,
        HaltsPeak 4 (reduceDSCodeGrow exactAdditiveSimExact latchCode).initProg
          (.init C'.initStore)
          (fun store peak => store = fin₀ ∧ ∀ p, peak p ≤ C'.initPeakBound p) 29 ∧
        C'.ExecProgramSteps (reduceDSCodeGrow exactAdditiveSimExact latchCode).opProg
          () (fin₀ .state) [()] tr s_fin st_fin t_prog ∧
        HasZeroPrefix 3 st_fin ∧ st_fin.mem 3 = 1 ∧ t_prog ≤ 25 := by
  intro C'
  have hf4 : Fits 4 (1 + 3) := by decide
  obtain ⟨fin₀, tr, s_fin, st_fin, t_prog, hinit, _, hsteps, hops, htr, ⟨hzp, _, _, _, hm⟩,
    hbound⟩ := C'.seq_program_amortized [()] hf4 ⟨trivial, fun _ _ _ => trivial⟩
      ⟨hf4, fun _ _ _ => trivial⟩
  obtain ⟨_, _, htr_eq⟩ := (pingSpec.validTranscript_iff_run () tr s_fin).mp htr
  rw [hops] at htr_eq
  rw [htr_eq] at hbound
  simp only [C', reduceStateTransitionGrow, DSSim.liftDet, reduceGrowDSSim, reduceDSSim, dilation,
    clearCost, pingSpec, StateTransitionSpec.canonicalTranscript,
    StateTransitionSpec.totalCostTranscript] at hbound
  exact ⟨rfl, fin₀, tr, s_fin, st_fin, t_prog, hinit, hsteps, hzp, hm, by omega⟩

private abbrev bufRedGrow :=
  reduceStateTransitionGrow exactAdditiveSimExact arity_le_two_exact le_rfl bufImpl

example :
    bufRedGrow.initFrontier = 0 ∧
      ∃ fin₀ tr s_fin st_fin t_prog,
        HaltsPeak 8 (reduceDSCodeGrow exactAdditiveSimExact bufCode).initProg
          (.init bufRedGrow.initStore)
          (fun store peak => store = fin₀ ∧ ∀ p, peak p ≤ bufRedGrow.initPeakBound p) 8 ∧
        bufRedGrow.ExecProgramSteps (reduceDSCodeGrow exactAdditiveSimExact bufCode).opProg
          0 (fin₀ .state) [.push ⟨5, by decide⟩, .len] tr s_fin st_fin t_prog ∧
        st_fin.frontier = 3 ∧ t_prog ≤ 118 := by
  obtain ⟨fin₀, tr, s_fin, st_fin, t_prog, hinit, _, hsteps, hops, htr, ⟨hzp, _, _, hf⟩,
    hbound⟩ := bufRedGrow.seq_program_amortized [.push ⟨5, by decide⟩, .len] (by decide)
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩
      ⟨by decide, fun s₁ a hs => by
        obtain ⟨rfl, _⟩ := Prod.ext_iff.mp ((bufSpec.step_iff_stepFn _ _ s₁ a).mp hs)
        exact ⟨by decide, fun _ _ _ => trivial⟩⟩
  obtain ⟨_, hs_eq, htr_eq⟩ := (bufSpec.validTranscript_iff_run 0 tr s_fin).mp htr
  rw [hops] at hs_eq htr_eq
  rw [htr_eq] at hbound
  simp only [reduceStateTransitionGrow, DSSim.liftDet, reduceGrowDSSim, reduceDSSim, dilation,
    clearCost, bufSpec, StateTransitionSpec.canonicalTranscript, StateTransitionSpec.stepFn,
    StateTransitionSpec.totalCostTranscript, bufStep] at hbound
  have hfr : st_fin.frontier = 3 := by
    have hge := hzp.1
    simp only [bufSpec, StateTransitionSpec.run, StateTransitionSpec.stepFn, bufStep] at hs_eq
    dsimp only [reduceGrowDSSim, reduceDSSim, dropBank] at hf
    omega
  exact ⟨rfl, fin₀, tr, s_fin, st_fin, t_prog, hinit, hsteps, hfr, by omega⟩

example :
    let C' := reduceRandStateTransition exactAdditiveSimStandard arity_le_two_standard
      le_rfl coinImpl
    C'.initFrontier = 3 ∧
      ∃ (ν₀ : PMF (Fin 2 × AddressSpaceStore ThreeAddressSpacePort))
        (ν_final : PMF (CoupledState (Fin 2) Unit (AddressSpaceStore ThreeAddressSpacePort)))
        (T_prog C_ops : ℝ≥0∞),
        ExecProgramDist 8 (reduceDSCode exactAdditiveSimStandard coinCode).initProg
          ⟨0, .init C'.initStore⟩ C'.initPeakBound 32 (ν₀.map Prod.snd) ∧
        C'.ExecProgramSteps (reduceDSCode exactAdditiveSimStandard coinCode).opProg
          [(), ()] (ν₀.map (CoupledState.lift ())) ν_final T_prog C_ops ∧
        (∀ q ∈ ν_final.support,
          (q.data .state).frontier = 3 ∧ (q.data .state).mem 2 = q.seed.val) ∧
        T_prog ≤ C_ops + 2 := by
  intro C'
  have hf3 : Fits 8 (1 + 2) := by decide
  obtain ⟨ν₀, ν_final, T_prog, C_ops, hinit, _, hex, hfin, hamort⟩ :=
    C'.seq_toExecProgramDist [(), ()] hf3
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩
      ⟨hf3, fun _ _ _ => ⟨hf3, fun _ _ _ => trivial⟩⟩
  refine ⟨rfl, ν₀, ν_final, T_prog, C_ops, ?_, hex, fun q hq => ?_, ?_⟩
  · exact hinit.mono (by
      norm_num [C', reduceRandStateTransition, DSSim.liftRand, reduceDSSim, dilation, clearCost])
  · obtain ⟨hzp, _, _, hf, hm⟩ := hfin q hq
    have hge := hzp.1
    dsimp only [reduceDSSim, dropBank] at hf hm
    exact ⟨by omega, hm⟩
  · simpa [C', reduceRandStateTransition, DSSim.liftRand, reduceDSSim] using hamort

example :
    let C' := reduceRandStateTransitionGrow exactAdditiveSimExact arity_le_two_exact
      (by decide) latchImpl.toRandomized
    let P' := reduceDSCodeGrow exactAdditiveSimExact latchCode
    C'.initFrontier = 1 ∧
      ∃ (ν₀ : PMF (Unit × AddressSpaceStore ThreeAddressSpacePort))
        (ν_final : PMF (CoupledState Unit Unit (AddressSpaceStore ThreeAddressSpacePort)))
        (T_prog C_ops : ℝ≥0∞),
        ExecProgramDist 4 P'.initProg ⟨0, .init C'.initStore⟩ C'.initPeakBound 29
          (ν₀.map Prod.snd) ∧
        (⨆ t : ℕ, (evalRand 4 P'.initProg t ⟨0, .init C'.initStore⟩).toOuterMeasure
          (Outcome.haltedSet ThreeAddressSpacePort 2)) = 1 ∧
        (∀ t store, .halt store ∈ (evalRand 4 P'.initProg t ⟨0, .init C'.initStore⟩).support →
          HasZeroPrefix 3 (store .state) ∧ (store .state).mem 3 = 1) ∧
        C'.ExecProgramSteps P'.opProg [()] (ν₀.map (CoupledState.lift ())) ν_final T_prog C_ops ∧
        T_prog ≤ C_ops + 1 := by
  intro C' P'
  have hf4 : Fits 4 (1 + 3) := by decide
  obtain ⟨ν₀, ν_final, T_prog, C_ops, hinit, hinit_supp, hex, _, hamort⟩ :=
    C'.seq_toExecProgramDist [()] hf4 ⟨trivial, fun _ _ _ => trivial⟩
      ⟨hf4, fun _ _ _ => trivial⟩
  refine ⟨rfl, ν₀, ν_final, T_prog, C_ops,
    hinit.mono (by
      norm_num [C', reduceRandStateTransitionGrow, DSSim.liftRand, reduceGrowDSSim, reduceDSSim,
        StateTransitionImpl.toRandomized, dilation, clearCost, growZeroCost]),
    hinit.almostSurelyHalts, fun t store hmem => ?_, hex, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff ..).mp (hinit.mem_support_of_halted hmem)
    obtain ⟨hzp, _, _, _, hm⟩ := hinit_supp p hp
    exact ⟨hzp, hm⟩
  · have hpot : ∀ q : CoupledState C'.Seed pingSpec.State
        (AddressSpaceStore ThreeAddressSpacePort),
        (C'.potential q.seed (q.data .state) : ℝ≥0∞) = ((9 : ℕ) : ℝ≥0∞) := fun _ => rfl
    simp_rw [hpot] at hamort
    rw [ENNReal.tsum_mul_right, ν_final.tsum_coe, one_mul,
      show (C'.initPotential : ℝ≥0∞) = ((9 : ℕ) : ℝ≥0∞) from rfl,
      List.length_singleton, Nat.cast_one, add_assoc, add_comm ((9 : ℕ) : ℝ≥0∞)] at hamort
    exact (ENNReal.add_le_add_iff_right (ENNReal.natCast_ne_top 9)).mp hamort

example :
    let S := bufSpec.toObliviousSequenceSpec 0
    let C' := reduceObliviousSequence exactAdditiveSimExact arity_le_two_exact le_rfl bufObliv
    let P' := reduceDSCode exactAdditiveSimExact bufCode
    C'.initFrontier = 2 ∧
      ∃ (ν₀ : PMF (LatentState C'.Latent (AddressSpaceStore ThreeAddressSpacePort)))
        (ν_final : PMF (SeqOutcome C'.Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)))
        (T_prog : ℝ≥0∞),
        ExecProgramDist 8 P'.initProg ⟨0, .init C'.initStore⟩ C'.initPeakBound 5
          (ν₀.map LatentState.data) ∧
        S.Contract [.push ⟨5, by decide⟩, .len] (ν_final.map SeqOutcome.transcript) ∧
        Randomized.ExecProgramSteps S C'.Latent 8 8 8 C'.spaceBound C'.peakSpaceBound
          C'.encodeOp C'.outLen C'.decodeOp P'.opProg [] [.push ⟨5, by decide⟩, .len]
          (ν₀.map SeqOutcome.ofLatentState) ν_final T_prog ∧
        (∀ t ∈ ν_final.support, (t.data .state).frontier ≤ 4) ∧
        T_prog ≤ 118 := by
  intro S C' P'
  obtain ⟨ν₀, ν_final, T_prog, hinit, hex, hfin, hcon, hcost⟩ :=
    C'.seq_toExecProgramDist [.push ⟨5, by decide⟩, .len] (by decide)
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩
      ⟨by decide, by decide, trivial⟩
  refine ⟨rfl, ν₀, ν_final, T_prog, ?_, hcon, hex, fun t ht => (hfin t ht).2.2, ?_⟩
  · exact hinit.mono (by
      norm_num [C', reduceObliviousSequence, DSSim.liftObliv, reduceDSSim, bufObliv,
        StateTransitionImpl.toRandomized, Randomized.StateTransitionImpl.toObliviousSequenceImpl,
        dilation, clearCost])
  · simp only [C', reduceObliviousSequence, DSSim.liftObliv, reduceDSSim, bufObliv,
      StateTransitionImpl.toRandomized, Randomized.StateTransitionImpl.toObliviousSequenceImpl,
      Randomized.ObliviousSequenceImpl.totalCharge, dilation, clearCost, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hcost
    norm_num at hcost
    exact hcost

example :
    let S := bufSpec.toObliviousSequenceSpec 0
    let C' := reduceObliviousSequenceGrow exactAdditiveSimExact arity_le_two_exact le_rfl bufObliv
    let P' := reduceDSCodeGrow exactAdditiveSimExact bufCode
    C'.initFrontier = 0 ∧
      ∃ (ν₀ : PMF (LatentState C'.Latent (AddressSpaceStore ThreeAddressSpacePort)))
        (ν_final : PMF (SeqOutcome C'.Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)))
        (T_prog : ℝ≥0∞),
        ExecProgramDist 8 P'.initProg ⟨0, .init C'.initStore⟩ C'.initPeakBound 8
          (ν₀.map LatentState.data) ∧
        (⨆ t : ℕ, (evalRand 8 P'.initProg t ⟨0, .init C'.initStore⟩).toOuterMeasure
          (Outcome.haltedSet ThreeAddressSpacePort 2)) = 1 ∧
        Randomized.ExecProgramSteps S C'.Latent 8 8 8 C'.spaceBound C'.peakSpaceBound
          C'.encodeOp C'.outLen C'.decodeOp P'.opProg [] [.push ⟨5, by decide⟩, .len]
          (ν₀.map SeqOutcome.ofLatentState) ν_final T_prog ∧
        S.Contract [.push ⟨5, by decide⟩, .len] (ν_final.map SeqOutcome.transcript) ∧
        T_prog ≤ 118 := by
  intro S C' P'
  obtain ⟨ν₀, ν_final, T_prog, hinit, hex, _, hcon, hcost⟩ :=
    C'.seq_toExecProgramDist [.push ⟨5, by decide⟩, .len] (by decide)
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩
      ⟨by decide, by decide, trivial⟩
  refine ⟨rfl, ν₀, ν_final, T_prog, ?_, hinit.almostSurelyHalts, hex, hcon, ?_⟩
  · exact hinit.mono (by
      norm_num [C', reduceObliviousSequenceGrow, DSSim.liftObliv, reduceGrowDSSim, reduceDSSim,
        bufObliv, StateTransitionImpl.toRandomized,
        Randomized.StateTransitionImpl.toObliviousSequenceImpl, dilation, clearCost, growZeroCost])
  · simp only [C', reduceObliviousSequenceGrow, DSSim.liftObliv, reduceGrowDSSim, reduceDSSim,
      bufObliv, StateTransitionImpl.toRandomized,
      Randomized.StateTransitionImpl.toObliviousSequenceImpl,
      Randomized.ObliviousSequenceImpl.totalCharge, dilation, clearCost, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hcost
    norm_num at hcost
    exact hcost

example :
    let P₀ : DSCode .full .exact 0 := ⟨.skip, .skip⟩
    let D₀ : StateTransitionSpec := StateTransitionSpec.ofFn fun (_ : Unit) (_ : Unit) => ((), ())
    let C₀ : StateTransitionImpl P₀ D₀ 0 0 () :=
      StateTransitionImpl.ofFn (spaceBound := fun _ => 0) (peakSpaceBound := fun _ _ => 0)
        (initTime := 0) (charge := fun _ _ => 0)
        (rep := fun _ st => st.Bounded ∧ st.width = 0 ∧ st.frontier = 0)
        (initInput := .empty 0) (encodeOp := fun _ => .empty 0) (outLen := fun _ => 0)
        (decodeOp := fun _ _ => some ()) (initInput_bounded := AddressSpace.bounded_empty 0)
        (encodeOp_bounded := fun _ _ => AddressSpace.bounded_empty 0)
        (bounded := fun ⟨hb, hw, _⟩ => ⟨hb, hw⟩) (frontier_le := fun ⟨_, _, hf⟩ => hf.le)
        (init_exec := fun _ => ⟨_, .halt rfl ⟨rfl, fun p => by cases p <;> exact le_rfl⟩,
          ⟨bounded_zeroAddressSpace 0 0, rfl, rfl⟩, le_rfl⟩)
        (step_exec := fun _ ⟨hb, hw, hf⟩ _ _ => ⟨_, 0, .halt rfl ⟨rfl, fun p => by
            cases p <;> simp [Data.init, callStore, threeAddressSpaceStore, packDSStore,
              zeroAddressSpace, AddressSpace.empty, threeAddressSpacePeak, hf]⟩,
          rfl, ⟨hb, hw, hf⟩, le_rfl⟩)
    let C' := reduceStateTransitionGrow exactAdditiveSimExact arity_le_two_exact le_rfl C₀
    C'.initFrontier = 0 ∧ C'.initTime = 0 ∧ C'.charge () () = 0 ∧
      ∃ fin₀ tr s_fin st_fin t_prog,
        HaltsPeak 0 (reduceDSCodeGrow exactAdditiveSimExact P₀).initProg
          (.init C'.initStore)
          (fun store peak => store = fin₀ ∧ ∀ p, peak p ≤ C'.initPeakBound p) 1 ∧
        C'.ExecProgramSteps (reduceDSCodeGrow exactAdditiveSimExact P₀).opProg
          () (fin₀ .state) [()] tr s_fin st_fin t_prog ∧
        t_prog ≤ 1 := by
  intro P₀ D₀ C₀ C'
  obtain ⟨fin₀, tr, s_fin, st_fin, t_prog, hinit, _, hsteps, hops, htr, _, hbound⟩ :=
    C'.seq_program_amortized [()] (fits_zero 0) ⟨trivial, fun _ _ _ => trivial⟩
      ⟨fits_zero 0, fun _ _ _ => trivial⟩
  obtain ⟨_, _, htr_eq⟩ := (D₀.validTranscript_iff_run () tr s_fin).mp htr
  rw [hops] at htr_eq
  rw [htr_eq] at hbound
  simp only [C', C₀, D₀, reduceStateTransitionGrow, DSSim.liftDet, reduceGrowDSSim, reduceDSSim,
    dilation, clearCost, StateTransitionSpec.canonicalTranscript,
    StateTransitionSpec.totalCostTranscript] at hbound
  exact ⟨rfl, rfl, rfl, fin₀, tr, s_fin, st_fin, t_prog, hinit, hsteps, by omega⟩

-- `r = 0` boundary: `growZeroPrefix` executes unconditionally on a nonzero, non-fitting bank.
example :
    let st : AddressSpaceStore ThreeAddressSpacePort :=
      callStore (AddressSpace.ofList 4 [7, 9]) (.empty 0) 0 0
    (growZeroPrefix (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
      .state rfl 0).size = 0 ∧
    (growZeroPrefix (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
      .state rfl 3).size = 4 ∧
    CodeExecPeak (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact) 0
      (growZeroPrefix .state rfl 0) (.init st)
      (fun u pk => u = emb .state (Data.init (r := 0) st) ∧
        pk = shiftPeak 0 .state (fun t => (st t).frontier)) 0 ∧
    CodeExecPeak (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact) 0
      (growZeroPrefix .state rfl 0) (.init (callStore (zeroAddressSpace 4 2) (.empty 0) 0 0))
      (fun u pk => u = .init (callStore (zeroAddressSpace 4 2) (.empty 0) 0 0) ∧
        ∀ p, pk p ≤ (callStore (zeroAddressSpace 4 2) (.empty 0) 0 0 p).frontier) 0 :=
  ⟨growZeroPrefix_size (σ := ThreeAddressSpaceSig (.readWrite .full))
      ThreeAddressSpacePort.state rfl 0,
    growZeroPrefix_size (σ := ThreeAddressSpaceSig (.readWrite .full))
      ThreeAddressSpacePort.state rfl 3,
    growZeroPrefix_init_execPeak (σ := ThreeAddressSpaceSig (.readWrite .full)) (r := 0)
      ThreeAddressSpacePort.state rfl (fun h => absurd h (Nat.lt_irrefl 0))
      (fun h => absurd h (Nat.lt_irrefl 0)),
    growZeroPrefix_callStore_execPeak (r := 0) (.empty 0) (fun h => absurd h (Nat.lt_irrefl 0))⟩

end RegisterReduce

end CslibFrontierTests.DataStructure.WordRAMAddressSpace
