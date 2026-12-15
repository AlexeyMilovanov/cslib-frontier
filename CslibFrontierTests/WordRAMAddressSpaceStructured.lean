/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.AddressSpace.DataStructure
import CslibFrontier.Computability.WordRAM.AddressSpace.LiftRand
import CslibFrontier.Computability.WordRAM.AddressSpace.MapPort
import CslibFrontier.Computability.WordRAM.AddressSpace.RandomizedRename
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic

/-! Boundary and integration witnesses for `Cslib.WordRAM.AddressSpace.Structured`,
`Cslib.WordRAM.AddressSpace.Randomized`, `Cslib.WordRAM.AddressSpace.Rename`,
`Cslib.WordRAM.AddressSpace.ClockedDist`, `Cslib.WordRAM.AddressSpace.CodeDist`,
`Cslib.WordRAM.AddressSpace.MapPort`, `Cslib.WordRAM.AddressSpace.Lift`,
`Cslib.WordRAM.AddressSpace.LiftRand`, and `Cslib.WordRAM.AddressSpace.RandomizedRename`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMAddressSpaceStructured

open Cslib (ProbComp)
open Cslib.WordRAM (Basis Fits AddressSpaceSig AddressSpaceStore AddressSpace fits_one)
open Cslib.WordRAM.AddressSpace

private inductive CopyPort where
  | inp
  | buf
  deriving DecidableEq

private def copySig : AddressSpaceSig CopyPort
  | .inp => .readOnly
  | .buf => .readWrite .full

private def addOp : Basis.additive.Op :=
  ⟨.bin .add, by decide⟩

private def copyBody : Code copySig .additive 5 :=
  .seq (.op (.grow 3 .buf rfl)) <|
  .seq (.op (.load 2 .inp 0)) <|
  .seq (.op (.store .buf rfl 3 2)) <|
  .op (.alu addOp 0 ![0, 4])

private def copyGrowCode : Code copySig .additive 5 :=
  .seq (.op (.addressSpaceLen 1 .inp)) <|
  .seq (.op (.const 4 1)) <|
  .loop (.lt 0 1) copyBody

private def copySpec : ProblemSpec copySig where
  pre s := (s .inp).width = 1 ∧ (s .buf).frontier = 0 ∧ 1 ≤ (s .buf).width
  post s fin :=
    (fin .buf).frontier = (s .inp).frontier ∧
      ∀ j < (s .inp).frontier, (fin .buf).read? j = (s .inp).read? j

private def copyAllowed (w : ℕ) (s : AddressSpaceStore CopyPort) : Prop :=
  (s .buf).width ≤ w ∧ Fits w ((s .inp).frontier + 1)

private def copyInv (s : AddressSpaceStore CopyPort) (x : Data CopyPort 5) : Prop :=
  let n := (s .inp).frontier
  ∃ i b g, i ≤ n ∧ x.regs = ![i, n, b, g, 1] ∧
    x.addressSpaces .inp = s .inp ∧ (x.addressSpaces .buf).width = (s .buf).width ∧
    (x.addressSpaces .buf).frontier = i ∧
    ∀ j < i, (x.addressSpaces .buf).read? j = (s .inp).read? j

private theorem copyGrow_body {w : ℕ} {s : AddressSpaceStore CopyPort} {x : Data CopyPort 5}
    (ha : copyAllowed w s) (hb : s.Bounded) (hpre : copySpec.pre s)
    (hinv : copyInv s x) (hlt : x.regs 0 < x.regs 1) :
    CodeExecPeak w copyBody x
      (fun y peak => copyInv s y ∧ (s .inp).frontier - y.regs 0 < (s .inp).frontier - x.regs 0 ∧
        ∀ t, peak t ≤ (s .inp).frontier) 4 := by
  obtain ⟨hwBuf, hnSucc⟩ := ha
  obtain ⟨hinpW, -, hbufW1⟩ := hpre
  obtain ⟨i, b, g, hi, hregs, hinp, hbw, hbf, hcopy⟩ := hinv
  set n := (s .inp).frontier
  have hilt : i < n := by simpa [hregs] using hlt
  have hbit : (s .inp).mem i < 2 := by simpa [Fits, hinpW] using (hb .inp).1 i hilt
  have hbitBuf : Fits (s .buf).width ((s .inp).mem i) :=
    lt_of_lt_of_le hbit (by simpa using Nat.pow_le_pow_right Nat.two_pos hbufW1)
  have hread : (s .inp).read? i = some ((s .inp).mem i) :=
    AddressSpace.read?_eq_some.mpr ⟨hilt, rfl⟩
  let t1 : AddressSpace :=
    ⟨(x.addressSpaces .buf).width, (x.addressSpaces .buf).frontier + 1,
      Function.update (x.addressSpaces .buf).mem (x.addressSpaces .buf).frontier 0⟩
  let y1 : Data CopyPort 5 := (x.setAddressSpace .buf t1).set 3 (x.addressSpaces .buf).frontier
  have hfit1 : Fits w ((x.addressSpaces .buf).frontier + 1) := by
    simpa [hbf] using hnSucc.of_le (by omega)
  refine .seq (n₂ := 3)
    (mid := fun y peak => y = y1 ∧ peak = fun t => (y1.addressSpaces t).frontier)
    (.op (y := y1) (by simp [Op.eval, y1, t1, hfit1, AddressSpace.push?,
        Cslib.WordRAM.fits_zero])
      ⟨rfl, funext fun t => by cases t <;> simp [y1, t1, Data.set, Data.setAddressSpace]⟩)
    fun _ _ ⟨hEq, hpk1⟩ => ?_
  subst hEq
  subst hpk1
  let y2 : Data CopyPort 5 := y1.set 2 ((s .inp).mem i)
  let t2 : AddressSpace :=
    ⟨(x.addressSpaces .buf).width, (x.addressSpaces .buf).frontier + 1,
      Function.update
        (Function.update (x.addressSpaces .buf).mem (x.addressSpaces .buf).frontier 0) i
        ((s .inp).mem i)⟩
  let y3 : Data CopyPort 5 := y2.setAddressSpace .buf t2
  let y4 : Data CopyPort 5 := y3.set 0 (i + 1)
  refine .seq (n₂ := 2)
    (mid := fun y peak => y = y2 ∧ peak = fun t => (y1.addressSpaces t).frontier)
    (.op (y := y2) (by simp [Op.eval, y2, y1, t1, Data.set, Data.setAddressSpace, hregs, hinp,
      hread, Data.put, hbitBuf.mono hwBuf]) ⟨rfl, funext fun _ => max_self _⟩)
    fun _ _ ⟨hEq, hpk2⟩ => ?_
  subst hEq
  subst hpk2
  refine .seq (n₂ := 1)
    (mid := fun y peak => y = y3 ∧ peak = fun t => (y2.addressSpaces t).frontier)
    (.op (y := y3) (by simp [Op.eval, y2, y1, t1, y3, t2, Data.set, Data.setAddressSpace, hregs,
      hbf, hbw, AddressSpace.write?, hbitBuf])
      ⟨rfl, funext fun t => by cases t <;> simp [y3, y2, y1, t1, t2, Data.set,
        Data.setAddressSpace]⟩)
    fun _ _ ⟨hEq, hpk3⟩ => ?_
  subst hEq
  subst hpk3
  have hdec : n - y4.regs 0 < n - x.regs 0 := by
    simp only [y4, Data.set, Function.update_self, hregs, Matrix.cons_val_zero]
    omega
  have hiFit : Fits w (i + 1) := hnSucc.of_le (by omega)
  refine .op (y := y4) (by simp [Op.eval, addOp, Basis.additive, Basis.restrict,
    Cslib.WordRAM.StandardOp.eval, y2, y1, y3, y4, Data.set, Data.setAddressSpace, hregs, Data.put,
    hiFit]) ⟨?_, hdec, fun t => ?_⟩
  · refine ⟨i + 1, (s .inp).mem i, i, hilt, ?_,
      by simp [y4, y3, y2, y1, Data.set, Data.setAddressSpace, hinp],
      by simp [y4, y3, t2, Data.set, Data.setAddressSpace, hbw],
      by simp [y4, y3, t2, Data.set, Data.setAddressSpace, hbf], fun j hj => ?_⟩
    · ext k
      fin_cases k <;> simp [y4, y3, y2, y1, Data.set, Data.setAddressSpace, hregs, hbf, n]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hltj | rfl
      · simpa [y4, y3, t2, Data.set, Data.setAddressSpace, AddressSpace.read?, hbf, hltj,
          Nat.le_of_lt hltj, Nat.ne_of_lt hltj] using hcopy j hltj
      · simp [y4, y3, t2, Data.set, Data.setAddressSpace, AddressSpace.read?, hbf, hilt, n]
  · cases t <;> simp [y1, t1, y2, y3, y4, t2, Data.set, Data.setAddressSpace, hinp, hbf] <;> omega

private theorem copyGrow_halts_peak {w : ℕ} {s : AddressSpaceStore CopyPort}
    (ha : copyAllowed w s) (hb : s.Bounded) (hpre : copySpec.pre s) :
    HaltsPeak w copyGrowCode.program (.init s)
      (fun fin peak => copySpec.post s fin ∧ peak .buf = (s .inp).frontier)
      (6 * (s .inp).frontier + 5) := by
  have ⟨hwBuf, hnSucc⟩ := ha
  have ⟨_, hbuf0, hbufW1⟩ := hpre
  set n := (s .inp).frontier
  have hn : Fits w n := hnSucc.of_le (Nat.le_succ n)
  have h1 : Fits w 1 := fits_one (by omega)
  let x1 : Data CopyPort 5 := (Data.init s).set 1 n
  let x2 : Data CopyPort 5 := x1.set 4 1
  have hloop : CodeExecPeak w (.loop (.lt 0 1) copyBody) x2
      (fun y peak => copyInv s y ∧ ¬y.regs 0 < y.regs 1 ∧ ∀ t, peak t ≤ n) (n * (4 + 2) + 2) := by
    have hμ0 : n - x2.regs 0 = n := by simp [x2, x1, Data.set, Data.init]
    rw [← hμ0]
    refine CodeExecPeak.loop_invariant (copyInv s) (fun _ => n) (fun x => n - x.regs 0) ?_
      (fun _ => copyGrow_body ha hb hpre) ?_
    · rintro _ t
      cases t <;> simp [x2, x1, Data.set, Data.init, hbuf0, n]
    · refine ⟨0, 0, 0, Nat.zero_le _, ?_, rfl, rfl, hbuf0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      ext k
      match k with
      | 0 | 1 | 2 | 3 | 4 => simp [x2, x1, Data.set, Data.init, n]
  have hcode : CodeExecPeak w copyGrowCode (.init s)
      (fun y peak => copySpec.post s y.addressSpaces ∧ peak .buf ≤ n) (6 * n + 4) := by
    refine .mono (b₁ := 1 + (1 + (n * (4 + 2) + 2))) ?_ (fun _ _ h => h) (by omega)
    refine .seq (mid := fun y peak => y = x1 ∧ peak = fun t => (s t).frontier)
      (.op (y := x1) (by simp [Op.eval, x1, Data.init, Data.put, hn, n])
        ⟨rfl, funext fun _ => max_self _⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine .seq (mid := fun y peak => y = x2 ∧ peak = fun t => (s t).frontier)
      (.op (y := x2) (by simp [Op.eval, x1, x2, Data.put, h1])
        ⟨rfl, funext fun _ => max_self _⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine hloop.mono (fun y peak ⟨hinv, hnl, hp⟩ => ?_) le_rfl
    obtain ⟨i, _, _, hi, hregs, _, _, hbf, hcopy⟩ := hinv
    have hieq : i = n := by
      simp [hregs] at hnl
      omega
    exact ⟨⟨hbf.trans hieq, fun j hj => hcopy j (hieq ▸ hj)⟩,
      Nat.max_le.mpr ⟨by simp [hbuf0], Nat.max_le.mpr ⟨by simp [hbuf0], hp .buf⟩⟩⟩
  refine hcode.program_halts.le_peak.mono ?_ le_rfl
  rintro fin peak ⟨⟨y, rfl, hpost, hple⟩, hge⟩
  exact ⟨hpost, le_antisymm hple (by simpa [hpost.1] using (hge .buf).2)⟩

private theorem copyGrow_uniform :
    UniformSolves .additive 5 copyAllowed copySpec (fun _ s => 6 * (s .inp).frontier + 5) :=
  ⟨fun s _ _ => ⟨max (s .buf).width ((s .inp).frontier + 1), le_max_left _ _,
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right Nat.two_pos (le_max_right _ _))⟩,
    copyGrowCode.program,
    fun _ _ ha hb hpre => (copyGrow_halts_peak ha hb hpre).mono (fun _ _ h => h.1) le_rfl⟩

example :
    UniformSolves .standard 5 copyAllowed copySpec (fun _ s => 6 * (s .inp).frontier + 5) :=
  copyGrow_uniform.mapSimulates (.ofHom Basis.additiveHomStandard)

example (w : ℕ) (n : ℕ) (hw : Fits w (n + 1)) :
    copyGrowCode.program.SolvesRandAt w
      ⟨fun s => copySpec.pre s ∧ (s .buf).width = 1 ∧ (s .inp).frontier = n, copySpec.post⟩
      (fun _ => ((6 * n + 5 : ℕ) : ENNReal)) :=
  Program.SolvesAt.toSolvesRandAt fun s hb ⟨hpre, hbw, hnf⟩ => by
    subst hnf
    have hw1 : 1 ≤ w := Nat.pos_of_ne_zero fun h0 => by simp [Fits, h0] at hw
    exact (copyGrow_halts_peak ⟨hbw ▸ hw1, hw⟩ hb hpre).mono (fun _ _ h => h.1) le_rfl

private def bitSig : AddressSpaceSig Unit :=
  fun _ => .readWrite .fixed

private def coinProg : Program bitSig .standard 3 :=
  [ .op (.const 0 1)
  , .rand 1 0
  , .op (.store () rfl 2 1)
  , .halt
  ]

private def bitStore (b : ℕ) : AddressSpaceStore Unit :=
  fun _ => ⟨1, 1, Function.update (AddressSpace.ofList 1 [0]).mem 0 b⟩

private def coinSpec : ProblemSpec bitSig where
  pre s := s = fun _ => AddressSpace.ofList 1 [0]
  post _ fin := (fin ()).read? 0 = some 0 ∨ (fin ()).read? 0 = some 1

private theorem runRand_coin :
    runRand 1 coinProg 4 (.next (.init (fun _ => AddressSpace.ofList 1 [0]))) = (do
      let k ← ProbComp.unifFin 1
      pure (.halt (bitStore k.val))) := by
  have hstep : ∀ k : Fin 2,
      (AddressSpace.ofList 1 [0]).write? 0 k.val = some (bitStore k.val ()) := fun k =>
    AddressSpace.write?_eq_some.mpr ⟨by decide, k.isLt, rfl⟩
  let d1 : Data Unit 3 := (Data.init (fun _ => AddressSpace.ofList 1 [0])).set 0 1
  have h0 : stepRand 1 coinProg (.next (.init (fun _ => AddressSpace.ofList 1 [0]))) =
      pure (.next ⟨1, d1⟩) := by
    simp [stepRand, coinProg, step, Op.eval, State.init, Data.init, Data.put, Fits, d1]
  have h1 : stepRand 1 coinProg (.next ⟨1, d1⟩) = (do
        let k ← ProbComp.unifFin 1
        pure (.next ⟨2, d1.set 1 k.val⟩)) := by
    simp only [stepRand, coinProg, List.getElem?_cons_succ, List.getElem?_cons_zero, d1, Data.set,
      Fits, Nat.pow_one, Nat.lt_add_one, ↓reduceIte, Function.update_self]
    rfl
  rw [runRand, h0, pure_bind, runRand, h1, bind_assoc]
  congr 1
  funext k
  have hne0 : (2 : Fin 3) ≠ 0 := by decide
  have hne1 : (2 : Fin 3) ≠ 1 := by decide
  let d3 : Data Unit 3 := (d1.set 1 k.val).setAddressSpace () (bitStore k.val ())
  have h2 : stepRand 1 coinProg (.next ⟨2, d1.set 1 k.val⟩) =
      pure (.next ⟨3, d3⟩) := by
    simp [stepRand, coinProg, step, Op.eval, d1, d3, Data.init, Data.set, hne0, hne1, hstep k]
  have hstore : d3.addressSpaces = bitStore k.val := by
    funext u
    cases u
    rfl
  have hpc3 : coinProg[3]? = some .halt := rfl
  have h3 : stepRand 1 coinProg (.next ⟨3, d3⟩) = pure (.halt (bitStore k.val)) := by
    rw [stepRand, hpc3]
    simp only [step, hpc3, hstore]
  rw [pure_bind, runRand, h2, pure_bind, runRand, h3, pure_bind, runRand]

example :
    evalRand 1 coinProg 4 (.init (fun _ => AddressSpace.ofList 1 [0]))
      (.halt (bitStore 0)) = 2⁻¹ ∧
    evalRand 1 coinProg 4 (.init (fun _ => AddressSpace.ofList 1 [0]))
      (.halt (bitStore 1)) = 2⁻¹ := by
  have hne : bitStore 0 ≠ bitStore 1 := fun h => by
    have := congrArg (fun st : AddressSpaceStore Unit => (st ()).mem 0) h
    simp [bitStore] at this
  simp [evalRand, runRand_coin, ProbComp.eval_unifFin, Fin.sum_univ_two, hne, hne.symm]

example : coinProg.SolvesRandAt 1 coinSpec (fun _ => 4) :=
  Program.SolvesRandAt.of_haltedWithin fun s _ hpre cfg hcfg => by
    subst hpre
    rw [evalRand, runRand_coin, ProbComp.support_eval] at hcfg
    obtain ⟨k, -, hk⟩ := Cslib.OracleComp.mem_supportWith_bind_iff.mp hcfg
    cases Cslib.OracleComp.eq_of_mem_supportWith_pure hk
    refine ⟨bitStore k.val, rfl, ?_⟩
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl

example (w : ℕ) (s : AddressSpaceStore Unit) :
    stepRand w (B := .standard) (σ := bitSig) [.rand 0 1]
      (.next ⟨0, ⟨![0, 2 ^ w], s⟩⟩) = pure .fault ∧
    expectedTime w (B := .standard) (σ := bitSig) [.rand 0 1]
      ⟨0, ⟨![0, 2 ^ w], s⟩⟩ = ⊤ := by
  have hstep : stepRand w (B := .standard) (σ := bitSig) [.rand 0 1]
      (.next ⟨0, ⟨![0, 2 ^ w], s⟩⟩) = pure .fault := by
    simp [stepRand, Fits]
  refine ⟨hstep, expectedTime_eq_top_of_fault (t₀ := 1) ?_⟩
  simp [evalRand, runRand, stepRand, Fits]

example (w : ℕ) (s : AddressSpaceStore Unit) :
    Halts w (B := .standard) (σ := bitSig) (r := 1) [.halt, .rand 0 0] (.init s)
      (· = s) 1 :=
  runRand_eq_pure_halted_iff.mp
    ⟨s, rfl, by simp [runRand, stepRand, step, State.init, Data.init]⟩

example :
    UniformSolvesRand .additive 5 copyAllowed copySpec
      (fun _ s => ((6 * (s .inp).frontier + 5 : ℕ) : ENNReal)) :=
  let ⟨hadm, p, hp⟩ := copyGrow_uniform
  ⟨hadm, p, fun w => Program.SolvesAt.toSolvesRandAt fun s hb ⟨ha, hpre⟩ => hp w s ha hb hpre⟩

example :
    UniformSolvesRand (ι := ULift.{1} Unit) (σ := fun _ => .readOnly) .standard 2
      (fun w _ => 1 ≤ w) ⟨fun _ => True, fun s fin => fin = s⟩ (fun _ _ => 3) :=
  ⟨fun _ _ _ => ⟨1, le_rfl⟩, [.op (.const 0 1), .rand 1 0, .halt], fun w =>
    Program.SolvesRandAt.of_haltedWithin fun s _ ⟨hw, _⟩ cfg hcfg => by
      have hfit : Fits w 1 := fits_one (by omega)
      simp only [evalRand, runRand, stepRand, step, Op.eval, State.init, Data.init, Data.put,
        List.getElem?_cons_zero, List.getElem?_cons_succ, hfit, ↓reduceIte, pure_bind, Data.set,
        Function.update_self, ← PFunctor.FreeM.bind_eq_bind, PFunctor.FreeM.bind_assoc,
        PFunctor.FreeM.pure_bind, ProbComp.support_eval,
        Cslib.OracleComp.mem_supportWith_freeMBind_iff] at hcfg
      obtain ⟨_, -, hk⟩ := hcfg
      exact ⟨s, Cslib.OracleComp.eq_of_mem_supportWith_pure hk, rfl⟩⟩

example {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} :
    ¬ UniformSolvesRand .standard 0 (fun _ _ => False)
      (⟨fun _ => True, fun _ _ => True⟩ : ProblemSpec σ) (fun _ _ => 0) := by
  rintro ⟨hadm, -⟩
  have hb : AddressSpaceStore.Bounded (fun _ : ι => AddressSpace.empty 0) :=
    fun _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  obtain ⟨_, h⟩ := hadm _ hb trivial
  exact h

private def exactSubCode : Code bitSig .exact 2 :=
  .seq (.op (.const 0 3)) <|
  .seq (.op (.const 1 1)) <|
  .op (.alu (.bin .sub) 0 ![0, 1])

example (s : AddressSpaceStore Unit) :
    CodeExecPeak 4 (exactSubCode.mapSimulates Basis.Simulates.exactStandard) (.init s)
      (fun y _ => y.regs 0 = 2) 3 := by
  let x1 : Data Unit 2 := (Data.init s).set 0 3
  let x2 : Data Unit 2 := x1.set 1 1
  let x3 : Data Unit 2 := x2.set 0 2
  have hex : CodeExecPeak 4 exactSubCode (.init s) (fun y _ => y.regs 0 = 2) 3 := by
    refine .seq (n₂ := 2) (mid := fun y _ => y = x1)
      (.op (y := x1) (by simp [Op.eval, Data.init, x1, Data.put, Fits]) rfl) ?_
    rintro _ _ rfl
    refine .seq (n₂ := 1) (mid := fun y _ => y = x2)
      (.op (y := x2) (by simp [Op.eval, x1, x2, Data.put, Fits]) rfl) ?_
    rintro _ _ rfl
    exact .op (y := x3)
      (by simp [Op.eval, Cslib.WordRAM.StandardOp.evalExact, x1, x2, x3, Data.set, Data.put, Fits])
      (by simp [x3, Data.set])
  exact hex.mapSimulates Basis.Simulates.exactStandard

example : ¬ exactSubCode.ReadsWidth ∧ ¬ exactSubCode.program.ReadsWidth ∧
    ¬ (exactSubCode.mapSimulates Basis.Simulates.exactStandard).ReadsWidth ∧
    (Code.op (σ := bitSig) (B := .exact) (r := 1) (.alu .width 0 Fin.elim0)).ReadsWidth ∧
    ((Code.op (σ := bitSig) (B := .exact) (r := 1) (.alu .width 0 Fin.elim0)).assemble 0).ReadsWidth
      :=
  ⟨by decide, (Code.readsWidth_program _).not.mpr (by decide),
    fun h => absurd (Code.readsWidth_of_mapSimulates .exactStandard h) (by decide),
    by decide, (Code.readsWidth_assemble _ 0).mpr (by decide)⟩

private def exactRandULiftProg : Program (ι := ULift.{1} Unit) (fun _ => .readOnly) .exact 2 :=
  [ .op (.const 0 1)
  , .rand 1 0
  , .op (.alu (.bin .sub) 1 ![0, 1])
  , .halt
  ]

private theorem exactRandULift_solves (w : ℕ) (hw : 1 ≤ w) :
    exactRandULiftProg.SolvesRandAt w ⟨fun _ => True, fun s fin => fin = s⟩ (fun _ => 4) :=
  Program.SolvesRandAt.of_haltedWithin fun s _ _ cfg hcfg => by
    have hfit : Fits w 1 := fits_one (by omega)
    have hfit0 : Fits w 0 := Fits.of_le hfit (Nat.zero_le 1)
    simp only [evalRand, exactRandULiftProg, runRand, stepRand, step, State.init,
      List.getElem?_cons_zero, List.getElem?_cons_succ, hfit, ↓reduceIte, pure_bind,
      ← PFunctor.FreeM.bind_eq_bind, PFunctor.FreeM.bind_assoc, PFunctor.FreeM.pure_bind,
      ProbComp.support_eval, Cslib.OracleComp.mem_supportWith_freeMBind_iff, Op.eval, Data.init,
      Data.put, Data.set, Function.update_self] at hcfg
    obtain ⟨k, -, hk⟩ := hcfg
    fin_cases k <;>
      exact ⟨s, by simpa [Cslib.WordRAM.StandardOp.evalExact, hfit, hfit0, Data.set,
        Data.put] using hk, rfl⟩

example :
    (exactRandULiftProg.mapSimulates Basis.Simulates.exactStandard).SolvesRandAt 1
      ⟨fun _ => True, fun s fin => fin = s⟩ (fun _ => 4) ∧
    UniformSolvesRand (ι := ULift.{1} Unit) (σ := fun _ => .readOnly) .standard 2
      (fun w _ => 1 ≤ w) ⟨fun _ => True, fun s fin => fin = s⟩ (fun _ _ => 4) := by
  have hunif : UniformSolvesRand (ι := ULift.{1} Unit) (σ := fun _ => .readOnly) .exact 2
      (fun w _ => 1 ≤ w) ⟨fun _ => True, fun s fin => fin = s⟩ (fun _ _ => 4) :=
    ⟨fun _ _ _ => ⟨1, le_rfl⟩, exactRandULiftProg, fun w s hb ⟨hw, _⟩ =>
      exactRandULift_solves w hw s hb trivial⟩
  exact ⟨(exactRandULift_solves 1 le_rfl).mapSimulates .exactStandard,
    hunif.mapSimulates .exactStandard⟩

example (s : AddressSpaceStore (ULift.{1} Unit)) (hb : s.Bounded) :
    expectedTime 1 exactRandULiftProg (.init s) =
      ∑' t : ℕ,
        (evalRand 1 exactRandULiftProg t (.init s)).toOuterMeasure
          {cfg | ∃ u, cfg = .next u} :=
  ((exactRandULift_solves 1 le_rfl).faultFree hb trivial).expectedTime_eq_tsum_next

namespace Rename

private def fullSig (ι : Type*) : AddressSpaceSig ι :=
  fun _ => .readWrite .full

private def emb : Fin 2 → Fin 4 :=
  ![1, 3]

private theorem emb_inj : Function.Injective emb := by
  decide

private def growAndTag {ι : Type*} (t : ι) : Code (fullSig ι) .standard 2 :=
  .seq (.op (.grow 1 t rfl)) (.op (.const 0 5))

private def tagOnly {ι : Type*} : Code (fullSig ι) .standard 2 :=
  .op (.const 0 5)

example (s : AddressSpaceStore Unit) (hs : s.Bounded) :
    let x : Data Unit 4 := ⟨![7, 1, 11, 2], s⟩
    let u : Data Unit 2 := ⟨![5, 0], s⟩
    (u.extend emb x).comap emb = u ∧
    (u.extend emb x).regs 1 = 5 ∧
    (u.extend emb x).regs 0 = 7 ∧
    (u.extend emb x).regs 2 = 11 ∧
    (x.comap emb).Bounded 4 ∧
    (u.extend emb x).Bounded 4 := by
  intro x u
  have hx : x.Bounded 4 := ⟨fun i => by fin_cases i <;> simp [x, Fits], hs⟩
  have hu : u.Bounded 4 := ⟨fun i => by fin_cases i <;> simp [u, Fits], hs⟩
  exact ⟨Data.comap_extend emb_inj u x, Data.extend_regs_apply emb_inj u x 0,
    Data.extend_regs_of_notMem u x (by simp [emb]),
    Data.extend_regs_of_notMem u x (by simp [emb]),
    hx.comap emb, hu.extend fun j _ => hx.1 j⟩

example :
    ¬ ((growAndTag ()).rename emb).ReadsWidth ∧
    ¬ ((growAndTag ()).program.rename emb).ReadsWidth ∧
    ((Code.op (σ := fullSig Unit) (B := .standard) (r := 2) (.alu .width 0 Fin.elim0)).rename
      emb).ReadsWidth :=
  ⟨(Code.readsWidth_rename emb _).not.mpr (by decide),
    (Program.readsWidth_rename emb _).not.mpr ((Code.readsWidth_program _).not.mpr (by decide)),
    (Code.readsWidth_rename emb _).mpr (by decide)⟩

private theorem growAndTag_rename_spec {ι : Type*} [DecidableEq ι] (t : ι)
    (x : Data ι 4) (h0 : (x.addressSpaces t).frontier = 0)
    (hr0 : x.regs 0 = 7) (hr2 : x.regs 2 = 11) :
    CodeExecPeak 4 ((growAndTag t).rename emb) x
      (fun z peak => z.regs 1 = 5 ∧ z.regs 3 = 0 ∧ z.regs 0 = 7 ∧ z.regs 2 = 11 ∧ peak t = 1)
      2 := by
  have hbase : CodeExecPeak 4 (growAndTag t) (x.comap emb)
      (fun u peak => u.regs 0 = 5 ∧ u.regs 1 = 0 ∧ peak t = 1) 2 := by
    refine .seq (n₂ := 1)
      (mid := fun u peak => u.regs 1 = 0 ∧ peak t = 1 ∧ (u.addressSpaces t).frontier = 1)
      (.op (y := ((x.comap emb).setAddressSpace t
            ⟨(x.addressSpaces t).width, 1,
              Function.update (x.addressSpaces t).mem 0 0⟩).set 1 0)
        (by simp [Op.eval, Data.comap, h0, Fits, AddressSpace.push?])
        (by simp [Data.set, Data.setAddressSpace, Data.comap, h0]))
      fun u peak₁ ⟨hu1, hpk1, hfr1⟩ =>
        .op (y := u.set 0 5) (by simp [Op.eval, Data.put, Fits])
          ⟨by simp [Data.set], by simp [Data.set, hu1], by simp [Data.set, hpk1, hfr1]⟩
  refine (hbase.rename emb_inj).mono ?_ le_rfl
  rintro _ peak ⟨u, ⟨hu0, hu1, hpk⟩, rfl⟩
  exact ⟨(Data.extend_regs_apply emb_inj u x 0).trans hu0,
    (Data.extend_regs_apply emb_inj u x 1).trans hu1,
    (Data.extend_regs_of_notMem u x (by simp [emb])).trans hr0,
    (Data.extend_regs_of_notMem u x (by simp [emb])).trans hr2, hpk⟩

example (s : AddressSpaceStore (ULift.{1} Unit)) (h0 : (s (ULift.up ())).frontier = 0) :
    let x : Data (ULift.{1} Unit) 4 := ⟨![7, 0, 11, 0], s⟩
    CodeExecPeak 4 ((growAndTag (ULift.up ())).rename emb) x
      (fun z peak => z.regs 1 = 5 ∧ z.regs 3 = 0 ∧ z.regs 0 = 7 ∧ z.regs 2 = 11 ∧
        peak (ULift.up ()) = 1) 2 ∧
    CodeExecPeak 4 ((tagOnly (ι := ULift.{1} Unit)).rename emb) x
      (fun z peak => z = ((x.comap emb).set 0 5).extend emb x ∧
        peak = fun i => (s i).frontier) 1 ∧
    HaltsPeak 4 ((tagOnly (ι := ULift.{1} Unit)).program.rename emb) ⟨0, x⟩
      (fun fin peak => fin = s ∧ peak = fun i => (s i).frontier) 2 := by
  intro x
  have htag : CodeExecPeak 4 (tagOnly (ι := ULift.{1} Unit)) (x.comap emb)
      (fun u peak => u = (x.comap emb).set 0 5 ∧ peak = fun i => (s i).frontier) 1 :=
    .op (by simp [Op.eval, Data.put, Fits]) ⟨rfl, funext fun _ => max_self _⟩
  have hhalts : HaltsPeak 4 (tagOnly (ι := ULift.{1} Unit)).program ⟨0, x.comap emb⟩
      (fun fin peak => fin = s ∧ peak = fun i => (s i).frontier) 2 :=
    htag.program_halts.mono (fun _ _ ⟨_, hfin, hEq, hpk⟩ => ⟨hfin ▸ hEq ▸ rfl, hpk⟩) le_rfl
  exact ⟨growAndTag_rename_spec (ULift.up ()) x h0 rfl rfl,
    htag.rename_eq emb_inj, hhalts.rename emb_inj⟩

end Rename

namespace CodeDist

open scoped ENNReal
open Cslib.Probability.PMF (LoopStateInv loopExit)
open Cslib.WordRAM (Cond fits_zero)

private def rwSig (ι : Type*) : AddressSpaceSig ι := fun _ => .readWrite .fixed

/-- Sample a fair bit in register `0` until it becomes `1`, then write that bit to cell `0` of
address space `slot`. -/
private def setOneThenSample {ι : Type*} (slot : ι) : Code (rwSig ι) .exact 2 :=
  .seq (.op (.const 1 1)) <|
  .seq (.loop (.lt 0 1) (.rand 0 1)) <|
  .seq (.op (.const 1 0)) <|
  .op (.store slot rfl 1 0)

private noncomputable def flipBitPMF {ι : Type*} (x : Data ι 2) : PMF (Data ι 2) :=
  (ProbComp.unifFin 1).eval.map fun k => x.set 0 k.val

private theorem flipBitPMF_eq_one_ge_half {ι : Type*} {x : Data ι 2} (hx : x.regs 1 = 1) :
    (1 / 2 : ℝ≥0∞) ≤
      (flipBitPMF x).toOuterMeasure {y : Data ι 2 | ¬(Cond.lt 0 1).Holds ⟨y.regs, fun _ => 0⟩} := by
  classical
  have hx1 : x.set 0 1 ∈ {y : Data ι 2 | ¬(Cond.lt 0 1).Holds ⟨y.regs, fun _ => 0⟩} := by
    simp [Cond.Holds, Data.set, hx]
  have h1 : (1 / 2 : ℝ≥0∞) ≤ flipBitPMF x (x.set 0 1) := by
    rw [flipBitPMF, PMF.map_apply]
    refine le_trans ?_ (le_tsum (f := fun k : Fin 2 =>
      if x.set 0 1 = x.set 0 k.val then (ProbComp.unifFin 1).eval k else 0) 1)
    simp [ProbComp.eval_unifFin, Cslib.Probability.PMF.uniformOfFintype_apply, one_div]
  rw [PMF.toOuterMeasure_apply]
  exact h1.trans <| (Set.indicator_of_mem hx1 _).symm.trans_le <|
    le_tsum (f := Set.indicator _ (flipBitPMF x)) (x.set 0 1)

private theorem setOneThenSample_codeExecDist {ι : Type*} [DecidableEq ι] (slot : ι) {w : ℕ}
    (hw : 1 ≤ w) (initStores : AddressSpaceStore ι) (hfront : 1 ≤ (initStores slot).frontier)
    (hwidth : 1 ≤ (initStores slot).width) :
    let peakBound := fun t => (initStores t).frontier
    ∃ μ, CodeExecDist (σ := rwSig ι) (B := .exact) w (setOneThenSample slot)
        (.init initStores) peakBound 11 μ ∧
      ∀ z ∈ μ.support, (z.addressSpaces slot).read? 0 = some 1 := by
  intro peakBound
  have hfit1 : Fits w 1 := fits_one (by omega)
  let x₁ : Data ι 2 := (Data.init initStores).set 1 1
  let g : Data ι 2 → Prop := fun u => (Cond.lt 0 1).Holds ⟨u.regs, fun _ => 0⟩
  let I : Data ι 2 → Prop := fun u => u.regs 0 = 0 ∧ u.regs 1 = 1 ∧ u.addressSpaces = initStores
  let Q : Data ι 2 → Prop := fun u => u.regs 0 = 1 ∧ u.regs 1 = 1 ∧ u.addressSpaces = initStores
  have hx₁ : LoopStateInv g I Q x₁ :=
    Or.inl ⟨by simp [g, Cond.Holds, x₁, Data.set, Data.init], by simp [I, x₁, Data.set, Data.init]⟩
  have hinv : ∀ z, I z → g z → ∀ y ∈ (flipBitPMF z).support, LoopStateInv g I Q y := by
    rintro z ⟨_, hz1, hzs⟩ _ y hy
    obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    fin_cases k
    · exact Or.inl ⟨by simp [g, Cond.Holds, Data.set, hz1], by simp [I, Data.set, hz1, hzs]⟩
    · exact Or.inr ⟨by simp [g, Cond.Holds, Data.set, hz1], by simp [Q, Data.set, hz1, hzs]⟩
  have hstep1 : CodeExecDist (σ := rwSig ι) (B := .exact) w (.op (.const 1 1))
      (.init initStores) peakBound (1 : ℕ) (PMF.pure x₁) :=
    .of_codeExecPeak (.op (by simp [Op.eval, Data.put, hfit1, x₁]) ⟨rfl, fun _ => (max_self _).le⟩)
  have hloop : CodeExecDist (σ := rwSig ι) (B := .exact) w (.loop (.lt 0 1) (.rand 0 1))
      x₁ peakBound ((1 + 2) / (1 / 2 : ℝ≥0∞) + 2) (loopExit g flipBitPMF x₁) :=
    .loop_geometric I Q (by simp)
      (fun z ⟨_, hz1, hzs⟩ _ => by
        have hmap (n : ℕ) (hn : n = 1) :
            ((ProbComp.unifFin n).eval.map fun k => z.set 0 k.val) = flipBitPMF z := by
          subst hn
          rfl
        exact (CodeExecDist.rand (w := w) (dst := 0) (src := 1) (x := z) (peakBound := peakBound)
          (fun t => by simp [hzs, peakBound])
          (show Fits w (z.regs 1) from hz1.symm ▸ hfit1)).congr_dist (hmap _ hz1) le_rfl)
      (fun _ _ _ => le_rfl) hinv (fun _ ⟨_, hz1, _⟩ _ => flipBitPMF_eq_one_ge_half hz1)
      (fun _ t => by simp [x₁, Data.set, Data.init, peakBound]) hx₁
  let bank' : AddressSpace :=
    ⟨(initStores slot).width, (initStores slot).frontier, Function.update (initStores slot).mem 0 1⟩
  have hw0 : (initStores slot).write? 0 1 = some bank' :=
    AddressSpace.write?_eq_some.mpr ⟨by omega, fits_one (by omega), rfl⟩
  have htail (z : Data ι 2) (hz : z ∈ (loopExit g flipBitPMF x₁).support) :
      CodeExecDist (σ := rwSig ι) (B := .exact) w
        (.seq (.op (.const 1 0)) (.op (.store slot rfl 1 0))) z peakBound ((1 : ℕ) + (1 : ℕ))
        (PMF.pure ((z.set 1 0).setAddressSpace slot bank')) := by
    obtain ⟨⟨_, hz0, _, hzs⟩, _⟩ := Cslib.Probability.PMF.mem_support_loopExit
      (by simp) hinv (fun _ ⟨_, hu1, _⟩ _ => flipBitPMF_eq_one_ge_half hu1) hx₁ hz
    exact CodeExecDist.seq_pure (y := z.set 1 0)
      (CodeExecDist.of_codeExecPeak (n := 1)
        (.op (by simp [Op.eval, Data.put, fits_zero w])
          ⟨rfl, fun t => by simp [Data.set, hzs, peakBound]⟩))
      (CodeExecDist.of_codeExecPeak (n := 1)
        (.op (by simp [Op.eval, Data.set, hz0, hzs, hw0])
          ⟨rfl, fun t => by
            by_cases ht : t = slot <;>
              simp [Data.set, Data.setAddressSpace, bank', ht, hzs, peakBound]⟩))
  have htime : ((1 : ℕ) : ℝ≥0∞) + (((1 + 2) / (1 / 2 : ℝ≥0∞) + 2) + ((1 : ℕ) + (1 : ℕ))) ≤ 11 := by
    rw [div_eq_mul_inv, one_div, inv_inv]
    norm_num
  refine ⟨_, (hstep1.seq_pure (hloop.seq_const htail fun _ _ => le_rfl)).mono htime, fun z hz => ?_⟩
  obtain ⟨_, _, hzu⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  cases (PMF.mem_support_pure_iff _ _).mp hzu
  simpa [Data.setAddressSpace] using AddressSpace.read?_write?_self hw0

private def writeOneSpec (ι : Type*) (slot : ι) : ProblemSpec (rwSig ι) where
  pre s := 1 ≤ (s slot).frontier ∧ 1 ≤ (s slot).width
  post _ fin := (fin slot).read? 0 = some 1

example {w : ℕ} (hw : 1 ≤ w) :
    ((setOneThenSample ()).mapSimulates Basis.Simulates.exactStandard).program.SolvesRandAt w
      (writeOneSpec Unit ()) (fun _ => 11 + 1) :=
  CodeExecDist.toSolvesRandAt fun s _ ⟨hf, hw'⟩ =>
    let ⟨μ, hμ, hpost⟩ := setOneThenSample_codeExecDist () hw s hf hw'
    ⟨fun t => (s t).frontier, μ, hμ.mapSimulates Basis.Simulates.exactStandard, hpost⟩

example {w : ℕ} (hw : 1 ≤ w) :
    let initStores : AddressSpaceStore (ULift.{1} Unit) := fun _ => AddressSpace.ofList 1 [0]
    ∃ μ, ExecProgramDist (σ := rwSig (ULift.{1} Unit)) (B := .exact) w
        (setOneThenSample (ULift.up ())).program (.init initStores) (fun _ => 1) 12 μ := by
  intro initStores
  obtain ⟨μ, hμ, _⟩ := setOneThenSample_codeExecDist (ULift.up ()) hw initStores
    (by simp [initStores, AddressSpace.ofList]) (by simp [initStores, AddressSpace.ofList])
  exact ⟨μ.map Data.addressSpaces,
    (hμ.toExecProgramDist.mono_peak (fun _ => by simp [initStores, AddressSpace.ofList])).mono
      (by norm_num)⟩

example :
    let s₀ : AddressSpaceStore (ULift.{1} Unit) := fun _ => AddressSpace.ofList 1 [0]
    let s₁ : AddressSpaceStore (ULift.{1} Unit) := fun _ => AddressSpace.ofList 1 [1]
    ¬ExecProgramDist (σ := rwSig (ULift.{1} Unit)) (B := .exact) (r := 1) 1 [.halt]
      (.init s₀) (fun _ => 1) 1 (PMF.pure s₁) := by
  intro s₀ s₁
  refine not_execProgramDist_halt (store := s₁) (by simp) fun heq => ?_
  have hcell := congrArg (fun st : AddressSpaceStore (ULift.{1} Unit) => (st (ULift.up ())).read? 0)
    heq
  simp [s₀, s₁, AddressSpace.read?, AddressSpace.ofList, Data.init, State.init] at hcell

end CodeDist

namespace MapPort

universe u v

private def portEmb : ULift.{u} Unit → ULift.{v} Bool :=
  fun _ => .up true

private theorem portEmb_inj : Function.Injective portEmb.{u, v} :=
  fun ⟨()⟩ ⟨()⟩ _ => rfl

private theorem not_mem_portEmb_false :
    ULift.up.{v} false ∉ Set.range portEmb.{u, v} :=
  fun ⟨_, h⟩ => Bool.noConfusion (congrArg ULift.down h)

private def srcSig : AddressSpaceSig (ULift.{u} Unit) :=
  fun _ => .readWrite .full

private def dstSig : AddressSpaceSig (ULift.{v} Bool)
  | .up true => .readWrite .full
  | .up false => .readOnly

private theorem sig_le (i : ULift.{u} Unit) : srcSig.{u} i ≤ dstSig.{v} (portEmb.{u, v} i) :=
  le_rfl

private def storeOp : Op srcSig.{u} .exact 2 :=
  .store (.up ()) rfl 0 1

private def randStoreCode : Code srcSig.{u} .exact 2 :=
  .seq (.rand 1 1) (.op storeOp.{u})

private def baseStore (untouched : AddressSpace) : AddressSpaceStore (ULift.{v} Bool)
  | .up true => AddressSpace.empty 4
  | .up false => untouched

private def initRegs (val : ℕ) : Fin 2 → ℕ :=
  Function.update (fun _ => 0) 1 val

private def initData : Data (ULift.{u} Unit) 2 :=
  ⟨initRegs 1, fun _ => AddressSpace.ofList 4 [0]⟩

private def afterStore (val : ℕ) : Data (ULift.{u} Unit) 2 :=
  ⟨initRegs val, fun _ => ⟨4, 1, Function.update (AddressSpace.ofList 4 [0]).mem 0 val⟩⟩

private theorem storeOp_eval (val : ℕ) (hv : Fits 4 val) :
    storeOp.{u}.eval 4 ⟨initRegs val, fun _ => AddressSpace.ofList 4 [0]⟩ =
      some (afterStore.{u} val) := by
  simp only [storeOp, Op.eval, Data.setAddressSpace, initRegs, AddressSpace.ofList,
    AddressSpace.write?, hv, afterStore, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_self, List.length_singleton, Nat.zero_lt_one, and_self, ↓reduceIte,
    Option.map_some, Option.some.injEq, Data.mk.injEq, true_and]
  funext ⟨()⟩
  simp only [Function.update_self]

example (untouched : AddressSpace) :
    (storeOp.{u}.mapPort portEmb.{u, v} sig_le.{u, v}).eval 4
        (initData.{u}.embedPort portEmb.{u, v} (baseStore.{v} untouched)) =
      some ((afterStore.{u} 1).embedPort portEmb.{u, v} (baseStore.{v} untouched)) ∧
    ((afterStore.{u} 1).embedPort portEmb.{u, v} (baseStore.{v} untouched)).addressSpaces
        (.up false) = untouched :=
  ⟨(Op.eval_mapPort portEmb.{u, v} portEmb_inj.{u, v} sig_le.{u, v} (baseStore.{v} untouched) 4
      storeOp.{u} initData.{u}).trans (congrArg (Option.map _) (storeOp_eval 1 (by decide))),
   Function.extend_apply' _ _ _ not_mem_portEmb_false.{u, v}⟩

example (untouched : AddressSpace) :
    CodeExecPeak 4 ((Code.op storeOp.{u}).mapPort portEmb.{u, v} sig_le.{u, v})
      (initData.{u}.embedPort portEmb.{u, v} (baseStore.{v} untouched))
      (fun y peak =>
        y.addressSpaces (.up false) = untouched ∧
        (y.addressSpaces (.up true)).read? 0 = some 1 ∧
        peak (.up true) = 1 ∧
        peak (.up false) = untouched.frontier) 1 := by
  have hsrc : CodeExecPeak 4 (.op storeOp.{u}) initData.{u}
      (fun y peak => y = afterStore.{u} 1 ∧ peak (.up ()) = 1) 1 :=
    .op (storeOp_eval 1 (by decide)) ⟨rfl, max_self _⟩
  refine (hsrc.mapPort portEmb.{u, v} portEmb_inj.{u, v} sig_le.{u, v}
    (baseStore.{v} untouched)).mono ?_ le_rfl
  rintro _ _ ⟨_, _, ⟨rfl, hpk⟩, rfl, rfl⟩
  refine ⟨Function.extend_apply' _ _ _ not_mem_portEmb_false.{u, v}, ?_, ?_,
    embedPeak_apply_notMem _ _ _ not_mem_portEmb_false.{u, v}⟩
  · rw [show ULift.up.{v} true = portEmb.{u, v} (.up ()) from rfl, Data.embedPort]
    dsimp only
    rw [portEmb_inj.extend_apply]
    simp [afterStore, AddressSpace.read?]
  · rw [show ULift.up.{v} true = portEmb.{u, v} (.up ()) from rfl,
      embedPeak_apply_self portEmb_inj]
    exact hpk

example (untouched : AddressSpace) :
    ¬(randStoreCode.{u}.mapPort portEmb.{u, v} sig_le.{u, v}).ReadsWidth ∧
    CodeExecDist 4 (randStoreCode.{u}.mapPort portEmb.{u, v} sig_le.{u, v})
      (initData.{u}.embedPort portEmb.{u, v} (baseStore.{v} untouched))
      (embedPeak portEmb.{u, v} (baseStore.{v} untouched) (fun _ => 1)) 2
      (((ProbComp.unifFin 1).eval.map fun k => afterStore.{u} k.val).map
        (Data.embedPort portEmb.{u, v} (baseStore.{v} untouched))) := by
  have hnrw : ¬(randStoreCode.{u}.mapPort portEmb.{u, v} sig_le.{u, v}).ReadsWidth := by
    rw [Code.readsWidth_mapPort]
    simp [randStoreCode, storeOp, Code.ReadsWidth, Atom.ReadsWidth, Op.ReadsWidth]
  have hr : CodeExecDist 4 (.rand (σ := srcSig.{u}) (B := .exact) (r := 2) 1 1)
      initData.{u} (fun _ => 1) 1
      ((ProbComp.unifFin 1).eval.map fun k => initData.{u}.set 1 k.val) :=
    .rand (fun _ => le_rfl) (by decide)
  have hstep : ∀ y ∈ ((ProbComp.unifFin 1).eval.map fun k => initData.{u}.set 1 k.val).support,
      CodeExecDist 4 (.op storeOp.{u}) y (fun _ => 1) 1 (PMF.pure (afterStore.{u} (y.regs 1))) := by
    intro y hy
    obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    have hk : Fits 4 k.val := Nat.lt_trans k.isLt (by decide)
    have hset : initData.{u}.set 1 k.val =
        ⟨initRegs k.val, fun _ => AddressSpace.ofList 4 [0]⟩ :=
      Data.ext (Function.update_idem ..) rfl
    have hreg : (initData.{u}.set 1 k.val).regs 1 = k.val := by simp [Data.set]
    exact (CodeExecDist.of_codeExecPeak (n := 1) (peakBound := fun _ => 1)
      (.op (hset ▸ storeOp_eval k.val hk)
        ⟨congrArg afterStore hreg.symm, fun _ => max_le le_rfl le_rfl⟩)).mono
      Nat.cast_one.le
  have hsrc : CodeExecDist 4 randStoreCode.{u} initData.{u} (fun _ => 1) 2
      ((ProbComp.unifFin 1).eval.map fun k => afterStore.{u} k.val) :=
    (hr.seq hstep).congr_dist (by
      rw [PMF.bind_map]
      exact congrArg ((ProbComp.unifFin 1).eval.bind ·) (funext fun k => by
        simp [initData, Data.set])) (by
      simp only [mul_one, PMF.tsum_coe, one_add_one_eq_two, le_rfl])
  exact ⟨hnrw, hsrc.mapPort portEmb.{u, v} portEmb_inj.{u, v} sig_le.{u, v}
    (baseStore.{v} untouched)⟩

end MapPort

section Lift

open scoped ENNReal Cslib.WordRAM
open Cslib.DataStructure
open Cslib.WordRAM (ExecBounded ExecCodeDistBounded ExecRandBounded)

private abbrev sig3 : AddressSpaceSig ThreeAddressSpacePort :=
  ThreeAddressSpaceSig (.readWrite .full) .fixed

example {w : ℕ} {x : Data ThreeAddressSpacePort 2}
    (hw : w ≤ (x.addressSpaces .state).width)
    (h1 : 1 ≤ (x.addressSpaces .state).frontier)
    (hregs : ∀ i, Fits w (x.regs i))
    (hm0 : Fits w ((x.addressSpaces .state).mem 0))
    (ha : x.regs 0 = 0) :
    CodeExecPeak (σ := sig3) (B := .exact) w
      (Code.ofCode ThreeAddressSpacePort.state rfl (.op (.store 0 1))) x
      (fun z peak =>
        (z.addressSpaces .state).mem 0 = x.regs 1 ∧
        z.addressSpaces .input = x.addressSpaces .input ∧
        z.addressSpaces .output = x.addressSpaces .output ∧
        ∀ i, peak i = (x.addressSpaces i).frontier) 1 := by
  have hb := ExecBounded.store (B := .exact) (w := w) (L := 1) (a := 0) (s := 1)
    (x := x.toWordRAMData .state) (by simp [Data.toWordRAMData, ha])
  refine (CodeExecPeak.of_execBounded (σ := sig3) (t := ThreeAddressSpacePort.state) rfl
    (fun _ => hw) h1 (fun _ => hregs) (fun a ha1 => Nat.lt_one_iff.mp ha1 ▸ hm0) hb).mono ?_
    le_rfl
  rintro _ peak ⟨rfl, hpk⟩
  refine ⟨by simp [Data.toWordRAMData, ha], ?_, ?_, hpk⟩
  · exact Data.embedWordRAM_addressSpaces_ne (by simp) _ _
  · exact Data.embedWordRAM_addressSpaces_ne (by simp) _ _

private theorem realizesBounded_read :
    Cslib.WordRAM.Realization.RealizesBounded .exact
      (fun a : ℕ => Memory.read a)
      (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
      (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

example :
    ∃ (n C : ℕ) (emit : ∀ {r : ℕ}, Fin r → (Fin 1 → Fin r) → (Fin (1 + n + 1) → Fin r) →
        Cslib.WordRAM.Code .exact r),
      Cslib.WordRAM.Realization.Realizes.SpecBounded .exact (fun a : ℕ => Memory.read a)
        (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
        (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
        (fun _ _ _ => True) (fun _ _ => 0) n C emit ∧
      let r := 1 + n + 1 + 2
      let tmp : Fin (1 + n + 1) → Fin r := Fin.castAdd 2
      let src : Fin 1 → Fin r := fun _ => ⟨1 + n + 1, by omega⟩
      let fReg : Fin r := ⟨1 + n + 2, by omega⟩
      ∀ {w : ℕ} (store : AddressSpaceStore ThreeAddressSpacePort),
        store.Bounded → (store .state).width = w → 1 ≤ (store .state).frontier → Fits w 1 →
        ∃ bound, CodeExecPeak (σ := sig3) w
          (Code.ofCode ThreeAddressSpacePort.state rfl (emit fReg src tmp))
          ⟨fun i => if i = fReg then 1 else 0, store⟩
          (fun z peak =>
            z.regs (tmp (Fin.castAdd (n + 1) 0)) = (store .state).mem 0 ∧
            z.regs (src 0) = 0 ∧ z.regs fReg = 1 ∧
            z.addressSpaces = store ∧ ∀ i, peak i = (store i).frontier) bound := by
  obtain ⟨n, C, emit, hspec₀⟩ := realizesBounded_read
  refine ⟨n, C, emit, hspec₀, ?_⟩
  intro r tmp src fReg w store hs hw hfr h1w
  let x : Data ThreeAddressSpacePort r := ⟨fun i => if i = fReg then 1 else 0, store⟩
  have hxb : x.Bounded w := ⟨fun i => by by_cases hi : i = fReg <;> simp [x, hi, h1w], hs⟩
  have hd (i : Fin 1) (j : Fin (1 + n + 1)) : src i ≠ tmp j := fun hij => by
    have := congrArg Fin.val hij
    dsimp [src, tmp] at this
    omega
  have hf (j : Fin (1 + n + 1)) : tmp j ≠ fReg := fun hj => by
    have := congrArg Fin.val hj
    dsimp [fReg, tmp] at this
    omega
  have hsf (i : Fin 1) : src i ≠ fReg := fun h => by
    have := congrArg Fin.val h
    dsimp [src, fReg] at this
    omega
  have hxF : x.regs fReg = 1 := ite_eq_left rfl
  have hin : x.regs ∘ src = (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding 0 :=
    funext fun i => ite_eq_right (hsf i)
  have hv : (Memory.spec w).ValidHistory
      (Cslib.WordRAM.Realization.memoryState fReg (x.toWordRAMData .state))
      ((Memory.spec w).clientHistory
        (Cslib.WordRAM.Realization.memoryState fReg (x.toWordRAMData .state))
        (Memory.read 0)) :=
    ⟨show 0 < x.regs fReg from hxF ▸ Nat.one_pos, trivial⟩
  have hnoalloc : ((Memory.spec w).clientState
      (Cslib.WordRAM.Realization.memoryState fReg (x.toWordRAMData .state))
      (Memory.read 0)).frontier ≤ (x.addressSpaces .state).frontier :=
    show x.regs fReg ≤ (store .state).frontier from hxF ▸ hfr
  have hspec : Cslib.WordRAM.Realization.Realizes.SpecBounded .exact
      (fun a : ℕ => Memory.read a) _ _ (fun _ _ _ => True) (fun _ _ => 0) n C emit := hspec₀
  obtain ⟨y, hexec, hm, hout, hframe⟩ :=
    CodeExecPeak.of_realizesBounded (σ := sig3) (t := ThreeAddressSpacePort.state) rfl @hspec
      fReg src tmp (Fin.castAdd_injective _ _) hd hf hsf
      0 hw.ge (hxb.toWordRAMData hw.le) hin trivial hv hnoalloc
  have hymem : y.mem = (store .state).mem := congrArg Memory.State.mem hm
  have hyfr : y.regs fReg = 1 := (congrArg Memory.State.frontier hm).trans hxF
  have hysrc : y.regs (src 0) = 0 :=
    (hframe _ (hsf 0) fun j => (hd 0 j).symm).trans (ite_eq_right (hsf 0))
  refine ⟨_, hexec.mono ?_ le_rfl⟩
  rintro _ peak ⟨rfl, hpk⟩
  refine ⟨hout 0, hysrc, hyfr, funext fun i => ?_, hpk⟩
  rcases eq_or_ne i ThreeAddressSpacePort.state with rfl | hne
  · cases hst : store .state
    simp [x, hymem, hst]
  · exact Data.embedWordRAM_addressSpaces_ne hne x y

example {w : ℕ} {x : Data ThreeAddressSpacePort 3} (hx : x.Bounded w)
    (hw : (x.addressSpaces .state).width = w)
    (h1 : 1 ≤ (x.addressSpaces .state).frontier)
    (ha : x.regs 0 = 0) :
    let emb : Fin 2 → Fin 3 := Fin.castSucc
    let c : Cslib.WordRAM.Code .exact 2 := .seq (.rand 1 1) (.op (.store 0 1))
    ∃ μ, CodeExecDist (σ := sig3) w
      ((Code.ofCode ThreeAddressSpacePort.state rfl c).rename emb) x
      (fun i => (x.addressSpaces i).frontier) 2 μ ∧
      ∀ z ∈ μ.support, z.regs 2 = x.regs 2 ∧
        z.addressSpaces .input = x.addressSpaces .input := by
  intro emb c
  let u := (x.comap emb).toWordRAMData .state
  have hrb : ExecRandBounded (B := .exact) w 1 c u (do
      let k ← ProbComp.unifFin (u.regs 1)
      pure ((u.set 1 k.val).write 0 k.val, 1 + 1)) := by
    refine ExecRandBounded.rand_seq_det rfl (hx.1 (emb 1)) fun k => ?_
    have hk0 : (u.set 1 k.val).regs 0 = 0 := ha
    have hk1 : (u.set 1 k.val).regs 1 = k.val := by simp
    simpa [hk0, hk1] using Cslib.WordRAM.ExecBoundedExact.op (B := .exact) (w := w) (L := 1)
      (o := .store 0 1) (x := u.set 1 k.val)
      (show (u.set 1 k.val).regs 0 < 1 by simp [hk0]) rfl
  have hd : ExecCodeDistBounded w 1 c u _ 2 :=
    (ExecCodeDistBounded.of_execRandBounded hrb).mono <| by
      rw [ProbComp.expect_bind]
      simp [ProbComp.expect_pure, ProbComp.expect_const]
  have hlift := CodeExecDist.of_execCodeDistBounded (σ := sig3)
    (t := ThreeAddressSpacePort.state) (x := x.comap emb)
    (peakBound := fun i => (x.addressSpaces i).frontier) rfl
    (fun _ => le_rfl) (fun _ => hw.ge) h1 (fun _ i => hx.1 (emb i))
    (fun a _ => (hx.toWordRAMData hw.le).2 a) hd
  refine ⟨_, hlift.rename (Fin.castSucc_injective 2), fun z hz => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  refine ⟨Data.extend_regs_of_notMem _ _ (by decide), ?_⟩
  exact Data.embedWordRAM_addressSpaces_ne (by simp) _ _

end Lift

end CslibFrontierTests.WordRAMAddressSpaceStructured
