/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.WordRAM.RegisterReduce

/-!
# Witness Tests for Fixed-Memory Word-RAM Data-Structure Register Reductions

Instantiates each main theorem in `CslibFrontier.DataStructure.WordRAM.RegisterReduce` on concrete
multi-register data structures so non-vacuity and register-count shrinkage are mechanically checked:

* `sixRegDynReducedSameWidth`, `sixRegDynReducedSuccWidth`, `sixRegDyn_bound_succ_width`:
  reduces a `6`-register `DynamicProgram` (`Fin 6`, `1` input reg, `1` output reg) down to
  `physRegs 1 1 = 3` physical registers (`1` persistent register `physBase`), both at the same width
  `w = 6` and unconditionally at `w + 1 = 7` with worst-case `Bound` transport.
* `sevenRegDetSubReduced`: reduces a `7`-register fixed-memory deterministic `StateTransitionImpl`
  (with `2` persistent virtual registers) down to `5` physical registers (`1` persistent register)
  via `reduceStateTransitionBlock` at `w = 6`.
* External-`module` interface checks (without `import all`) verifying `unparkPairsRegs` after
  `unparkPairs_execBoundedExact`, `reduceDynamicProgram` / `initDynamicData` /
  `reduceDynamicCertificate.rep` interoperability with `initDynamicData_rep`,
  `reduceSubroutineCode` layout fields, `encodePhys` / `argMatchPhys` / `decodeOutPhys`, and
  `reduceStateTransition` resource and contract fields.
-/

@[expose] public section

namespace CslibFrontierTests.WordRAMDataStructureRegisterReduce

open Cslib Cslib.WordRAM Cslib.WordRAM.RegisterReduce
open Cslib.DataStructure Cslib.DataStructure.WordRAM
open Cslib.DataStructure.WordRAM.RegisterReduce

/-! ## 1. `DynamicProgram`: `Fin 6 → Fin 3` -/

/-- Single-operation specification returning a fixed stored value from register `5`. -/
abbrev readSpec : StateTransitionSpec.{0, 0, 0} where
  State := ℕ
  Op := PUnit
  Result _ := ℕ
  valid s _ := s < 16
  step s _ s' a := s' = s ∧ a = s

/-- `6`-register `DynamicProgram` holding state in persistent register `5`, passing an ignored
input tag in register `3`, bouncing through memory slot `0`, and returning in register `4`. -/
def sixRegDyn : DynamicProgram readSpec 6 .standard where
  code := .seq (.op (.const 2 0)) (.seq (.op (.store 2 5)) (.op (.load 4 2)))
  output := 4
  input q := decide (q = 3)
  encode _ _ := 0
  resultBank _ := 4
  resultType _ := .nat
  resultType_eq _ := rfl

private theorem sixRegDyn_exec {s : ℕ} {x : Data 6} (_hx : x.Bounded 6) (_hs : s < 16)
    (h5 : x.regs 5 = s) :
    let y := ((x.prepare sixRegDyn.input (sixRegDyn.encode .unit)).set 2 0).write 0 s |>.set 4 s
    ExecBoundedExact 6 1 sixRegDyn.code (sixRegDyn.prepare .unit x) y 3 := by
  let x0 := sixRegDyn.prepare .unit x
  have hx0_5 : x0.regs 5 = s := by simp [x0, DynamicProgram.prepare, sixRegDyn, h5]
  have h1 : ExecBoundedExact (B := .standard) 6 1 (.op (.const 2 0)) x0 (x0.set 2 0) 1 :=
    .op trivial (by simp [Op.eval, Data.put_of_fits (by decide : Fits 6 0)])
  have h2 : ExecBoundedExact (B := .standard) 6 1 (.op (.store 2 5))
      (x0.set 2 0) ((x0.set 2 0).write 0 s) 1 :=
    .op (by simp [Op.BoundedAccess, Data.set])
      (by simp [Op.eval, Data.set, hx0_5])
  have h3 : ExecBoundedExact (B := .standard) 6 1 (.op (.load 4 2))
      ((x0.set 2 0).write 0 s) (((x0.set 2 0).write 0 s).set 4 s) 1 :=
    .op (by simp [Op.BoundedAccess, Data.write, Data.set])
      (by simp [Op.eval, Data.write, Data.set])
  exact h1.seq (h2.seq h3)

/-- Certificate for `sixRegDyn` at word width `6`. -/
def sixRegDynCert : DynamicCertificate sixRegDyn 6 where
  rep s x := x.Bounded 6 ∧ s < 16 ∧ x.regs 5 = s
  bounded hr := hr.1
  arguments_fit _ _ _ _ := by dsimp [sixRegDyn]; decide
  execute {s x} _ hr _ := by
    obtain ⟨hb, hs, h5⟩ := hr
    have he := (sixRegDyn_exec hb hs h5).toExec
    refine ⟨_, s, s, 3, he, ⟨rfl, rfl⟩, by simp [DynamicProgram.decode, sixRegDyn, Data.set]; rfl,
      he.bounded (sixRegDyn.prepare_bounded hb (fun _ _ => by dsimp [sixRegDyn]; decide)), hs,
      by simp [sixRegDyn, Data.set, h5]⟩

/-- Physical register count shrinks from `6` to `3`. -/
theorem sixRegDyn_physRegs : physRegs ([3] : List (Fin 6)).length ([4] : List (Fin 6)).length = 3 :=
  rfl

/-- Same-width (`w = 6`) reduction of `sixRegDynCert` from `6` to `3` registers. -/
def sixRegDynReducedSameWidth :
    DynamicCertificate (reduceDynamicProgram exactAdditiveSimStandard
      false sixRegDyn [3] [4]) 6 :=
  reduceDynamicCertificate sixRegDynCert false [3] [4]
    (fun i hi => by simpa [sixRegDyn] using hi)
    (fun i hi => by simpa [sixRegDyn] using hi)
    (fun _ _ _ => by simp [sixRegDyn])
    (L := 1)
    (FitsLayout.of_bound (by decide) (by decide : Fits 6 (1 + 7)) (by decide))
    (fun {s x} _ {y n} hr _ hex => by
      have hb := sixRegDyn_exec hr.1 hr.2.1 hr.2.2
      obtain ⟨rfl, rfl⟩ := hex.unique hb.toExec
      exact hb)

/-- Unconditional width `6 + 1 = 7` reduction of `sixRegDynCert` from `6` to `3` registers. -/
def sixRegDynReducedSuccWidth :
    DynamicCertificate (reduceDynamicProgram exactAdditiveSimStandard
      true sixRegDyn [3] [4]) 7 :=
  reduceDynamicCertificateSuccWidth sixRegDynCert [3] [4]
    (fun i hi => by simpa [sixRegDyn] using hi)
    (fun i hi => by simpa [sixRegDyn] using hi)
    (fun _ _ _ => by simp [sixRegDyn]) (base := 1) (by decide) (by decide)

/-- Worst-case instruction bound lifted unconditionally at width `7`. -/
theorem sixRegDyn_bound_succ_width :
    DataStructure.Bound sixRegDynReducedSuccWidth.impl
      DynamicProgram.OperationTrace.instructions (fun _ _ => dilation * 4 + callOverhead 1 1) :=
  reduceDynamicCertificate_bound (Bnd := sixRegDynCert.instruction_bound_const 4 fun _ hr _ =>
    ⟨_, 3, (sixRegDyn_exec hr.1 hr.2.1 hr.2.2).toExec, le_rfl⟩)
    (hin_cov := fun i hi => by simpa [sixRegDyn] using hi)
    (hin_only := fun i hi => by simpa [sixRegDyn] using hi)
    (hout_cov := fun _ _ _ => by simp [sixRegDyn])
    (hlay := FitsLayout.of_succWidth (w := 6) (r := 6) (base := 1) (off := 1) (slots := 7)
      (by decide) (by decide) (by decide))
    (haccess := fun {_ _} o {_ _} hx hv hex => ExecBoundedExact.of_exec_bounded
      (sixRegDyn.prepare_bounded (sixRegDynCert.bounded hx) (sixRegDynCert.arguments_fit o hv)) hex)

/-! ## 2. Compact `7 → 5` layout shared by fixed-memory subroutine witnesses -/

/-- `5`-register layout embedding a `7`-register subroutine (`k_init = 0`, `1` persistent register
`pBase = 3`, `1` output register `0`). -/
def layout7to5 : SubroutineLayout 7 0 5 where
  p0 := 0
  p1 := 1
  pBase := 3
  pFrontier := 4
  pCur := 2
  initPhys j := j.elim0
  inPairs := []
  outPairs := [(5, 0)]
  output := 0
  clear_nodup := by decide
  params_not_clear j := j.elim0
  params_not_frontier j := j.elim0
  in_src_nodup := by simp
  in_dst_nodup := by simp
  in_ne_base _ h := by cases h
  out_nodup := by simp
  out_ne_base p h := by rw [List.mem_singleton] at h; rw [h]; decide

/-- Write-free `5`-register `allocSpan` reserving `space = 1` cell above `base`. -/
def span5 : Code .standard 5 :=
  .seq (.op (.copy 3 4))
    (.seq (.op (.const 0 1))
      (.op (addOp exactAdditiveSimStandard 4 4 0)))

/-- `span5` writes no memory and advances frontier register `4` from `1` to `2` in `3` steps. -/
theorem span5_exec {x : Data 5} (_hx : x.Bounded 6) (hfr : x.regs 4 = 1) :
    ∃ x₁, ExecWithin 6 span5 x x₁ 3 ∧ x₁.mem = x.mem ∧ x₁.regs 3 = 1 ∧ x₁.regs 4 = 2 ∧
      (∀ j : Fin 0, x₁.regs j.elim0 = j.elim0) := by
  let x1 := x.set 3 1
  let x2 := x1.set 0 1
  let x3 := x2.set 4 2
  have h1 : Exec (B := .standard) 6 (.op (.copy 3 4)) x x1 1 := .op (by simp [Op.eval, hfr, x1])
  have h2 : Exec (B := .standard) 6 (.op (.const 0 1)) x1 x2 1 :=
    .op (by simp [Op.eval, Data.put_of_fits (by decide : Fits 6 1), x2])
  have h3 : Exec (B := .standard) 6 (.op (addOp exactAdditiveSimStandard 4 4 0)) x2 x3 1 :=
    .op (by simpa [x3, x2, x1, Data.set, hfr] using
      eval_addOp exactAdditiveSimStandard 4 4 0 x2 (by
        have h24 : x2.regs 4 + x2.regs 0 = 2 := by simp [x2, x1, Data.set, hfr]
        rw [h24]; exact (by decide : Fits 6 2)))
  exact ⟨x3, (h1.seq (h2.seq h3)).within, rfl, by simp [x3, x2, x1, Data.set],
    by simp [x3, Data.set], fun j => j.elim0⟩

/-- `7`-register deterministic subroutine storing `1` at `mem[base]` (keeping `base` in `reg 3`
and persistent copy in `reg 6`, returning `mem[base]` in `reg 5`). -/
def sevenRegDetSub : SubroutineCode .standard 7 0 where
  allocSpan := span5.rename (Fin.castLE (by decide))
  initSetup := .seq (.op (.const 6 1)) (.op (.store 3 6))
  code := .op (.load 5 6)
  frontierReg := 4
  baseReg := 3
  initParams j := j.elim0
  curReg := 2
  zeroReg := 0
  oneReg := 1
  incCur := addOp exactAdditiveSimStandard 2 2 1
  input q := decide (q ≠ 3 ∧ q ≠ 6)
  output := 5

/-- Deterministic `StateTransitionImpl` certificate for `sevenRegDetSub` at `w = 6`, `base = 1`. -/
def sevenRegDetCert :
    Cslib.DataStructure.WordRAM.StateTransitionImpl sevenRegDetSub readSpec 6 1 Fin.elim0 1 where
  space := 1
  spanTime := 3
  setupTime := 2
  initPotential := 0
  charge _ _ := 1
  rep s x := x.Bounded 6 ∧ s = 1 ∧ x.regs 6 = 1 ∧ x.mem 1 = 1
  potential _ := 0
  encode _ _ := 0
  argMatch _ _ := True
  decode _ regs := some (regs 5)
  bounded hr := hr.1
  arguments_fit _ _ _ _ := by decide
  encode_matches _ _ := trivial
  rep_supported hreg hmem hb' hr :=
    ⟨hb', hr.2.1, (hreg 6 (by decide)).trans hr.2.2.1, (hmem 1 (by decide)).trans hr.2.2.2⟩
  potential_supported _ _ _ := rfl
  clear_nodup := by decide
  params_not_clear j := j.elim0
  incCur_eval {x} h1 hfit := by
    dsimp only [sevenRegDetSub] at h1 hfit ⊢
    rw [← h1] at hfit
    simpa [h1] using eval_addOp exactAdditiveSimStandard 2 2 1 x hfit
  span_exec {x} hx hfr _ := by
    obtain ⟨x₁, he, hm, hb, hfr₁, _⟩ := span5_exec (hx.comap (Fin.castLE (by decide))) hfr
    have hinj : (Fin.castLE (n := 5) (m := 7) (by decide)).Injective := Fin.castLE_injective _
    exact ⟨x₁.extend _ x, he.rename hinj, hm,
      Data.extend_regs_of_eq hinj x₁ x 3 3 rfl ▸ hb,
      Data.extend_regs_of_eq hinj x₁ x 4 4 rfl ▸ hfr₁, fun j => j.elim0⟩
  setup_exec {x₁} hx₁ hb₁ hfr₁ _ _ := by
    let y := (x₁.set 6 1).write 1 1
    dsimp only [sevenRegDetSub] at hb₁ hfr₁
    have h1 : Exec (B := .standard) 6 (.op (.const 6 1)) x₁ (x₁.set 6 1) 1 :=
      .op (by simp [Op.eval, Data.put_of_fits (by decide : Fits 6 1)])
    have h2 : Exec (B := .standard) 6 (.op (.store 3 6)) (x₁.set 6 1) y 1 :=
      .op (by simp [Op.eval, Data.set, hb₁, y])
    exact ⟨y, (h1.seq h2).within, by simp [sevenRegDetSub, y, Data.write, Data.set, hfr₁],
      ⟨(h1.seq h2).bounded hx₁, rfl, by simp [y, Data.write, Data.set], by simp [y, Data.write]⟩,
      le_rfl, fun a ha => by
        have hne : a ≠ 1 := by simp only [Block.mem_footprint, Block.Owns] at ha; omega
        simp [y, Data.write, hne]⟩
  step_exec {s x} _ hr _ _ := by
    obtain ⟨hb, rfl, h6, hm1⟩ := hr
    have h1 : Exec (B := .standard) 6 (.op (.load 5 6)) x (x.set 5 1) 1 :=
      .op (by simp [Op.eval, h6, hm1])
    exact ⟨x.set 5 1, 1, 1, 1, h1, ⟨rfl, rfl⟩, by simp [Data.set],
      ⟨h1.bounded hb, rfl, by simp [Data.set, h6], hm1⟩, Modifies.refl _ _, le_rfl⟩

/-- `sevenRegDetCert` compiles from `7` registers (`2` persistent) to `5` (`1` persistent). -/
def sevenRegDetSubReduced :
    Cslib.DataStructure.WordRAM.StateTransitionImpl
      (reduceSubroutineCode exactAdditiveSimStandard
        sevenRegDetSub layout7to5 span5) readSpec 6 1 Fin.elim0 1 :=
  reduceStateTransitionBlock exactAdditiveSimStandard arity_le_two_standard
    sevenRegDetCert layout7to5 span5
    (fun _ _ _ => trivial)
    (fun _ h => by cases h)
    (fun _ _ _ h => congrArg some (h (5, 0) List.mem_cons_self))
    (InitParamsCompat.of_nodup sevenRegDetSub 1 1 Fin.elim0 (by decide))
    (by decide : Fits 6 (1 + (1 + (7 + 1))))
    (fun hx hfr _ => span5_exec hx hfr)
    (fun {x₁ y n} _ hb₁ _ _ _ hex => by
      dsimp only [sevenRegDetSub] at hb₁
      have h1 : ExecBoundedExact (B := .standard) 6 2 (.op (.const 6 1)) x₁ (x₁.set 6 1) 1 :=
        .op trivial (by simp [Op.eval, Data.put_of_fits (by decide : Fits 6 1)])
      have h2 : ExecBoundedExact (B := .standard) 6 2 (.op (.store 3 6))
          (x₁.set 6 1) ((x₁.set 6 1).write 1 1) 1 :=
        .op (by simp [Op.BoundedAccess, Data.set, hb₁]) (by simp [Op.eval, Data.set, hb₁])
      have hb := h1.seq h2
      obtain ⟨rfl, rfl⟩ := hex.unique hb.toExec
      exact hb)
    (fun {s x o y n} hr _ _ hex => by
      have hb : ExecBoundedExact (B := .standard) 6 2 (.op (.load 5 6)) x (x.set 5 1) 1 :=
        .op (by simp [Op.BoundedAccess, hr.2.2.1]) (by simp [Op.eval, hr.2.2.1, hr.2.2.2])
      obtain ⟨rfl, rfl⟩ := hex.unique hb.toExec
      exact hb)

/-! ## 3. External-`module` interface and projection checks (without `import all`) -/

/-- Calling `unparkPairs_execBoundedExact` allows external callers to read unparked values,
preserved registers, and word-boundedness through `unparkPairsRegs_{mem,of_ne,bounded}`. -/
theorem unparkPairs_interface_check :
    ∃ regs' : Fin 5 → ℕ,
      ExecBoundedExact (B := .standard) 6 16
        (unparkPairs exactAdditiveSimStandard 0 3 ([(2, 1)] : List (Fin 4 × Fin 5)))
        ⟨fun q => if q = 3 then 1 else if q = 4 then 9 else 0,
          fun a => if a = 4 then 7 else 0⟩
        ⟨regs', fun a => if a = 4 then 7 else 0⟩
        (unparkSteps 1) ∧
      regs' 1 = 7 ∧ regs' 4 = 9 ∧ ∀ q, Fits 6 (regs' q) := by
  let mem : ℕ → ℕ := fun a => if a = 4 then 7 else 0
  let regs : Fin 5 → ℕ := fun q => if q = 3 then 1 else if q = 4 then 9 else 0
  have hex := unparkPairs_execBoundedExact (B := .standard) (r := 4) (r_phys := 5) (w' := 6)
    (L' := 16) (base := 1) exactAdditiveSimStandard (p0 := 0) (pBase := 3) (by decide)
    (by decide) (by omega) [(2, 1)] (by decide) (x := ⟨regs, mem⟩) rfl
  refine ⟨unparkPairsRegs 1 0 mem [(2, 1)] regs, hex, ?_, ?_, ?_⟩
  · exact unparkPairsRegs_mem 1 0 mem [(2, 1)] regs (by decide) List.mem_cons_self
  · exact unparkPairsRegs_of_ne 1 0 mem [(2, 1)] regs (by decide) (by simp)
  · exact unparkPairsRegs_bounded 1 0 mem (by decide) (fun j => by fin_cases j <;> decide)
      [(2, 1)] (fun q => by fin_cases q <;> decide)

/-- `reduceDynamicProgram` exposes its input mask, encoder, output slots, and result type. -/
theorem sixRegDyn_program_fields :
    let P' := reduceDynamicProgram exactAdditiveSimStandard false sixRegDyn [3] [4]
    P'.input phys0 = true ∧ P'.input phys1 = false ∧ P'.input physBase = false ∧
      P'.encode .unit phys0 = 0 ∧ P'.output = phys0 ∧ P'.resultBank 0 = phys0 ∧
      P'.resultType .unit = .nat :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `initDynamicData` satisfies `sixRegDynReducedSameWidth.rep` via `initDynamicData_rep`. -/
theorem sixRegDyn_init_rep_check :
    let x₀ : Data 6 := ⟨fun i => if i = 5 then 3 else 0, fun _ => 0⟩
    let z₀ := initDynamicData 1 1 1 x₀
    z₀.regs physBase = 1 ∧ sixRegDynReducedSameWidth.rep 3 z₀ := by
  let x₀ : Data 6 := ⟨fun i => if i = 5 then 3 else 0, fun _ => 0⟩
  have hr₀ : sixRegDynCert.rep 3 x₀ :=
    ⟨⟨fun i => by fin_cases i <;> decide, fun _ => by change Fits 6 0; decide⟩, by decide, rfl⟩
  exact ⟨rfl, initDynamicData_rep (by decide) hr₀⟩

/-- `reduceSubroutineCode` exposes its register assignments and persistent input mask. -/
theorem sevenRegDetSub_code_fields :
    let P' := reduceSubroutineCode exactAdditiveSimStandard sevenRegDetSub layout7to5 span5
    P'.baseReg = 3 ∧ P'.frontierReg = 4 ∧ P'.curReg = 2 ∧ P'.zeroReg = 0 ∧ P'.oneReg = 1 ∧
      P'.initParams = layout7to5.initPhys ∧ P'.output = 0 ∧
      P'.input 3 = false ∧ P'.input 0 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `encodePhys`, `argMatchPhys`, and `decodeOutPhys` unfold cleanly for non-empty I/O pairs. -/
theorem phys_io_interface_check :
    let L : SubroutineLayout 7 0 5 :=
      { layout7to5 with
        inPairs := [(1, 2)]
        in_src_nodup := by simp
        in_dst_nodup := by simp
        in_ne_base := fun p h => by rw [List.mem_singleton] at h; rw [h]; decide }
    encodePhys L.inPairs (fun (_ : PUnit) i => i.val + 10) .unit 1 = 12 ∧
      encodePhys L.inPairs (fun (_ : PUnit) i => i.val + 10) .unit 0 = 0 ∧
      argMatchPhys L.inPairs (fun (_ : PUnit) rv => rv 2 = 12) .unit
        (fun q => if q = 1 then 12 else 0) ∧
      decodeOutPhys L.outPairs (fun (_ : PUnit) rv => some (rv 5)) .unit
        (fun q => if q = 0 then 7 else 0) =
        some 7 :=
  ⟨rfl, rfl, fun _ h => h (1, 2) List.mem_cons_self, rfl⟩

/-- `reduceStateTransition` exposes its capacity, step scaling, overhead, and contract fields. -/
theorem sevenRegDetSubReduced_fields :
    sevenRegDetSubReduced.space = sevenRegDetCert.space + 8 ∧
      sevenRegDetSubReduced.spanTime = sevenRegDetCert.spanTime + 2 ∧
      sevenRegDetSubReduced.setupTime =
        dilation * sevenRegDetCert.setupTime + initSetupOverhead 0 ∧
      sevenRegDetSubReduced.initPotential = dilation * sevenRegDetCert.initPotential ∧
      sevenRegDetSubReduced.charge 1 .unit =
        dilation * sevenRegDetCert.charge 1 .unit + callOverhead 0 1 ∧
      sevenRegDetSubReduced.rep = subRep layout7to5 sevenRegDetCert.rep 6 1 ∧
      sevenRegDetSubReduced.encode .unit 0 = 0 ∧
      sevenRegDetSubReduced.argMatch .unit (fun _ => 0) ∧
      sevenRegDetSubReduced.decode .unit (fun q => if q = 0 then 1 else 0) = some 1 ∧
      sevenRegDetSubReduced.potential ⟨fun _ => 0, fun _ => 0⟩ = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => trivial, rfl, rfl⟩

end CslibFrontierTests.WordRAMDataStructureRegisterReduce
