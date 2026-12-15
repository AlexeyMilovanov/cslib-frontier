/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.AddressSpace.Spec

/-! Boundary witnesses for `Cslib.WordRAM.AddressSpace.Defs` and `Cslib.WordRAM.AddressSpace.Spec`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMAddressSpaceCPU

open Cslib.WordRAM (AddressSpace AddressSpaceSig AddressSpaceStore Basis Cond Fits fits_one
  fits_zero)
open Cslib.WordRAM.AddressSpace

private inductive IOPort where
  | inp
  | out
  deriving DecidableEq

private def ioSig : AddressSpaceSig IOPort
  | .inp => .readOnly
  | .out => .readWrite .fixed

private def addOp : Basis.additive.Op :=
  ⟨.bin .add, by decide⟩

private def popcountProg : Program ioSig .additive 5 :=
  [ .op (.addressSpaceLen 1 .inp)
  , .op (.const 4 1)
  , .branch (.eq 0 1) 7
  , .op (.load 3 .inp 0)
  , .op (.alu addOp 2 ![2, 3])
  , .op (.alu addOp 0 ![0, 4])
  , .jump 2
  , .op (.const 0 0)
  , .op (.store .out rfl 0 2)
  , .halt
  ]

private def popcountSpec : ProblemSpec ioSig where
  pre s :=
    (s .inp).width = 1 ∧ (s .out).frontier = 1 ∧ 1 ≤ (s .out).width ∧
      Fits (s .out).width (s .inp).frontier
  post s fin := (fin .out).read? 0 = some ((s .inp).toList.count 1)

private def popcountAllowed (w : ℕ) (s : AddressSpaceStore IOPort) : Prop :=
  (s .out).width ≤ w

private theorem count_take_succ_bit {t : AddressSpace} (ht : t.Bounded) (hw : t.width = 1)
    {i : ℕ} (hi : i < t.frontier) :
    (t.toList.take (i + 1)).count 1 = (t.toList.take i).count 1 + t.mem i := by
  have hi' : i < t.toList.length := by simpa using hi
  have hbit : t.mem i < 2 := by simpa [Fits, hw] using ht.1 i hi
  rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.count_append,
    AddressSpace.getElem_toList]
  match hval : t.mem i with
  | 0 => simp
  | 1 => simp
  | n + 2 => omega

private theorem popcount_loop {w : ℕ} {s : AddressSpaceStore IOPort}
    (hw1 : 1 ≤ w) (hn : Fits w (s .inp).frontier) (hnOut : Fits (s .out).width (s .inp).frontier)
    (hb : s.Bounded) (hinpW : (s .inp).width = 1) (houtF : (s .out).frontier = 1)
    (rem i v : ℕ) (hrem : i + rem = (s .inp).frontier) :
    Halts w popcountProg
      ⟨2, ⟨![i, (s .inp).frontier, ((s .inp).toList.take i).count 1, v, 1], s⟩⟩
      (popcountSpec.post s) (5 * rem + 4) := by
  induction rem generalizing i v with
  | zero =>
    have hi : i = (s .inp).frontier := by omega
    subst hi
    have hcountFit : Fits (s .out).width ((s .inp).toList.count 1) :=
      hnOut.of_le (by simpa using List.count_le_length (a := 1) (l := (s .inp).toList))
    let out' : AddressSpace :=
      ⟨(s .out).width, (s .out).frontier, Function.update (s .out).mem 0 ((s .inp).toList.count 1)⟩
    have hwrite : (s .out).write? 0 ((s .inp).toList.count 1) = some out' :=
      AddressSpace.write?_eq_some.mpr ⟨by omega, hcountFit, rfl⟩
    refine .branch rfl ?_
    simp only [Cond.holds_eq, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
    refine .op rfl (Data.put_eq_some.mpr ⟨fits_zero w, rfl⟩) ?_
    have htake : (s .inp).toList.take (s .inp).frontier = (s .inp).toList := by simp
    apply HaltsPeak.op rfl
    · simp [Op.eval, Data.set, htake, hwrite]
      rfl
    · exact .halt rfl
        (by simpa [popcountSpec, Data.setAddressSpace] using AddressSpace.read?_write?_self hwrite)
  | succ rem ih =>
    have hi : i < (s .inp).frontier := by omega
    have hne : ¬ i = (s .inp).frontier := Nat.ne_of_lt hi
    have hbit : (s .inp).mem i < 2 := by simpa [Fits, hinpW] using (hb .inp).1 i hi
    have hbitFit : Fits w ((s .inp).mem i) :=
      lt_of_lt_of_le hbit (by simpa using Nat.pow_le_pow_right Nat.two_pos hw1)
    have hstep := count_take_succ_bit (hb .inp) hinpW hi
    have haccFit : Fits w (((s .inp).toList.take i).count 1 + (s .inp).mem i) := by
      rw [← hstep]
      have hle : ((s .inp).toList.take (i + 1)).count 1 ≤ i + 1 :=
        (List.count_le_length (a := 1)).trans (by simp)
      exact hn.of_le (hle.trans (by omega))
    have hiFit : Fits w (i + 1) := hn.of_le (by omega)
    have hread : (s .inp).read? i = some ((s .inp).mem i) :=
      AddressSpace.read?_eq_some.mpr ⟨hi, rfl⟩
    let r0 : Fin 5 → ℕ := ![i, (s .inp).frontier, ((s .inp).toList.take i).count 1, v, 1]
    let x1 : Data IOPort 5 := Data.set ⟨r0, s⟩ 3 ((s .inp).mem i)
    let x2 : Data IOPort 5 := x1.set 2 (((s .inp).toList.take i).count 1 + (s .inp).mem i)
    let x3 : Data IOPort 5 := x2.set 0 (i + 1)
    refine .branch rfl ?_
    simp only [Cond.holds_eq, Matrix.cons_val_zero, Matrix.cons_val_one, hne, ↓reduceIte]
    refine .op (x := x1) rfl (by simp [Op.eval, r0, x1, hread, Data.put, hbitFit]) ?_
    refine .op (x := x2) rfl
      (by simp [Op.eval, addOp, Basis.additive, Basis.restrict, Cslib.WordRAM.StandardOp.eval, r0,
        x1, x2, Data.put, Data.set, haccFit]) ?_
    refine .op (x := x3) rfl
      (by simp [Op.eval, addOp, Basis.additive, Basis.restrict, Cslib.WordRAM.StandardOp.eval, r0,
        x1, x2, x3, Data.put, Data.set, hiFit]) ?_
    refine .jump rfl ?_
    have hx3 : x3 = ⟨![i + 1, (s .inp).frontier, ((s .inp).toList.take (i + 1)).count 1,
        (s .inp).mem i, 1], s⟩ := by
      refine Data.ext (funext fun j => ?_) rfl
      match j with
      | 0 | 1 | 2 | 3 | 4 => simp [r0, x1, x2, x3, Data.set, hstep]
    rw [hx3]
    exact ih (i + 1) ((s .inp).mem i) (by omega)

private theorem popcount_uniform :
    UniformSolves .additive 5 popcountAllowed popcountSpec
      (fun _ s => 5 * (s .inp).frontier + 6) := by
  refine ⟨fun s _ _ => ⟨(s .out).width, le_rfl⟩,
    popcountProg, fun w s hw hb ⟨hinpW, houtF, houtW1, hnOut⟩ => ?_⟩
  have hw1 : 1 ≤ w := houtW1.trans hw
  have hn : Fits w (s .inp).frontier := hnOut.mono hw
  have h1 : Fits w 1 := fits_one (by omega)
  let x1 : Data IOPort 5 := (Data.init s).set 1 (s .inp).frontier
  let x2 : Data IOPort 5 := x1.set 4 1
  refine .op (x := x1) rfl (by simp [Op.eval, State.init, Data.init, x1, Data.put, hn]) ?_
  refine .op (x := x2) rfl (by simp [Op.eval, x1, x2, Data.put, h1]) ?_
  have hx2 : x2 = ⟨![0, (s .inp).frontier, 0, 0, 1], s⟩ := by
    refine Data.ext (funext fun j => ?_) rfl
    match j with
    | 0 | 1 | 2 | 3 | 4 => simp [x1, x2, Data.init, Data.set]
  rw [hx2]
  exact popcount_loop hw1 hn hnOut hb hinpW houtF (s .inp).frontier 0 0 (Nat.zero_add _)

example :
    UniformSolves .standard 5 popcountAllowed popcountSpec
      (fun _ s => 5 * (s .inp).frontier + 6) :=
  popcount_uniform.mapSimulates (.ofHom Basis.additiveHomStandard)

example {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} :
    ¬ UniformSolves .standard 0 (fun _ _ => False)
      (⟨fun _ => True, fun _ _ => True⟩ : ProblemSpec σ) (fun _ _ => 0) := by
  rintro ⟨hadm, -⟩
  have hb : AddressSpaceStore.Bounded (fun _ : ι => AddressSpace.empty 0) :=
    fun _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  obtain ⟨_, h⟩ := hadm _ hb trivial
  exact h

private def fullSig : AddressSpaceSig Unit :=
  fun _ => .readWrite .full

private def singleStore (t : AddressSpace) : AddressSpaceStore Unit :=
  fun _ => t

example :
    (Op.load (σ := fullSig) (B := .standard) (r := 1) 0 () 0).eval 3
      (.init (singleStore (AddressSpace.ofList 4 [9]))) = none := rfl

example :
    ¬ ∃ b, Halts 3 (B := .standard) (r := 1) (σ := fullSig)
      [.op (.load 0 () 0), .halt] (.init (singleStore (AddressSpace.ofList 4 [9])))
      (fun _ => True) b := by
  rintro ⟨b, h⟩
  cases h with
  | op hpc heval =>
    cases hpc
    cases heval
  | halt hpc | jump hpc | branch hpc => cases hpc

example :
    (Op.store (σ := fullSig) (B := .standard) (r := 2) () rfl 0 1).eval 4
      ⟨![0, 4], singleStore (AddressSpace.ofList 2 [0])⟩ = none := rfl

example :
    (Op.addressSpaceLen (σ := fullSig) (B := .standard) (r := 1) 0 ()).eval 3
      (.init (singleStore (AddressSpace.ofList 1 (List.replicate 8 0)))) = none := rfl

example :
    (Op.addressSpaceWidth (σ := fullSig) (B := .standard) (r := 1) 0 ()).eval 3
      (.init (singleStore (AddressSpace.empty 8))) = none := rfl

example :
    ¬ ∃ b, Halts 3 (B := .standard) (r := 1) (σ := fullSig)
      [.op (.grow 0 () rfl), .halt]
      (.init (singleStore (AddressSpace.ofList 1 (List.replicate 7 0))))
      (fun _ => True) b := by
  rintro ⟨b, h⟩
  cases h with
  | op hpc heval =>
    cases hpc
    simp [Op.eval, State.init, Data.init, singleStore, AddressSpace.ofList, Fits] at heval
  | halt hpc | jump hpc | branch hpc => cases hpc

private def growOverwriteShrinkProg : Program fullSig .standard 2 :=
  [ .op (.grow 0 () rfl)
  , .op (.const 1 5)
  , .op (.store () rfl 0 1)
  , .op (.load 1 () 0)
  , .op (.grow 0 () rfl)
  , .op (.store () rfl 0 1)
  , .op (.shrink () rfl)
  , .halt
  ]

example :
    HaltsPeak 4 growOverwriteShrinkProg (.init (singleStore (AddressSpace.empty 4)))
      (fun fin peak => (fin ()).read? 0 = some 5 ∧ peak () = 2 ∧ (fin ()).frontier = 1) 8 := by
  let t0 : AddressSpace := AddressSpace.empty 4
  let t1' : AddressSpace := ⟨4, 1, Function.update (Function.update t0.mem 0 0) 0 5⟩
  let x1 : Data Unit 2 :=
    ((Data.init (singleStore t0)).setAddressSpace () ⟨4, 1, Function.update t0.mem 0 0⟩).set 0 0
  let x2 : Data Unit 2 := x1.set 1 5
  let x3 : Data Unit 2 := x2.setAddressSpace () t1'
  let x4 : Data Unit 2 := x3.set 1 5
  refine .op (x := x1) rfl
    (by simp [Op.eval, x1, t0, State.init, Data.init, singleStore, AddressSpace.empty,
      AddressSpace.push?, Fits]) ?_
  refine .op (x := x2) rfl
    (by simp [Op.eval, x1, x2, t0, Data.init, AddressSpace.empty, Data.put, Fits]) ?_
  refine .op (x := x3) rfl (by simp [Op.eval, x1, x2, x3, t1', t0, Data.init,
    AddressSpace.empty, Data.set, Data.setAddressSpace, AddressSpace.write?, Fits]) ?_
  refine .op (x := x4) rfl (by simp [Op.eval, x1, x2, x3, x4, t1', Data.set, Data.setAddressSpace,
    AddressSpace.read?, Data.put, Fits]) ?_
  let t2' : AddressSpace := ⟨4, 2, Function.update (Function.update t1'.mem 1 0) 1 5⟩
  let x5 : Data Unit 2 := (x4.setAddressSpace () ⟨4, 2, Function.update t1'.mem 1 0⟩).set 0 1
  let x6 : Data Unit 2 := x5.setAddressSpace () t2'
  let x7 : Data Unit 2 := x6.setAddressSpace () ⟨4, 1, Function.update t2'.mem 1 0⟩
  refine .op (x := x5) rfl (by simp [Op.eval, x3, x4, x5, t1', Data.set, Data.setAddressSpace,
    AddressSpace.push?, Fits]) ?_
  refine .op (x := x6) rfl (by simp [Op.eval, x3, x4, x5, x6, t1', t2', Data.set,
    Data.setAddressSpace, AddressSpace.write?, Fits]) ?_
  refine .op (x := x7) rfl
    (by simp [Op.eval, x6, x7, t2', Data.setAddressSpace, AddressSpace.pop?]) ?_
  exact .halt rfl (by simp [x1, x2, x3, x4, x5, x6, x7, t0, t1', t2', State.init, Data.init,
    singleStore, AddressSpace.empty, Data.set, Data.setAddressSpace, AddressSpace.read?])

example {width w : ℕ} (hw : 1 ≤ w) :
    Halts w (B := .standard) (r := 1) (σ := fullSig)
      [.op (.grow 0 () rfl), .halt] (.init (singleStore (AddressSpace.empty width)))
      (fun fin => (fin ()).read? 0 = some 0) 2 := by
  have h1 : Fits w 1 := fits_one (by omega)
  refine .op (x := ((Data.init (singleStore (AddressSpace.empty width))).setAddressSpace ()
      ⟨width, 1, Function.update (fun _ => 0) 0 0⟩).set 0 0) rfl
    (by simp [Op.eval, State.init, Data.init, singleStore, AddressSpace.empty,
      AddressSpace.push?, h1, fits_zero]) ?_
  exact .halt rfl (by simp [Data.set, Data.setAddressSpace, AddressSpace.read?])

example {width w b : ℕ} :
    ¬ Halts w (B := .standard) (r := 1) (σ := fullSig)
      [.op (.grow 0 () rfl), .halt] (.init (singleStore (AddressSpace.empty width)))
      (fun fin => (fin ()).read? 0 = some 1) b := by
  intro h
  cases h with
  | op hpc heval hnext =>
    cases hpc
    obtain ⟨-, _, hpush, rfl⟩ := Op.eval_grow_eq_some.mp heval
    obtain ⟨-, rfl⟩ := AddressSpace.push?_eq_some.mp hpush
    cases hnext with
    | halt _ hpost =>
      simp [State.init, Data.init, singleStore, AddressSpace.empty, Data.set,
        Data.setAddressSpace, AddressSpace.read?] at hpost
    | op hpc | jump hpc | branch hpc => cases hpc
  | halt hpc | jump hpc | branch hpc => cases hpc

example :
    let dirty : AddressSpace := ⟨4, 0, fun _ => 1⟩
    Halts 4 (B := .standard) (r := 1) (σ := fullSig)
      [.op (.grow 0 () rfl), .halt] (.init (singleStore dirty))
      (fun fin => (fin ()).read? 0 = some 0) 2 := by
  intro dirty
  refine .op (x := ((Data.init (singleStore dirty)).setAddressSpace ()
      ⟨4, 1, Function.update (fun _ => 1) 0 0⟩).set 0 0) rfl
    (by simp [Op.eval, State.init, Data.init, singleStore, dirty, AddressSpace.push?, Fits]) ?_
  exact .halt rfl (by simp [Data.set, Data.setAddressSpace, AddressSpace.read?])

example :
    ∃ s', step 1 (B := .standard) (r := 1) (σ := fullSig)
      [.op (.grow 0 () rfl), .halt] (.init (singleStore (AddressSpace.empty 0))) = .next s' ∧
      (s'.data.addressSpaces ()).read? 0 = some 0 :=
  ⟨_, rfl, rfl⟩

example :
    ¬ ∃ b, Halts 4 (B := .standard) (r := 2) (σ := fullSig)
      [.rand 0 1, .halt] (.init (singleStore (AddressSpace.empty 4))) (fun _ => True) b := by
  rintro ⟨b, h⟩
  cases h with
  | halt hpc | op hpc | jump hpc | branch hpc => cases hpc

private def exactSubProg : Program fullSig .exact 2 :=
  [ .op (.const 0 3)
  , .op (.const 1 1)
  , .op (.alu (.bin .sub) 0 ![0, 1])
  , .op (.const 1 0)
  , .op (.store () rfl 1 0)
  , .halt
  ]

private def exactSubSpec : ProblemSpec fullSig where
  pre s := 1 ≤ (s ()).frontier ∧ 2 ≤ (s ()).width
  post _ fin := (fin ()).read? 0 = some 2

example : (exactSubProg.mapSimulates Basis.Simulates.exactStandard).SolvesAt 4 exactSubSpec
    (fun _ => 6) := by
  have hex : exactSubProg.SolvesAt 4 exactSubSpec (fun _ => 6) := by
    rintro s _ ⟨hf, hw⟩
    have h2 : Fits (s ()).width 2 :=
      lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right Nat.two_pos hw)
    let x1 : Data Unit 2 := (Data.init s).set 0 3
    let x2 : Data Unit 2 := x1.set 1 1
    let x3 : Data Unit 2 := x2.set 0 2
    let x4 : Data Unit 2 := x3.set 1 0
    let outBank : AddressSpace :=
      ⟨(s ()).width, (s ()).frontier, Function.update (s ()).mem 0 2⟩
    have hwrite : (s ()).write? 0 2 = some outBank :=
      AddressSpace.write?_eq_some.mpr ⟨hf, h2, rfl⟩
    refine .op (x := x1) rfl (by simp [Op.eval, State.init, Data.init, x1, Data.put, Fits]) ?_
    refine .op (x := x2) rfl (by simp [Op.eval, x1, x2, Data.put, Fits]) ?_
    refine .op (x := x3) rfl
      (by simp [Op.eval, Cslib.WordRAM.StandardOp.evalExact, x1, x2, x3, Data.set, Data.put,
        Fits]) ?_
    refine .op (x := x4) rfl (by simp [Op.eval, x3, x4, Data.put, Fits]) ?_
    refine .op (x := x4.setAddressSpace () outBank) rfl
      (by simp [Op.eval, x1, x2, x3, x4, Data.init, Data.set, hwrite]) ?_
    exact .halt rfl
      (by simpa [exactSubSpec, Data.setAddressSpace] using AddressSpace.read?_write?_self hwrite)
  exact hex.mapSimulates Basis.Simulates.exactStandard

example : ¬ (Op.addressSpaceWidth (σ := fullSig) (B := .exact) (r := 1) 0 ()).ReadsWidth := by
  decide

example : ¬ exactSubProg.ReadsWidth ∧
    ¬ (exactSubProg.mapSimulates Basis.Simulates.exactStandard).ReadsWidth :=
  ⟨by decide, fun h => absurd (Program.readsWidth_of_mapSimulates .exactStandard h) (by decide)⟩

example : (Op.alu (σ := fullSig) (B := .exact) (r := 1) .width 0 Fin.elim0).ReadsWidth ∧
    Program.ReadsWidth [.op (.alu (σ := fullSig) (B := .exact) (r := 1) .width 0 Fin.elim0)] ∧
    ¬ ((Op.alu (σ := fullSig) (B := .exact) (r := 2) (.bin .sub) 0 ![0, 1]).mapSimulates
      .exactStandard).ReadsWidth :=
  ⟨by decide, by decide, fun h => absurd (Op.readsWidth_of_mapSimulates .exactStandard h)
    (by decide)⟩

example {w w' : ℕ} {x y : Data Unit 1} (hw : w ≤ w')
    (h : (Op.addressSpaceWidth (σ := fullSig) (B := .exact) (r := 1) 0 ()).eval w x = some y) :
    (Op.addressSpaceWidth (σ := fullSig) (B := .exact) (r := 1) 0 ()).eval w' x = some y :=
  Op.eval_mono_width (by decide) h hw

end CslibFrontierTests.WordRAMAddressSpaceCPU
