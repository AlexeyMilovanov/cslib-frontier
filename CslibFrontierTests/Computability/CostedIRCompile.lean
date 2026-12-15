/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.CostedIR.Turing
import CslibFrontier.Computability.CostedIR.WordRAM.Compile.Ops
import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Realize
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic

/-!
# Checked clients and uniform algorithm pilots for `CostedIR` compilation

This file is a `module` client with ordinary imports: every check is an `example` (zero public
declarations). The examples exercise `WordRAM/Compile/{ListOps,Core,Ops,Loops}.lean`,
`WordRAM/Compile.lean`, and `CostedIR/Turing.lean`:

1. **Scalar composite with a `by realize` `Memory.Prog` op:**
   composes `compile_letE`, `compile_op`, `compile_pair`, `compile_fst`, `compile_snd`,
   `compile_mulK`, `compile_some`, `compile_caseOpt`, `compile_inl`, `compile_caseSum`,
   `compile_ite`, `compile_lt`, `compile_add`, `compile_nat`, and `compile_var` into a checked
   `CompileSpec` and executes it on a concrete initial `Data` state (`n = 2`, result `8`).
2. **`ListOps` routines (`loadInputListCode`, `revIntoCode`, `revTakeIntoCode`):**
   loads `[3, 7]` from `Data.init [3, 7]` and checks reversal (`[7, 3]`) and bounded reverse-take
   of `1` (`[3]`).
3. **Non-loop list constructors (`caseList`, `cons`, `len`):**
   composes `compile_caseList`, `compile_cons`, `compile_len`, `compile_add`, `compile_nat`, and
   `compile_var` into `CompileSpec` and executes it from `loadInputListCode` on `[3, 7]`
   (result `5`).
4. **Persistent map contracts (`mEmpty`, `mSet`, `mGet`):**
   composes `compile_mEmpty`, `compile_mSet`, and `compile_mGet` into a checked `CompileSpec`
   through `Compile/Ops.lean`'s public module boundary.
5. **Flat `compileNatProgram` wrapper with a `by realize` op:**
   packages `eScalar` into a flat deterministic width-blind `WordRAM.Program .standard` via
   `compileNatProgram_uniformComputableInTime`.
6. **Popcount at logarithmic word width (`foldrB` + `List.map Bool.toNat`):**
   compiles one fixed unclamped `foldrB` expression to logarithmic-width
   `WordRAM.UniformComputableInPolyTime .standard` and transfers to
   `Turing.MultiTapeTM.ComputableInPolyTime`.
7. **Element distinctness (`whileB` + `caseList` + `anyB`):**
   compiles one fixed nested loop expression to quadratic `WordRAM.UniformDecidableInTime .standard`
   at `listInputBitWidth xs ≤ w` via `compileListProgram_uniformDecidableInTime.mono` and transfers
   to `Turing.MultiTapeTM.ComputableInPolyTime`.
8. **`by realize` `Memory.Prog` op inside runtime `whileB` and Turing transfer:**
   lifts the `by realize` arena-allocating op into both `eScalar` and a runtime-bounded `whileB` +
   `caseList` loop `eLoopOp` over arbitrary `List ℕ`, compiling to flat width-blind
   `WordRAM.Program .standard` and `Turing.MultiTapeTM.ComputableInPolyTime`.
9. **Unclamped `take`, `appendL`, `mapB`, `findB` composite:**
   exercises unclamped list combinators end-to-end on arbitrary `List ℕ` inputs into
   `Turing.MultiTapeTM.ComputableInPolyTime`.
10. **Persistent AVL map compilation (`UniformOrdFamily.nat` + `toMapOpsRealization`):**
    compiles `.mSet` + `.mGet` over `.map 16 .nat .nat` through the public module interface of
    `PersistentMap.Realize`, certifying `IsRandFree`, `¬ReadsWidth`,
    `MapOpsRealization.CodeSizeBounded`, `ComputesInTime`, the width and arena-headroom guards
    at fixed `w = 64` on `n = 42`, and evaluation `43`.
-/

set_option linter.privateModule false

open Cslib Cslib.Computability.CostedIR Cslib.DataStructure Cslib.WordRAM
  Cslib.WordRAM.Realization

/-! ## Shared Test Fixtures -/

private abbrev S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }

private abbrev O₀ : OpSig Empty :=
  { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }

private abbrev OI₀ : OpsInterp S₀ O₀ := { eval := fun o => o.elim }

private def BRep₀ (w : ℕ) : BaseRepr S₀ w :=
  { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
    unique := fun {b} => b.elim }

private def R₀ := UniformOpsRealization.empty (inferInstanceAs (IsEmpty Empty)) OI₀ BRep₀

private def M₀ := MapOpsRealization.empty OI₀ BRep₀

private theorem hO₀ : OI₀.SizeHonest := fun o => o.elim

private theorem hord₀ : LawfulMapEqFamily OI₀ (fun _ => none) := fun _ _ h => absurd h (by simp)

private theorem hresp₀ : OpsMapCompatible OI₀ (fun _ => none) :=
  OpsMapCompatible.of_mapFree OI₀ (fun _ => none) fun o => o.elim

private theorem hOpValid₀ : OpsMapValid OI₀ (fun _ => none) BRep₀ :=
  OpsMapValid.of_mapFree OI₀ (fun _ => none) BRep₀ fun o => o.elim

private theorem foldrAdd_costAt (xs : List ℕ) (acc : ℕ) :
    foldrCostAt (fun x a => x + a) (fun _ _ => 3) acc xs = 4 * xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons _ tl ih =>
    simp only [foldrCostAt, List.length_cons, ih]
    omega

private theorem findCostAt_const_le (c : ℕ) (pVal : ℕ → Bool) (tl : List ℕ) :
    findCostAt pVal (fun _ => c) tl ≤ (c + 1) * tl.length := by
  induction tl with
  | nil => simp [findCostAt]
  | cons _ rest ih =>
    simp only [findCostAt, List.length_cons]
    split <;> nlinarith

/-! ## 1. Scalar Composite with a `by realize` `Memory.Prog` Op -/

private abbrev O_inc : OpSig Empty :=
  { Op := Unit, dom := fun _ => .nat, cod := fun _ => .nat, cost := fun _ => 1 }

private abbrev OI_inc : OpsInterp S₀ O_inc := { eval := fun _ n => n + 1 }

private def eScalar : Expr O_inc [.nat] .nat :=
  .letE (.op () .v0)
    (.letE (.pair .v0 (.mulK 2 .v1))
      (.caseOpt (.some (.fst .v0)) (.nat 0)
        (.caseSum (.inl (.add .v0 (.snd .v1)))
          (.ite (.lt .v0 (.nat 10)) (.add .v0 (.nat 1)) .v0)
          .v0)))

private theorem incUniformOps : ∃ r, Nonempty (UniformOpsRealization OI_inc BRep₀ r) := by
  let prog : Unit → ℕ → Memory.Prog ℕ := fun _ d => do
    let p ← Memory.allocDirty 1
    Memory.write p (d + 1)
    Memory.read p
  let safe : Unit → ℕ → ℕ → Memory.State → Prop := fun _ w d s =>
    Fits w (d + 1) ∧ Fits w (s.frontier + 1)
  have hreal : ∀ o : O_inc.Op, Realizes .exact (prog o)
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ))
      (safe o) (fun _ _ => 0) := fun _ => by
    realize
    · exact h.2.of_le (by omega)
    · exact h.1
  refine UniformOpsRealization.ofRealizesExact OI_inc BRep₀ prog safe (fun _ _ _ => 0) 4 1 hreal ?_
  intro w _ s ptr a W _ _ haFits hW ⟨hptr, _⟩ hSp
  subst hptr
  have hbit : RAM.bitLength (ptr + 1) ≤ W + 1 :=
    (RAM.bitLength_add_le_max ptr 1).trans (by
      have h1 : RAM.bitLength 1 = 1 := rfl
      have hle : RAM.bitLength ptr ≤ W := haFits
      have hge : 1 ≤ RAM.bitLength ptr := RAM.one_le_bitLength ptr
      omega)
  have hfitA1 : Fits w (ptr + 1) := fits_of_bitLength_le (hbit.trans hW)
  have hfitF1 : Fits w (s.frontier + 1) := hSp.of_le (by omega)
  simp only [prog, memoryCost, Memory.spec, Memory.allocDirty, Memory.write, Memory.read,
    StateTransitionSpec.totalCost, StateTransitionSpec.clientHistory,
    StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
    StateTransitionSpec.runClient, StateTransitionSpec.ofFn, StateTransitionSpec.ValidHistory,
    Memory.charge, Memory.step, Memory.valid, PFunctor.FreeM.lift, Bind.bind,
    PFunctor.FreeM.bind, Pure.pure, O_inc, Function.update_self]
  exact ⟨⟨hfitA1, hfitF1⟩, ⟨hfitF1, ⟨Nat.lt_succ_self _, hfitA1⟩, Nat.lt_succ_self _, trivial⟩,
    by omega, ⟨le_rfl, Nat.le_succ _, fun _ ha => Function.update_of_ne (by omega) _ _⟩,
    by omega, ⟨rfl, hfitA1⟩⟩

private theorem hO_inc : OI_inc.SizeHonest := fun _ a W ha =>
  (RAM.bitLength_add_le_max a 1).trans (by
    have h1 : RAM.bitLength 1 = 1 := rfl
    have hle : RAM.bitLength a ≤ W := ha
    have hge : 1 ≤ RAM.bitLength a := RAM.one_le_bitLength a
    change _ ≤ W + 1
    omega)

private theorem hord_inc : LawfulMapEqFamily OI_inc (fun _ => none) :=
  fun _ _ h => absurd h (by simp)

private theorem hresp_inc : OpsMapCompatible OI_inc (fun _ => none) :=
  OpsMapCompatible.of_mapFree OI_inc (fun _ => none) fun _ => ⟨rfl, rfl⟩

private theorem hOpValid_inc : OpsMapValid OI_inc (fun _ => none) BRep₀ :=
  OpsMapValid.of_mapFree OI_inc (fun _ => none) BRep₀ fun _ => rfl

private theorem hu_eScalar : UsesKeyOrd (fun _ => none) eScalar :=
  ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, ⟨⟨trivial, trivial⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩

private theorem eScalar_spec {rOp : ℕ} (R : UniformOpsRealization OI_inc BRep₀ rOp)
    (hu : UsesKeyOrd (fun _ => none) eScalar) :
    let M := MapOpsRealization.empty OI_inc BRep₀
    let totalSlots := 1 + eScalar.regSlots
    let env : RegEnv (B := Empty) [.nat] (totalRegs rOp 7 totalSlots) :=
      RegEnv.cons (slotReg 0 (by omega)) RegEnv.nil
    CompileSpec R M eScalar hu env 1 le_rfl := by
  let M := MapOpsRealization.empty OI_inc BRep₀
  exact compile_letE R M hord_inc hresp_inc _ _ hu _ 1 le_rfl
    (compile_op R M hO_inc hord_inc hresp_inc hOpValid_inc () .v0 hu.left _ 1 _
      (compile_var R M .zero _ _ 1 _))
    (compile_letE R M hord_inc hresp_inc _ _ hu.right _ 2 _
      (compile_pair R M .v0 (.mulK 2 .v1) _ _ 2 _
        (compile_var R M .zero _ _ 2 _)
        (compile_mulK R M 2 .v1 _ _ 3 _ (compile_var R M (.succ .zero) _ _ 3 _)))
      (compile_caseOpt R M hord_inc hresp_inc _ _ _ _ _ 3 _
        (compile_some R M (.fst .v0) _ _ 3 _
          (compile_fst R M .v0 _ _ 3 _ (compile_var R M .zero _ _ 3 _)))
        (compile_nat R M 0 _ _ 3 _)
        (compile_caseSum R M hord_inc hresp_inc _ _ _ _ _ 4 _
          (compile_inl R M (.add .v0 (.snd .v1)) _ _ 4 _
            (compile_add R M .v0 (.snd .v1) _ _ 4 _
              (compile_var R M .zero _ _ 4 _)
              (compile_snd R M .v1 _ _ 5 _ (compile_var R M (.succ .zero) _ _ 5 _))))
          (compile_ite R M _ _ _ _ _ 5 _
            (compile_lt R M .v0 (.nat 10) _ _ 5 _
              (compile_var R M .zero _ _ 5 _)
              (compile_nat R M 10 _ _ 6 _))
            (compile_add R M .v0 (.nat 1) _ _ 5 _
              (compile_var R M .zero _ _ 5 _)
              (compile_nat R M 1 _ _ 6 _))
            (compile_var R M .zero _ _ 5 _))
          (compile_var R M .zero _ _ 5 _))))

/-- Executing `eScalar_spec` on a concrete initial `Data` state (`n = 2`) yields deterministic,
width-blind compiled code producing `8` in `rRes` with `CompilePost`. -/
example :
    ∃ (rOp : ℕ) (R : UniformOpsRealization OI_inc BRep₀ rOp)
      (hu : UsesKeyOrd (fun _ => none) eScalar),
      let M := MapOpsRealization.empty OI_inc BRep₀
      let totalSlots := 1 + eScalar.regSlots
      let env : RegEnv (B := Empty) [.nat] (totalRegs rOp 7 totalSlots) :=
        RegEnv.cons (slotReg 0 (by omega)) RegEnv.nil
      let h : 1 + eScalar.regSlots ≤ totalSlots := le_rfl
      ¬(compileExpr R M eScalar hu env 1 h).ReadsWidth ∧
        (compileExpr R M eScalar hu env 1 h).IsRandFree ∧
        ∃ (w : ℕ) (x y : Data (totalRegs rOp 7 totalSlots)),
          ExecWithin w (compileExpr R M eScalar hu env 1 h) x y
            (compileTimeFactor R M * eScalar.costAt OI_inc (.cons 2 .nil)) ∧
          CompilePost R M eScalar w (RAM.bitLength 2) x y (.cons 2 .nil) ∧
          y.regs rRes = 8 := by
  obtain ⟨rOp, ⟨R⟩⟩ := incUniformOps
  let M := MapOpsRealization.empty OI_inc BRep₀
  have hu : UsesKeyOrd (fun _ => none) eScalar :=
    ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, ⟨⟨trivial, trivial⟩,
      ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩
  let totalSlots := 1 + eScalar.regSlots
  let env : RegEnv (B := Empty) [.nat] (totalRegs rOp 7 totalSlots) :=
    RegEnv.cons (slotReg 0 (by omega)) RegEnv.nil
  let w : ℕ :=
    max (eScalar.widthAt OI_inc (RAM.bitLength 2) (.cons 2 .nil))
      (1 + compileSpaceFactor R M * eScalar.costAt OI_inc (.cons 2 .nil) + 4)
  let x : Data (totalRegs rOp 7 totalSlots) :=
    (((Data.init []).set rHp 1).set rOne 1).set (slotReg 0 (by omega)) 2
  have h2 : Fits w 2 := fits_of_bitLength_le (by
    have hbl2 : RAM.bitLength 2 = 2 := rfl
    have h4 : 4 ≤ w := le_trans (by omega) (le_max_right ..)
    omega)
  have h1 : Fits w 1 := h2.of_le (by omega)
  have hbdd : x.Bounded w :=
    (((Data.Bounded.init (⟨fits_zero w, by simp⟩ : InputFits w [])).set h1).set h1).set h2
  have hneS : ∀ (i : Fin (totalRegs rOp 7 totalSlots)), i.val < 10 →
      i ≠ slotReg 0 (by omega) := fun _ hi => lt_ten_ne_slot hi 0 (by omega)
  have hxHp : x.regs rHp = 1 := by
    simp only [x, Data.set_regs, Function.update_of_ne (hneS rHp (by simp)),
      Function.update_of_ne (show (rHp : Fin _) ≠ rOne by simp [rHp, rOne, Fin.ext_iff]),
      Function.update_self]
  have hxZ : x.regs rZero = 0 := by
    simp only [x, Data.set_regs, Data.init, Function.update_of_ne (hneS rZero (by simp)),
      Function.update_of_ne (show (rZero : Fin _) ≠ rOne by simp [rZero, rOne, Fin.ext_iff]),
      Function.update_of_ne (show (rZero : Fin _) ≠ rHp by simp [rZero, rHp, Fin.ext_iff])]
  have hxO : x.regs rOne = 1 := by
    simp only [x, Data.set_regs, Function.update_of_ne (hneS rOne (by simp)),
      Function.update_self]
  have hrep : EnvRep OI_inc (fun _ => none) (BRep₀ w) (x.regs rHp) x.mem env x.regs
      (Env.cons (t := .nat) 2 .nil) :=
    EnvRep.cons (t := .nat) (a := 2) (env := RegEnv.nil (B := Empty)) (ρ := Env.nil)
      (by simp only [ValRep, x, Data.set_regs, Function.update_self]; exact ⟨trivial, h2⟩)
      trivial (fun {_} v => nomatch v)
  have hSp : Fits w
      (x.regs rHp + compileSpaceFactor R M * eScalar.costAt OI_inc (.cons 2 .nil)) := by
    rw [hxHp]
    exact lt_of_le_of_lt (le_trans (by omega) (le_max_right ..)) Nat.lt_two_pow_self
  obtain ⟨y, hy, hpost⟩ := eScalar_spec R hu w (RAM.bitLength 2) x (.cons 2 .nil)
    (RegEnv.Below.cons (env := RegEnv.nil (B := Empty)) (fun {_} v => nomatch v) (by omega)
      Nat.zero_lt_one)
    hbdd (by omega) hxZ hxO ⟨trivial, trivial⟩ ⟨le_rfl, trivial⟩ hrep (le_max_left ..) hSp
  rcases hpost with ⟨v', hpf, hsp, hwfv, heq, hfv, hrepY, hmv⟩
  have hv8 : v' = 8 := by
    have heval : eScalar.eval OI_inc (.cons 2 .nil) = 8 := rfl
    rw [heval] at heq
    exact heq
  exact ⟨rOp, R, hu,
    compileExpr_not_readsWidth R M eScalar hu env 1 le_rfl,
    compileExpr_isRandFree R M eScalar hu env 1 le_rfl,
    w, x, y, hy, ⟨v', hpf, hsp, hwfv, heq, hfv, hrepY, hmv⟩, by subst hv8; exact hrepY.1⟩

/-! ## 2. `ListOps` Subroutines (`loadInputListCode`, `revIntoCode`, `revTakeIntoCode`) -/

/-- Loading `[3, 7]` via `loadInputListCode`, reversing via `revIntoCode` gives `[7, 3]`, and
bounded reverse-take of `1` via `revTakeIntoCode` gives `[3]`. -/
example :
    (∃ yRev : Data (totalRegs 0 0 0),
      ExecWithin 16 (ram[ ⟪loadInputListCode rHp rTmp0 rTmp1 rTmp2 rTmp3 rTmp4 rZero rOne⟫;
        rTmp5 ← #0;
        ⟪revIntoCode rHp rTmp0 rTmp5 rTmp1 rTmp2 rTmp3 rZero rOne⟫ ])
        (Data.init [3, 7]) yRev (19 * 2 + 7 + (1 + (20 * 2 + 2))) ∧
      ValRep (BRep₀ 16) (yRev.regs rHp) yRev.mem (.list .nat) [7, 3] (yRev.regs rTmp5)) ∧
    (∃ yTake : Data (totalRegs 0 0 0),
      ExecWithin 16 (ram[ ⟪loadInputListCode rHp rTmp0 rTmp1 rTmp2 rTmp3 rTmp4 rZero rOne⟫;
        rTmp5 ← #0; rTmp4 ← #1;
        ⟪revTakeIntoCode rHp rTmp0 rTmp4 rTmp5 rTmp1 rTmp2 rTmp3 rZero rOne⟫ ])
        (Data.init [3, 7]) yTake (19 * 2 + 7 + (1 + (1 + (23 * 1 + 6)))) ∧
      ValRep (BRep₀ 16) (yTake.regs rHp) yTake.mem (.list .nat) [3] (yTake.regs rTmp5)) := by
  have hin : InputFits 16 [3, 7] := ⟨by decide, fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide⟩
  obtain ⟨xL, heL, hxLhp, hxLz, hxLo, hxLrep⟩ :=
    loadInputListCode_execWithin (r := totalRegs 0 0 0) (BRep := BRep₀ 16)
      rHp rTmp0 rTmp1 rTmp2 rTmp3 rTmp4 rZero rOne (by decide) [3, 7] hin (by decide)
  let x1 : Data (totalRegs 0 0 0) := xL.set rTmp5 0
  have he1 : ExecWithin (B := .standard) 16 (ram[ rTmp5 ← #0 ]) xL x1 1 :=
    (Exec.const (fits_zero 16)).within
  have hx1hp : x1.regs rHp = 9 := by simpa [x1, Data.set_regs] using hxLhp
  have hx1z : x1.regs rZero = 0 := by simpa [x1, Data.set_regs] using hxLz
  have hx1o : x1.regs rOne = 1 := by simpa [x1, Data.set_regs] using hxLo
  have hx1src : x1.regs rTmp0 = xL.regs rTmp0 := by simp [x1, Data.set_regs]
  obtain ⟨yRev, heRev, -, -, -, -, hyRevRep, -⟩ :=
    revIntoCode_execWithin (BRep := BRep₀ 16) (P := fun _ _ _ _ => True)
      (fun _ _ _ => trivial) rHp rTmp0 rTmp5 rTmp1 rTmp2 rTmp3 rZero rOne (by decide) x1
      (by omega) hx1z hx1o (by simpa [x1, hx1hp, hx1src] using hxLrep)
      (by simpa [ValRep, x1, Data.set_regs] using ListRep.nil)
      (by simp [ListMapValid]) (by simp [ListMapValid]) (by rw [hx1hp]; decide) (by decide)
  let x2 : Data (totalRegs 0 0 0) := x1.set rTmp4 1
  have he2 : ExecWithin (B := .standard) 16 (ram[ rTmp4 ← #1 ]) x1 x2 1 :=
    (Exec.const (w := 16) (by decide)).within
  have hx2hp : x2.regs rHp = 9 := by simpa [x2, Data.set_regs] using hx1hp
  have hx2z : x2.regs rZero = 0 := by simpa [x2, Data.set_regs] using hx1z
  have hx2o : x2.regs rOne = 1 := by simpa [x2, Data.set_regs] using hx1o
  have hx2src : x2.regs rTmp0 = xL.regs rTmp0 := by simpa [x2, Data.set_regs] using hx1src
  obtain ⟨yTake, heTake, -, -, -, -, -, hyTakeRep, -⟩ :=
    revTakeIntoCode_execWithin (BRep := BRep₀ 16) (P := fun _ _ _ _ => True)
      (fun _ _ _ => trivial) (k := 1) rHp rTmp0 rTmp4 rTmp5 rTmp1 rTmp2 rTmp3 rZero rOne
      (by decide) x2 (by omega) hx2z hx2o (by simp [x2, Data.set_regs]) (by decide)
      (by simpa [x2, x1, hx2hp, hx2src] using hxLrep)
      (by simpa [ValRep, x2, x1, Data.set_regs] using ListRep.nil)
      (by simp [ListMapValid]) (by simp [ListMapValid]) (by rw [hx2hp]; decide) (by decide)
  exact ⟨⟨yRev, ExecWithin.seq heL (ExecWithin.seq he1 heRev), by simpa using hyRevRep⟩,
    ⟨yTake, ExecWithin.seq heL (ExecWithin.seq he1 (ExecWithin.seq he2 heTake)),
      by simpa using hyTakeRep⟩⟩

/-! ## 3. Non-Loop List Constructors (`caseList`, `cons`, `len`) -/

private def eListStep : Expr O₀ [.list .nat] .nat :=
  .caseList .v0 (.nat 0) (.add .v0 (.len (.cons .v0 .v1)))

/-- Composing `compile_caseList`, `compile_cons`, `compile_len`, `compile_add`, `compile_nat`, and
`compile_var` compiles `eListStep` and executes it on `[3, 7]` loaded via `loadInputListCode` to
produce `3 + 2 = 5` in `rRes`. -/
example :
    let totalSlots := 1 + eListStep.regSlots
    let r := totalRegs 4 7 totalSlots
    let env : RegEnv (B := Empty) [.list .nat] r :=
      RegEnv.cons (slotReg 0 (by omega)) RegEnv.nil
    let hu : UsesKeyOrd (fun _ => none) eListStep :=
      ⟨trivial, trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
    ∃ xLoaded yEval : Data r,
      ExecWithin 16
        (loadInputListCode rHp (slotReg 0 (by omega)) rTmp1 rTmp2 rTmp3 rTmp4 rZero rOne)
        (Data.init [3, 7]) xLoaded (19 * 2 + 7) ∧
      ExecWithin 16 (compileExpr R₀ M₀ eListStep hu env 1 le_rfl) xLoaded yEval
        (compileTimeFactor R₀ M₀ * eListStep.costAt OI₀ (.cons [3, 7] .nil)) ∧
      yEval.regs rRes = 5 := by
  let totalSlots := 1 + eListStep.regSlots
  let r := totalRegs 4 7 totalSlots
  let s0 : Fin r := slotReg 0 (by omega)
  let env : RegEnv (B := Empty) [.list .nat] r := RegEnv.cons s0 RegEnv.nil
  let hu : UsesKeyOrd (fun _ => none) eListStep :=
    ⟨trivial, trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
  have hin : InputFits 16 [3, 7] := ⟨by decide, fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide⟩
  obtain ⟨xLoaded, heLoaded, hxHp, hxZ, hxO, hxRep⟩ :=
    loadInputListCode_execWithin (BRep := BRep₀ 16)
      rHp s0 rTmp1 rTmp2 rTmp3 rTmp4 rZero rOne (by decide) [3, 7] hin (by decide)
  have hspec : CompileSpec R₀ M₀ eListStep hu env 1 le_rfl :=
    compile_caseList R₀ M₀ hord₀ hresp₀ .v0 (.nat 0) (.add .v0 (.len (.cons .v0 .v1))) hu env 1
      le_rfl (compile_var R₀ M₀ .zero _ env 1 _) (compile_nat R₀ M₀ 0 _ env 1 _)
      (compile_add R₀ M₀ .v0 (.len (.cons .v0 .v1)) _ _ 3 _
        (compile_var R₀ M₀ .zero _ _ 3 _)
        (compile_len R₀ M₀ (.cons .v0 .v1) _ _ 4 _
          (compile_cons R₀ M₀ .v0 .v1 _ _ 4 _
            (compile_var R₀ M₀ .zero _ _ 4 _)
            (compile_var R₀ M₀ (.succ .zero) _ _ 5 _))))
  have hfit : Env.Fits S₀ 4 (Env.cons (t := .list .nat) [3, 7] .nil) :=
    ⟨⟨by decide, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp only [Ty.Fits] <;> decide⟩, trivial⟩
  have hSp : Fits 16
      (xLoaded.regs rHp +
        compileSpaceFactor R₀ M₀ *
          eListStep.costAt OI₀ (Env.cons (t := .list .nat) [3, 7] .nil)) := by
    rw [hxHp]
    have hS : compileSpaceFactor R₀ M₀ = 6 := rfl
    rw [hS]
    simp only [eListStep, Expr.costAt, Expr.eval, Expr.v0, Expr.v1, Env.get, List.length_cons,
      List.length_nil]
    decide
  obtain ⟨yEval, heEval, v', -, -, -, heq, -, hrepY, -⟩ :=
    hspec 16 4 xLoaded (Env.cons (t := .list .nat) [3, 7] .nil)
      (RegEnv.Below.cons (env := RegEnv.nil (B := Empty)) (fun {_} v => nomatch v) (by omega)
        Nat.zero_lt_one)
      (heLoaded.bounded (Data.Bounded.init hin)) (by omega) hxZ hxO
      ⟨by intro _ _; trivial, trivial⟩ hfit
      (EnvRep.cons (t := .list .nat) (a := [3, 7]) (env := RegEnv.nil (B := Empty)) (ρ := Env.nil)
        hxRep (by simp [ValMapValid, ListMapValid]) (fun {_} v => nomatch v))
      (by decide) hSp
  have hv5 : v' = 5 := by
    have heval : eListStep.eval OI₀ (Env.cons (t := .list .nat) [3, 7] .nil) = 5 := rfl
    rw [heval] at heq
    exact heq
  exact ⟨xLoaded, yEval, heLoaded, heEval, by subst hv5; exact hrepY.1⟩

/-! ## 4. Persistent Map Contract Composition (`mEmpty`, `mSet`, `mGet`) -/

/-- The public `compile_mEmpty`, `compile_mSet`, and `compile_mGet` contracts compose through the
`Compile/Ops.lean` module boundary for any `MapOpsRealization` providing `.nat` key order. -/
example {keyOrd : (k : Ty Empty) → Option (MapKeyOrd O₀ k)} {rMap : ℕ}
    (M : MapOpsRealization OI₀ BRep₀ keyOrd rMap)
    (ord : MapKeyOrd O₀ .nat) (hko : keyOrd .nat = some ord)
    (hord : LawfulMapEqFamily OI₀ keyOrd) :
    let e : Expr O₀ [] (.opt .nat) :=
      .mGet ord.eqE ord.ltE (.mSet ord.eqE ord.ltE (.mEmpty (cap := 4)) (.nat 1) (.nat 42)) (.nat 1)
    ∃ (hu : UsesKeyOrd keyOrd e),
      CompileSpec R₀ M e hu RegEnv.nil 0 le_rfl := by
  have hresp : OpsMapCompatible OI₀ keyOrd :=
    OpsMapCompatible.of_mapFree OI₀ keyOrd fun o => o.elim
  let e : Expr O₀ [] (.opt .nat) :=
    .mGet ord.eqE ord.ltE (.mSet ord.eqE ord.ltE (.mEmpty (cap := 4)) (.nat 1) (.nat 42)) (.nat 1)
  have hu : UsesKeyOrd keyOrd e :=
    ⟨⟨ord, hko, rfl, rfl⟩, rfl, rfl,
      ⟨⟨ord, hko, rfl, rfl⟩, rfl, rfl, ⟨by simp [hko], rfl, rfl⟩, trivial, trivial⟩, trivial⟩
  refine ⟨hu, compile_mGet R₀ M hord hresp ord.eqE ord.ltE _ (.nat 1) hu RegEnv.nil 0 le_rfl ?_ ?_⟩
  · exact compile_mSet R₀ M hord hresp ord.eqE ord.ltE .mEmpty (.nat 1) (.nat 42)
      hu.right.right.right.left RegEnv.nil 0 _
      (compile_mEmpty R₀ M _ RegEnv.nil 0 _)
      (compile_nat R₀ M 1 _ RegEnv.nil 1 _)
      (compile_nat R₀ M 42 _ RegEnv.nil 2 _)
  · exact compile_nat R₀ M 1 _ RegEnv.nil 1 _

/-! ## 5. Flat `compileNatProgram` Wrapper with a `by realize` Op -/

/-- `compileNatProgram` packages `eScalar` (carrying a `by realize` op) into a flat, deterministic,
width-blind `WordRAM.Program .standard` with `compileNatProgram_uniformComputableInTime`. -/
example :
    ∃ (rOp : ℕ) (R : UniformOpsRealization OI_inc BRep₀ rOp)
      (hu : UsesKeyOrd (fun _ => none) eScalar),
      let M := MapOpsRealization.empty OI_inc BRep₀
      ¬(compileNatProgram R M eScalar hu).ReadsWidth ∧
        (compileNatProgram R M eScalar hu).IsRandFree ∧
        UniformComputableInTime .standard (fun n : ℕ => eScalar.eval OI_inc (.cons n .nil))
          (fun _ n => [n])
          (fun n _ => compileTimeFactor R M * eScalar.costAt OI_inc (.cons n .nil) + 5)
          (fun n w => eScalar.widthAt OI_inc (RAM.bitLength n) (.cons n .nil) ≤ w ∧
            Fits w (2 + compileSpaceFactor R M * eScalar.costAt OI_inc (.cons n .nil))) := by
  obtain ⟨rOp, ⟨R⟩⟩ := incUniformOps
  let M := MapOpsRealization.empty OI_inc BRep₀
  exact ⟨rOp, R, hu_eScalar,
    compileNatProgram_not_readsWidth R M eScalar hu_eScalar,
    compileNatProgram_isRandFree R M eScalar hu_eScalar,
    compileNatProgram_uniformComputableInTime R M hO_inc hord_inc hresp_inc hOpValid_inc eScalar
      hu_eScalar⟩

/-! ## 6. Popcount at Logarithmic Word Width (`foldrB` + `List.map Bool.toNat`) -/

private def ePop : Expr O₀ [.list .nat] .nat := .foldrB .v0 (.nat 0) (.add .v0 .v1)

private theorem ePop_fold_eval (ys : List Bool) (acc : ℕ) :
    (ys.map Bool.toNat).foldr (fun x a => x + a) acc = ys.count true + acc := by
  induction ys generalizing acc with
  | nil => simp
  | cons b tl ih =>
    rw [List.map_cons, List.foldr_cons, ih]
    cases b
    · simp
    · simp; omega

private theorem ePop_eval (bs : List Bool) :
    ePop.eval OI₀ (.cons (bs.map Bool.toNat) .nil) = bs.count true := by
  simpa only [ePop, Expr.eval, Expr.v0, Expr.v1, Env.get, Nat.add_zero] using ePop_fold_eval bs 0

private theorem ePop_cost (bs : List Bool) :
    ePop.costAt OI₀ (.cons (bs.map Bool.toNat) .nil) ≤ 4 * bs.length + 3 := by
  have hlen : (bs.map Bool.toNat).length = bs.length := List.length_map ..
  have h0 : RAM.bitLength 0 = 1 := rfl
  simp only [ePop, Expr.costAt, Expr.eval, Expr.v0, Expr.v1, Env.get, h0, foldrAdd_costAt, hlen]
  omega

private theorem ePop_width_fold (W : ℕ) (ys : List Bool) (acc : ℕ)
    (hW : RAM.bitLength (ys.count true + acc) ≤ W) :
    foldrWidthAt (fun x a => x + a) (fun W' x a => max W' (RAM.bitLength (x + a)))
      W acc (ys.map Bool.toNat) ≤ W := by
  induction ys generalizing acc with
  | nil => exact le_rfl
  | cons b tl ih =>
    have hsub : tl.count true + acc ≤ (b :: tl).count true + acc := by cases b <;> simp
    have hsumEq : b.toNat + (tl.count true + acc) = (b :: tl).count true + acc := by
      cases b
      · simp
      · simp; omega
    rw [List.map_cons, foldrWidthAt]
    simp only [ePop_fold_eval, hsumEq]
    exact max_le (ih acc ((RAM.bitLength_mono hsub).trans hW)) hW

private theorem ePop_width (bs : List Bool) :
    ePop.widthAt OI₀ (listInputBitWidth (bs.map Bool.toNat)) (.cons (bs.map Bool.toNat) .nil) ≤
      1 * (Nat.log 2 bs.length + 1) := by
  rw [listInputBitWidth_map_toNat, Nat.one_mul]
  have h0 : RAM.bitLength 0 = 1 := rfl
  have hbl : RAM.bitLength (bs.count true + 0) ≤ Nat.log 2 bs.length + 1 := by
    simpa only [Nat.add_zero, RAM.bitLength] using RAM.bitLength_mono (List.count_le_length)
  have hmax : max (Nat.log 2 bs.length + 1) (max (Nat.log 2 bs.length + 1) (RAM.bitLength 0)) =
      Nat.log 2 bs.length + 1 := by
    rw [h0]
    omega
  simp only [ePop, Expr.widthAt, Expr.eval, Expr.v0, Expr.v1, Env.get, hmax, max_self]
  exact ePop_width_fold (Nat.log 2 bs.length + 1) bs 0 hbl

/-- One fixed unclamped `foldrB` expression computes `bs.count true` for every bitstring
`bs : List Bool` with width annotation at most `Nat.log 2 bs.length + 1`, compiling to
logarithmic-width `WordRAM.UniformComputableInPolyTime .standard` over `List.map Bool.toNat` and
transferring to `Turing.MultiTapeTM.ComputableInPolyTime`. -/
example :
    WordRAM.UniformComputableInPolyTime .standard
      (fun bs : List Bool => bs.count true) (fun _ => List.map Bool.toNat) List.length ∧
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun bs : List Bool => bs.count true)
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := by
  have hu : UsesKeyOrd (fun _ => none) ePop := ⟨trivial, trivial, ⟨trivial, trivial⟩⟩
  have hCPoly : PolynomiallyBounded (fun n => 4 * n + 3) :=
    ((PolynomiallyBounded.const 4).mul PolynomiallyBounded.id).add (.const 3)
  have hram := compileBitListProgram_uniformComputableInPolyTime R₀ M₀ hO₀ hord₀ hresp₀ hOpValid₀
    ePop hu hCPoly ePop_cost 1 ePop_width
  have htm := compileBitListProgram_turingComputableInPolyTime R₀ M₀ hO₀ hord₀ hresp₀ hOpValid₀
    ePop hu ((Turing.MultiTapeTM.PolyBounded.of_polynomiallyBounded List.length hCPoly).mono
      ePop_cost)
  have hfun : (fun bs : List Bool => ePop.eval OI₀ (.cons (bs.map Bool.toNat) .nil)) =
      (fun bs : List Bool => bs.count true) := funext ePop_eval
  rw [hfun] at hram htm
  exact ⟨hram, htm⟩

/-! ## 7. Element Distinctness (`whileB` + `caseList` + `anyB`) via `compileListProgram` -/

private def stepDistinct :
    Expr O₀ [.prod (.list .nat) .bool, .list .nat] (.opt (.prod (.list .nat) .bool)) :=
  .caseList (.fst .v0) .none
    (.ite (.anyB .v1 (.eqN .v0 .v1))
      (.some (.pair .nil (.bool false)))
      (.some (.pair .v1 (.bool true))))

private def eDistinct : Expr O₀ [.list .nat] .bool :=
  .snd (.whileB (.len .v0) (.pair .v0 (.bool true)) stepDistinct)

private theorem stepDistinct_cons (xs : List ℕ) (hd : ℕ) (tl : List ℕ) (b : Bool) :
    stepDistinct.eval OI₀ (.cons (hd :: tl, b) (.cons xs .nil)) =
      some (if tl.any (fun y => decide (y = hd)) then ([], false) else (tl, true)) := by
  simp only [stepDistinct, Expr.eval, Expr.v0, Expr.v1, Env.get]
  split <;> rfl

private theorem whileDistinct_nil (xs : List ℕ) (n : ℕ) (b : Bool) :
    whileEval (fun s => stepDistinct.eval OI₀ (.cons s (.cons xs .nil))) n ([], b) = ([], b) := by
  cases n with
  | zero => rfl
  | succ _ => rfl

private theorem whileDistinct_nodup (xs ys : List ℕ) (n : ℕ) (hn : ys.length ≤ n) :
    (whileEval (fun s => stepDistinct.eval OI₀ (.cons s (.cons xs .nil))) n (ys, true)).2 =
      decide ys.Nodup := by
  induction ys generalizing n with
  | nil => rw [whileDistinct_nil]; rfl
  | cons hd tl ih =>
    cases n with
    | zero => simp at hn
    | succ m =>
      rw [whileEval, stepDistinct_cons]
      cases hany : tl.any (fun y => decide (y = hd)) with
      | true =>
        simp only [↓reduceIte]
        rw [whileDistinct_nil]
        obtain ⟨y, hy, heq⟩ := List.any_eq_true.1 hany
        have hnot : ¬(hd :: tl).Nodup := fun hnd =>
          (List.nodup_cons.1 hnd).1 ((of_decide_eq_true heq) ▸ hy)
        simp [hnot]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih m (by simp at hn; omega)]
        have hnotmem : hd ∉ tl := fun hmem => by
          have htrue : tl.any (fun y => decide (y = hd)) = true :=
            List.any_eq_true.2 ⟨hd, hmem, decide_eq_true rfl⟩
          rw [hany] at htrue
          exact Bool.false_ne_true htrue
        simp [List.nodup_cons, hnotmem]

private theorem eDistinct_width (xs : List ℕ) :
    eDistinct.widthAt OI₀ (listInputBitWidth xs) (.cons xs .nil) = listInputBitWidth xs := by
  have hfindW : ∀ (W : ℕ) (pVal : ℕ → Bool) (tl : List ℕ),
      findWidthAt pVal (fun W' _ => W') W tl = W := by
    intro W pVal tl
    induction tl with
    | nil => rfl
    | cons _ _ ih => simp only [findWidthAt, ih]; split <;> simp
  have hstepW : ∀ (W : ℕ) (s : List ℕ × Bool), 1 ≤ W →
      stepDistinct.widthAt OI₀ W (.cons s (.cons xs .nil)) = W := by
    intro W ⟨ys, b⟩ hW
    cases ys with
    | nil => rfl
    | cons _ _ =>
      simp only [stepDistinct, Expr.widthAt, Expr.eval, Expr.v0, Expr.v1, Env.get, max_self, hfindW]
      split <;> simp [max_eq_left hW]
  have hwhileW : ∀ (n W : ℕ) (s : List ℕ × Bool), 1 ≤ W →
      whileWidthAt (fun s => stepDistinct.eval OI₀ (.cons s (.cons xs .nil)))
        (fun W' s => stepDistinct.widthAt OI₀ W' (.cons s (.cons xs .nil))) W n s = W := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ _ ih =>
      intro W s hW
      simp only [whileWidthAt, hstepW W s hW]
      cases stepDistinct.eval OI₀ (.cons s (.cons xs .nil)) with
      | none => rfl
      | some s' => exact ih W s' hW
  have h1 : 1 ≤ listInputBitWidth xs :=
    (RAM.one_le_bitLength xs.length).trans (bitLength_length_le_listInputBitWidth xs)
  simpa only [eDistinct, Expr.widthAt, Expr.eval, Expr.v0, Env.get, max_self] using
    hwhileW xs.length (listInputBitWidth xs) (xs, true) h1

private theorem eDistinct_cost_le (xs : List ℕ) :
    eDistinct.costAt OI₀ (.cons xs .nil) ≤ 22 * (xs.length + 1) ^ 2 := by
  have hstepC : ∀ (ys : List ℕ) (b : Bool),
      stepDistinct.costAt OI₀ (.cons (ys, b) (.cons xs .nil)) ≤ 4 * ys.length + 10 := by
    intro ys b
    cases ys with
    | nil => simp [stepDistinct, Expr.costAt, Expr.eval, Expr.v0, Env.get]
    | cons hd tl =>
      have hf := findCostAt_const_le (1 + 1 + 1) (fun y => decide (y = hd)) tl
      change (1 + 1) +
          (1 + findCostAt (fun y => decide (y = hd)) (fun _ => 1 + 1 + 1) tl + 1 +
            (if tl.any (fun y => decide (y = hd)) then 1 + 1 + 1 + 1 else 1 + 1 + 1 + 1) + 1) +
          1 ≤ 4 * (tl.length + 1) + 10
      simp only [ite_self]
      omega
  have hwhileC : ∀ (n : ℕ) (ys : List ℕ) (b : Bool),
      whileCostAt (fun s => stepDistinct.eval OI₀ (.cons s (.cons xs .nil)))
        (fun s => stepDistinct.costAt OI₀ (.cons s (.cons xs .nil))) n (ys, b) ≤
        n * (4 * ys.length + 11) := by
    intro n
    have hstepNil : ∀ b : Bool,
        stepDistinct.eval OI₀ (.cons ([], b) (.cons xs .nil)) = none := fun _ => rfl
    induction n with
    | zero => intro _ _; simp [whileCostAt]
    | succ _ ih =>
      intro ys b
      have hsc := hstepC ys b
      cases ys with
      | nil => simp only [whileCostAt, hstepNil]; nlinarith
      | cons hd tl =>
        rw [whileCostAt, stepDistinct_cons]
        cases tl.any (fun y => decide (y = hd)) with
        | true =>
          have htail := ih [] false
          simp only [↓reduceIte, List.length_nil, List.length_cons] at htail hsc ⊢
          nlinarith
        | false =>
          have htail := ih tl true
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at hsc ⊢
          nlinarith
  have hwc := hwhileC xs.length xs true
  simp only [eDistinct, Expr.costAt, Expr.eval, Expr.v0, Env.get]
  nlinarith

/-- One fixed nested `whileB` + `caseList` + unclamped `anyB` expression decides `xs.Nodup` for
every `xs : List ℕ` with width annotation equal to `listInputBitWidth xs` and quadratic cost,
yielding quadratic `WordRAM.UniformDecidableInTime .standard` via
`compileListProgram_uniformDecidableInTime.mono` and `Turing.MultiTapeTM.ComputableInPolyTime`. -/
example :
    (∃ c : ℕ, WordRAM.UniformDecidableInTime .standard {xs : List ℕ | xs.Nodup}
      (fun _ xs => xs) (fun xs _ => c * (xs.length + 1) ^ 2)
      (fun xs w => listInputBitWidth xs ≤ w ∧ Fits w (c * (xs.length + 1) ^ 2))) ∧
    Turing.MultiTapeTM.ComputableInPolyTime (fun xs : List ℕ => decide xs.Nodup)
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encBool := by
  have hu : UsesKeyOrd (fun _ => none) eDistinct :=
    ⟨trivial, ⟨trivial, trivial⟩,
      ⟨trivial, trivial, ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩
  have heval : ∀ xs : List ℕ, eDistinct.eval OI₀ (.cons xs .nil) = decide xs.Nodup := fun xs =>
    whileDistinct_nodup xs xs xs.length le_rfl
  let c := 22 * max (compileTimeFactor R₀ M₀) (compileSpaceFactor R₀ M₀) + 27
  have hdec0 := compileListProgram_uniformDecidableInTime R₀ M₀ hO₀ hord₀ hresp₀ hOpValid₀
    eDistinct hu
  have hset : {xs : List ℕ | eDistinct.eval OI₀ (.cons xs .nil) = true} =
      {xs : List ℕ | xs.Nodup} := by
    ext xs
    simp [heval]
  rw [hset] at hdec0
  have hadmit : InputAdmissible (fun _ (xs : List ℕ) => xs)
      (fun xs w => listInputBitWidth xs ≤ w ∧ Fits w (c * (xs.length + 1) ^ 2)) := fun xs => by
    obtain ⟨w, hle, hfit⟩ := InputFits.exists_width xs
      (listInputBitWidth xs + c * (xs.length + 1) ^ 2)
    exact ⟨w, ⟨by omega, (fits_self _).mono (by omega)⟩, hfit⟩
  have hdec : WordRAM.UniformDecidableInTime .standard {xs : List ℕ | xs.Nodup} (fun _ xs => xs)
      (fun xs _ => c * (xs.length + 1) ^ 2)
      (fun xs w => listInputBitWidth xs ≤ w ∧ Fits w (c * (xs.length + 1) ^ 2)) := by
    refine hdec0.mono (fun xs _ => ?_) (fun xs w ⟨hw, hfit⟩ => ⟨?_, hfit.of_le ?_⟩) hadmit
    · have hc := eDistinct_cost_le xs
      have hT : compileTimeFactor R₀ M₀ ≤ max (compileTimeFactor R₀ M₀)
          (compileSpaceFactor R₀ M₀) := le_max_left ..
      dsimp only [c]
      nlinarith
    · rw [eDistinct_width]
      exact hw
    · have hc := eDistinct_cost_le xs
      have hS : compileSpaceFactor R₀ M₀ ≤ max (compileTimeFactor R₀ M₀)
          (compileSpaceFactor R₀ M₀) := le_max_right ..
      dsimp only [c]
      nlinarith
  have hcost : Turing.MultiTapeTM.PolyBounded
      (fun xs : List ℕ => (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat xs).length)
      (fun xs => eDistinct.costAt OI₀ (.cons xs .nil)) :=
    Turing.MultiTapeTM.PolyBounded.of_forall_le 22 2 fun xs => by
      have hlen := Turing.MultiTapeTM.length_le_length_encList Turing.MultiTapeTM.encNat xs
      exact (eDistinct_cost_le xs).trans (by nlinarith)
  have htm := compileListProgram_turingDecider_polyTime R₀ M₀ hO₀ hord₀ hresp₀ hOpValid₀
    eDistinct hu hcost
  rw [show (fun xs : List ℕ => eDistinct.eval OI₀ (.cons xs .nil)) =
    (fun xs : List ℕ => decide xs.Nodup) from funext heval] at htm
  exact ⟨⟨c, hdec⟩, htm⟩

/-! ## 8. `by realize` `Memory.Prog` Op Inside Runtime `whileB` and Turing Transfer -/

private def stepLoop : Expr O_inc [.prod (.list .nat) .nat, .list .nat]
    (.opt (.prod (.list .nat) .nat)) :=
  .caseList (.fst .v0) .none
    (.some (.pair .v1 (.op () (.snd (.var (.succ (.succ .zero)))))))

private def eLoopOp : Expr O_inc [.list .nat] .nat :=
  .snd (.whileB (.len .v0) (.pair .v0 (.nat 0)) stepLoop)

private theorem eLoopOp_eval (xs : List ℕ) : eLoopOp.eval OI_inc (.cons xs .nil) = xs.length := by
  have hloop : ∀ (ys : List ℕ) (acc : ℕ),
      (whileEval (fun s => stepLoop.eval OI_inc (.cons s (.cons xs .nil)))
        ys.length (ys, acc)).2 = acc + ys.length := by
    intro ys
    induction ys with
    | nil =>
      intro acc
      simp [whileEval]
    | cons _ tl ih =>
      intro acc
      rw [List.length_cons, whileEval]
      change (whileEval (fun s => stepLoop.eval OI_inc (.cons s (.cons xs .nil)))
        tl.length (tl, acc + 1)).2 = _
      rw [ih (acc + 1)]
      exact Nat.add_right_comm acc 1 tl.length
  simpa only [eLoopOp, Expr.eval, Expr.v0, Env.get, Nat.zero_add] using hloop xs 0

private theorem eLoopOp_cost :
    Turing.MultiTapeTM.PolyBounded
      (fun xs : List ℕ => (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat xs).length)
      (fun xs => eLoopOp.costAt OI_inc (.cons xs .nil)) := by
  refine Turing.MultiTapeTM.PolyBounded.of_forall_le 19 1 fun xs => ?_
  have hstepC : ∀ s : List ℕ × ℕ, stepLoop.costAt OI_inc (.cons s (.cons xs .nil)) ≤ 10 := by
    intro ⟨ys, _⟩
    cases ys <;> simp [stepLoop, Expr.costAt, Expr.eval, Expr.v0, Expr.v1, Env.get, O_inc]
  have hloopC : ∀ (n : ℕ) (s : List ℕ × ℕ),
      whileCostAt (fun s => stepLoop.eval OI_inc (.cons s (.cons xs .nil)))
        (fun s => stepLoop.costAt OI_inc (.cons s (.cons xs .nil))) n s ≤ 11 * n := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [whileCostAt]
    | succ _ ih =>
      intro ⟨ys, acc⟩
      have hsc := hstepC (ys, acc)
      cases ys with
      | nil =>
        have hnil : stepLoop.eval OI_inc (.cons ([], acc) (.cons xs .nil)) = none := rfl
        simp only [whileCostAt, hnil]
        omega
      | cons _ tl =>
        have htail := ih (tl, acc + 1)
        simp only [whileCostAt]
        change stepLoop.costAt OI_inc (.cons (_ :: tl, acc) (.cons xs .nil)) + 1 +
          whileCostAt _ _ _ (tl, acc + 1) ≤ _
        omega
  have hwc := hloopC xs.length (xs, 0)
  have hlen := Turing.MultiTapeTM.length_le_length_encList Turing.MultiTapeTM.encNat xs
  have h0 : RAM.bitLength 0 = 1 := rfl
  simp only [eLoopOp, Expr.costAt, Expr.eval, Expr.v0, Env.get, h0, pow_one]
  omega

/-- An arena-allocating `Memory.Prog` certified by `by realize`, lifted into
`CostedIR.UniformOpsRealization` via `UniformOpsRealization.ofRealizesExact`, invoked via `.op`
inside both a runtime-bounded `whileB` + `caseList` loop over arbitrary-length `List ℕ` and a
scalar composite expression (`letE`, `pair`, `fst`, `snd`, `some`, `caseOpt`, `inl`, `caseSum`,
`ite`), compiled to flat deterministic width-blind `WordRAM.Program .standard` and transported to
`Turing.MultiTapeTM.ComputableInPolyTime`. -/
example :
    eScalar.eval OI_inc (.cons 2 .nil) = 8 ∧
      (∀ xs : List ℕ, eLoopOp.eval OI_inc (.cons xs .nil) = xs.length) ∧
      (∃ (rOp : ℕ) (R : UniformOpsRealization OI_inc BRep₀ rOp)
          (huS : UsesKeyOrd (fun _ => none) eScalar) (huL : UsesKeyOrd (fun _ => none) eLoopOp),
        let M := MapOpsRealization.empty OI_inc BRep₀
        ¬(compileNatProgram R M eScalar huS).ReadsWidth ∧
          (compileNatProgram R M eScalar huS).IsRandFree ∧
          ¬(compileListProgram R M eLoopOp huL).ReadsWidth ∧
          (compileListProgram R M eLoopOp huL).IsRandFree) ∧
      Turing.MultiTapeTM.ComputableInPolyTime (fun n => eScalar.eval OI_inc (.cons n .nil))
        Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat ∧
      Turing.MultiTapeTM.ComputableInPolyTime (fun xs : List ℕ => xs.length)
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := by
  obtain ⟨rOp, ⟨R⟩⟩ := incUniformOps
  let M := MapOpsRealization.empty OI_inc BRep₀
  have hsS : eScalar.IsStatic :=
    ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, ⟨⟨trivial, trivial⟩,
      ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩
  have huL : UsesKeyOrd (fun _ => none) eLoopOp :=
    ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial, ⟨trivial, trivial⟩⟩⟩
  have hcostS : Turing.MultiTapeTM.PolyBounded (fun n : ℕ => (Turing.MultiTapeTM.encNat n).length)
      (fun n => eScalar.costAt OI_inc (.cons n .nil)) :=
    (Turing.MultiTapeTM.PolyBounded.const eScalar.cost).mono fun n =>
      eScalar.costAt_le_cost OI_inc hsS _
  have htmL := compileListProgram_turingComputableInPolyTime R M hO_inc hord_inc hresp_inc
    hOpValid_inc eLoopOp huL eLoopOp_cost
  rw [show (fun xs : List ℕ => eLoopOp.eval OI_inc (.cons xs .nil)) =
    (fun xs : List ℕ => xs.length) from funext eLoopOp_eval] at htmL
  exact ⟨rfl, eLoopOp_eval,
    ⟨rOp, R, hu_eScalar, huL, compileNatProgram_not_readsWidth R M eScalar hu_eScalar,
      compileNatProgram_isRandFree R M eScalar hu_eScalar,
      compileListProgram_not_readsWidth R M eLoopOp huL,
      compileListProgram_isRandFree R M eLoopOp huL⟩,
    compileNatProgram_turingComputableInPolyTime R M hO_inc hord_inc hresp_inc hOpValid_inc
      eScalar hu_eScalar hcostS,
    htmL⟩

/-! ## 9. Unclamped List Combinators (`take`, `appendL`, `mapB`, `findB`) End-to-End -/

private def eList : Expr O₀ [.list .nat] .nat :=
  .letE (.appendL (.take (.nat 2) .v0) (.cons (.len .v0) .nil))
    (.letE (.mapB .v0 (.add .v0 (.nat 1)))
      (.add
        (.foldrB .v0 (.nat 0) (.add .v0 .v1))
        (.caseOpt (.findB .v0 (.lt (.nat 3) .v0)) (.nat 0) .v0)))

/-- Unclamped `take`, `appendL`, `mapB`, `findB`, `len`, and `cons` compose and compile to a flat
deterministic width-blind `WordRAM.Program .standard` and `Turing.MultiTapeTM.ComputableInPolyTime`
on arbitrary-length `List ℕ` inputs. -/
example :
    eList.eval OI₀ (.cons [2, 5, 1] .nil) = 19 ∧
      Turing.MultiTapeTM.ComputableInPolyTime (fun xs => eList.eval OI₀ (.cons xs .nil))
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := by
  have huL : UsesKeyOrd (fun _ => none) eList :=
    ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
     ⟨⟨trivial, ⟨trivial, trivial⟩⟩,
      ⟨⟨trivial, trivial, ⟨trivial, trivial⟩⟩,
       ⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial, trivial⟩⟩⟩⟩
  have hmapC : ∀ l : List ℕ, mapCostAt (fun _ => 3) l = 4 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih =>
      simp only [mapCostAt, List.length_cons, ih]
      omega
  have hcostL : Turing.MultiTapeTM.PolyBounded
      (fun xs : List ℕ => (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat xs).length)
      (fun xs => eList.costAt OI₀ (.cons xs .nil)) := by
    refine Turing.MultiTapeTM.PolyBounded.of_forall_le 80 1 fun xs => ?_
    have htake : (xs.take 2).length ≤ 2 := List.length_take_le 2 xs
    have h0 : RAM.bitLength 0 = 1 := rfl
    have h1 : RAM.bitLength 1 = 1 := rfl
    have h2 : RAM.bitLength 2 = 2 := rfl
    have h3 : RAM.bitLength 3 = 2 := rfl
    have hmlen : ((xs.take 2 ++ [xs.length]).map (· + 1)).length ≤ 3 := by
      simp only [List.length_map, List.length_append, List.length_singleton]
      omega
    have hfc := findCostAt_const_le (2 + 1 + 1) (fun x => decide (3 < x))
      ((xs.take 2 ++ [xs.length]).map (· + 1))
    simp only [eList, Expr.costAt, Expr.eval, Expr.v0, Expr.v1, Env.get, h0, h1, h2, h3, hmapC,
      foldrAdd_costAt, List.length_map, List.length_append, List.length_singleton, Ty.denote,
      pow_one]
    split <;> omega
  exact ⟨rfl,
    compileListProgram_turingComputableInPolyTime R₀ M₀ hO₀ hord₀ hresp₀ hOpValid₀ eList huL hcostL⟩

/-! ## 10. Persistent AVL Map Compilation (`UniformOrdFamily.nat`, Fixed `w = 64`) -/

/-- End-to-end compilation check through the public interface of `PersistentMap.Realize`:
inserting `(n, n + 1)` into a persistent AVL map of capacity `16` and looking `n` back up via
`UniformOrdFamily.nat` and `UniformOrdFamily.toMapOpsRealization` satisfies
`MapOpsRealization.CodeSizeBounded`, compiles via `compileNatProgram` to a `rand`-free,
width-blind program certifying `ComputesInTime`, satisfies the width and arena-headroom guards at
fixed `w = 64` on `n = 42`, and evaluates to `43`. -/
example :
    let F := UniformOrdFamily.nat OI₀ BRep₀
    let M := F.toMapOpsRealization
    let ord := MapKeyOrd.nat O₀
    let e : Expr O₀ [.nat] .nat :=
      .caseOpt (.mGet ord.eqE ord.ltE
        (.mSet ord.eqE ord.ltE (.mEmpty (cap := 16)) .v0 (.add .v0 (.nat 1))) .v0)
        (.nat 0) .v0
    let hu : UsesKeyOrd (natKeyOrd O₀) e :=
      ⟨⟨⟨ord, rfl, rfl, rfl⟩, rfl, rfl,
        ⟨⟨ord, rfl, rfl, rfl⟩, rfl, rfl, ⟨rfl, rfl, rfl⟩, trivial, ⟨trivial, trivial⟩⟩,
        trivial⟩, trivial, trivial⟩
    M.timeFactor = 16 ∧
      M.spaceFactor = 2 ∧
      M.CodeSizeBounded (4 + 4 + 37) (4 + 4 + balanceCode.size + 129) ∧
      (compileNatProgram R₀ M e hu).IsRandFree ∧
      ¬(compileNatProgram R₀ M e hu).ReadsWidth ∧
      (compileNatProgram R₀ M e hu).ComputesInTime
        (fun _ n => [n])
        (fun n _ => compileTimeFactor R₀ M * e.costAt OI₀ (.cons n .nil) + 5)
        (fun n w => e.widthAt OI₀ (RAM.bitLength n) (.cons n .nil) ≤ w ∧
          Fits w (2 + compileSpaceFactor R₀ M * e.costAt OI₀ (.cons n .nil)))
        (fun n => e.eval OI₀ (.cons n .nil)) ∧
      (e.widthAt OI₀ (RAM.bitLength 42) (.cons 42 .nil) ≤ 64 ∧
        Fits 64 (2 + compileSpaceFactor R₀ M * e.costAt OI₀ (.cons 42 .nil))) ∧
      e.eval OI₀ (.cons 42 .nil) = 43 := by
  intro F M ord e hu
  have hord : LawfulMapEqFamily OI₀ (natKeyOrd O₀) := fun k ko hko =>
    (F.lawful k ko hko).toLawfulMapEq
  refine ⟨by simp [M, F], by simp [M, F],
    F.toMapOpsRealization_codeSizeBounded (UniformOrdFamily.nat_codeSizeBounded OI₀ BRep₀),
    compileNatProgram_isRandFree R₀ M e hu,
    compileNatProgram_not_readsWidth R₀ M e hu,
    compileNatProgram_computesInTime R₀ M hO₀ hord
      (OpsMapCompatible.of_mapFree OI₀ (natKeyOrd O₀) fun o => o.elim)
      (OpsMapValid.of_mapFree OI₀ (natKeyOrd O₀) BRep₀ fun o => o.elim) e hu, ?_, ?_⟩
  · constructor
    · decide
    · change 2 + compileSpaceFactor R₀ M * e.costAt OI₀ (.cons 42 .nil) < 2 ^ 64
      have hc : e.costAt OI₀ (.cons 42 .nil) ≤ 600 := by decide
      have hsf : compileSpaceFactor R₀ M ≤ 50 := by
        simp only [compileSpaceFactor, R₀, M, F, UniformOpsRealization.empty,
          UniformOrdFamily.toMapOpsRealization_spaceFactor, UniformOrdFamily.nat_ordSpaceFactor]
        omega
      nlinarith
  · decide
