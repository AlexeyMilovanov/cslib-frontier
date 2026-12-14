/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.Evaluator
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.TreeReduction
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.UniformLowerBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for `UnboundedCircuitSpace`

Boundary and non-vacuity witnesses exercising:
- `encUnboundedXorCircuitValue` wire-layout preservation and `UnboundedXorCircuitValue`
  membership/separation witnesses;
- direct evaluation of `circuitSubtree` on repeated-wire `XOR` gates, `0`-input circuits with
  arity-`0` `AND`/`OR` constants, and `0`-gate direct-input-wire circuits;
- direct `embedDeMorganInstance` output agreement on a fan-in-2 De Morgan circuit;
- an input-reading `L`-uniform `n`-bit parity circuit family across all `n : ℕ`, verifying
  non-vacuity of `LUniformUnboundedXorSize` (including for `s n = n² / (⌊log₂ n⌋ + 1)²` with
  `s 0 = 0`) and `SpaceUniformUnboundedXorSize`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.Complexity.UnboundedCircuitSpace Turing Turing.MultiTapeTM Filter

example (x : UnboundedXorCircuitValueInstance) :
    encUnboundedXorCircuitValue x =
      encProd (Unbounded.encExtCircuit 1) encBits (⟨x.arity, x.circuit⟩, List.ofFn x.input) := rfl

example :
    let cNot : Circuit Unbounded.extSignature 1 1 :=
      ⟨Program.empty.gate ⟨.ac .not, ![.input 0]⟩, ![.gate 0]⟩
    ({ arity := 1, circuit := cNot, input := ![false] } : UnboundedXorCircuitValueInstance) ∈
      UnboundedXorCircuitValue ∧
    ({ arity := 1, circuit := cNot, input := ![true] } : UnboundedXorCircuitValueInstance) ∉
      UnboundedXorCircuitValue ∧
    encUnboundedXorCircuitValue { arity := 1, circuit := cNot, input := ![false] } ≠
      encUnboundedXorCircuitValue { arity := 1, circuit := cNot, input := ![true] } := by
  intro cNot
  exact ⟨(by decide : cNot.eval (Unbounded.extInterpretation (modGate 2)) ![false] 0 = true),
    (by decide : cNot.eval (Unbounded.extInterpretation (modGate 2)) ![true] 0 ≠ true),
    by decide⟩

/-- Direct `circuitSubtree.eval` boundary witnesses:
1. Repeated input wire in an `XOR` gate: `XOR(x₀, x₀) = false` and `XOR(x₀, x₀, x₀) = x₀`.
2. Zero-input (`n = 0`) circuit using arity-`0` `AND` (`true`) and arity-`0` `OR` (`false`).
3. Zero-gate (`g = 0`) direct-input-wire circuit (`outWire < n`). -/
example :
    let cXor2 : Circuit Unbounded.extSignature 1 1 :=
      ⟨Program.empty.gate ⟨.gate 2, ![.input 0, .input 0]⟩, ![.gate 0]⟩
    let cXor3 : Circuit Unbounded.extSignature 1 1 :=
      ⟨Program.empty.gate ⟨.gate 3, ![.input 0, .input 0, .input 0]⟩, ![.gate 0]⟩
    let cZeroIn : Circuit Unbounded.extSignature 0 1 :=
      ⟨((Program.empty (σ := Unbounded.extSignature)).gate
        ⟨Unbounded.ExtOp.ac (.and 0), Fin.elim0⟩).gate
        ⟨Unbounded.ExtOp.ac (.or 0), Fin.elim0⟩, ![.gate 0]⟩
    let cDirect : Circuit Unbounded.extSignature 2 1 :=
      ⟨Program.empty, ![.input 1]⟩
    (circuitSubtree 1 cXor2.code.1 [true] 1 0 0 le_rfl).eval 0 = false ∧
    (circuitSubtree 1 cXor3.code.1 [true] 1 0 0 le_rfl).eval 0 = true ∧
    (circuitSubtree 1 cXor3.code.1 [false] 1 0 0 le_rfl).eval 0 = false ∧
    (circuitSubtree 0 cZeroIn.code.1 [] 2 0 0 le_rfl).eval (0 : Fin 2) = true ∧
    (circuitSubtree 0 cZeroIn.code.1 [] 2 0 0 le_rfl).eval (1 : Fin 2) = false ∧
    cDirect.eval (Unbounded.extInterpretation (modGate 2)) (![false, true] : BitString 2) 0 =
      true ∧
    cDirect.eval (Unbounded.extInterpretation (modGate 2)) (![true, false] : BitString 2) 0 =
      false := by
  decide

/-- Direct evaluation of `embedDeMorganInstance` on a 3-gate De Morgan circuit computing
`¬x₀ ∨ (x₀ ∧ x₁)` across all four 2-bit inputs. -/
example :
    let c : Circuit Boolean.signature 2 1 :=
      ⟨(((Program.empty (σ := Boolean.signature)).gate ⟨Boolean.Op.not, ![.input 0]⟩).gate
        ⟨Boolean.Op.and, ![.input 0, .input 1]⟩).gate
        ⟨Boolean.Op.or, ![.gate 0, .gate 1]⟩, ![.gate 2]⟩
    let evalEmb (x : BitString 2) : Bool :=
      (embedDeMorganInstance { arity := 2, circuit := c, input := x }).circuit.eval
        (Unbounded.extInterpretation (modGate 2)) x 0
    evalEmb ![false, false] = true ∧
    evalEmb ![false, true] = true ∧
    evalEmb ![true, false] = false ∧
    evalEmb ![true, true] = true := by
  decide

/-- Input-reading membership witness across all `n : ℕ`: `n`-bit parity
`L_parity = {x | x.count true % 2 = 1}` is decided by an `L`-uniform family of single-gate
arity-`n` `XOR` (`Unbounded.ExtOp.gate n`) circuits reading every input wire `0, …, n - 1`, and
hence lies in `LUniformUnboundedXorSize (fun _ => 1)`, in
`LUniformUnboundedXorSize (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2)` (showing the `s 0 = 0` class is
nonempty), and in `SpaceUniformUnboundedXorSize (fun n => Nat.log2 n + 1) (fun _ => 1)`. -/
example :
    let L_parity : Language Bool := {x | x.count true % 2 = 1}
    ([] : List Bool) ∉ L_parity ∧ [true] ∈ L_parity ∧
    [false, true] ∈ L_parity ∧ [true, true] ∉ L_parity ∧
    L_parity ∈ LUniformUnboundedXorSize (fun _ => 1) ∧
    L_parity ∈ LUniformUnboundedXorSize (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2) ∧
    L_parity ∈ SpaceUniformUnboundedXorSize (fun n => Nat.log2 n + 1) (fun _ => 1) := by
  intro L_parity
  let C : ∀ n, Circuit Unbounded.extSignature n 1 := fun n =>
    ⟨Program.empty.gate ⟨.gate n, fun i => .input i⟩, fun _ => .gate 0⟩
  have hOp : ComputableInLogSpace (fun n : ℕ => (Unbounded.ExtOp.gate n : Unbounded.ExtOp))
      encUnary Unbounded.encExtOp :=
    (ComputableInLogSpace.unaryAdd
      (ComputableInLogSpace.unaryMul (ComputableInLogSpace.const 3) ComputableInLogSpace.id)
      (ComputableInLogSpace.const 3)).congr fun _ => rfl
  have hWires : ComputableInLogSpace (fun n : ℕ => List.range n) encUnary (encList encNat) :=
    (ComputableInLogSpace.map_range .unary ComputableInLogSpace.id
      (ComputableInLogSpace.unaryToBinary (ComputableInLogSpace.snd encUnary encUnary))).congr
      fun n => by simp only [List.map_id']
  have hgen : Circuit.IsLogspaceUniform Unbounded.encExtOp C :=
    (ComputableInLogSpace.id.pair
      ((ComputableInLogSpace.listSingleton.comp (hOp.pair hWires)).pair
        (ComputableInLogSpace.listSingleton.comp
          (ComputableInLogSpace.unaryToBinary ComputableInLogSpace.id)))).congr fun n => by
      have hwires_eq : List.ofFn (fun i : Fin n => (Wire.input i : Wire n 0).toNat) =
          List.range n :=
        List.ext_getElem (by simp) fun _ _ _ => by simp [Wire.toNat_input]
      simp only [Circuit.encCircuit_apply, Circuit.encCode, C, Circuit.code, Program.code,
        Line.code, List.nil_append, List.ofFn_succ, List.ofFn_zero, Wire.toNat_gate, Fin.val_zero,
        Nat.add_zero, Function.comp_apply, hwires_eq]
  have hC : ∀ n, (C n).Computes
      (Unbounded.extInterpretation (modGate 2)) (single (L_parity.slice n)) := fun n x => by
    funext i
    fin_cases i
    have hL : (C n).eval (Unbounded.extInterpretation (modGate 2)) x 0 =
        decide ((Finset.univ.filter fun j : Fin n => x j = true).card % 2 ≠ 0) :=
      (Program.eval_gate_last ..).trans rfl
    have hR : single (L_parity.slice n) x 0 =
        decide ((Finset.univ.filter fun j : Fin n => x j = true).card % 2 ≠ 0) := by
      rw [Bool.eq_iff_iff]
      simp only [single, Language.slice_eq_true_iff, decide_eq_true_eq]
      change (List.ofFn x).count true % 2 = 1 ↔ _
      rw [List.count_eq_countP, List.countP_ofFn, Nat.mod_two_ne_zero]
      exact Iff.rfl
    exact hL.trans hR.symm
  have hmem : L_parity ∈ LUniformUnboundedXorSize (fun _ => 1) :=
    ⟨C, hgen, hC, Eventually.of_forall fun _ => le_rfl⟩
  have hmemSq : L_parity ∈ LUniformUnboundedXorSize (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2) :=
    ⟨C, hgen, hC, (eventually_ge_atTop 16).mono fun n hn => by
      have hlog : Nat.log2 n + 1 ≤ n := (Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self
      change 1 ≤ n ^ 2 / (Nat.log2 n + 1) ^ 2
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)⟩
  have h0 : ([] : List Bool) ∉ L_parity := by
    change ([] : List Bool).count true % 2 ≠ 1
    decide
  have h1 : [true] ∈ L_parity := by
    change ([true] : List Bool).count true % 2 = 1
    decide
  have h2 : [false, true] ∈ L_parity := by
    change ([false, true] : List Bool).count true % 2 = 1
    decide
  have h3 : [true, true] ∉ L_parity := by
    change ([true, true] : List Bool).count true % 2 ≠ 1
    decide
  exact ⟨h0, h1, h2, h3, hmem, hmemSq,
    (LUniformUnboundedXorSize_eq_SpaceUniformUnboundedXorSize _).subset hmem⟩

end CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace
