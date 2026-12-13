/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ModularEvaluation
import CslibFrontier.Computability.Circuit.Arithmetic.BasisCircuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder

/-!
# Binary linear readout of modular circuit outputs

The binary evaluator takes both its modulus and linear readout coefficients
as input. The same program can therefore read any requested modular
coordinate projection of the circuit output.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM ComputableInPolyTime

/-- Dot product of binary residues followed by reduction modulo the binary modulus. -/
@[expose] def modularDot (p : ℕ) (coords weights : List ℕ) : ℕ :=
  ((coords.zip weights).map fun x => x.1 * x.2).sum % max p 1

/-- Binary modulus, followed by the two framed residue lists. -/
abbrev encModularDotArgs : (ℕ × List ℕ × List ℕ) ↪ List Bool :=
  encProd encNat (encProd (encList encNat) (encList encNat))

/-- One machine computes the modular dot product on binary coefficient and input words. -/
theorem computableInPolyTime_modularDot :
    ComputableInPolyTime (fun q => modularDot q.1 q.2.1 q.2.2) encModularDotArgs encNat := by
  have hp : ComputableInPolyTime (fun q => q.1) encModularDotArgs encNat := fst _ _
  have hleft : ComputableInPolyTime (fun q => q.2.1) encModularDotArgs (encList encNat) :=
    (snd _ _).fst'
  have hright : ComputableInPolyTime (fun q => q.2.2) encModularDotArgs (encList encNat) :=
    (snd _ _).snd'
  have hzip := (zip encNat encNat).comp (hleft.prod hright)
  have hmul := (map binary_mul).comp hzip
  exact binary_mod' (binary_sum.comp hmul) (binary_max' hp (const 1))

/-- The modulus and circuit inputs and code, followed by the binary projection row. -/
abbrev encProjectedModularEvalArgs :
    (ℕ × List ℕ × (List (ArithOp ℕ × List ℕ) × List ℕ)) × List ℕ ↪ List Bool :=
  encProd encModularEvalArgs (encList encNat)

/-- Evaluate the circuit and apply the supplied linear projection. -/
@[expose] def projectedModularEval
    (input : (ℕ × List ℕ × (List (ArithOp ℕ × List ℕ) × List ℕ)) × List ℕ) : ℕ :=
  let ((p, coords, code), row) := input
  modularDot p (modularOutputs p coords code) row

/-- The composed circuit evaluation and projection takes polynomial bit time. -/
theorem computableInPolyTime_projectedModularEval :
    ComputableInPolyTime projectedModularEval encProjectedModularEvalArgs encNat :=
  computableInPolyTime_modularDot.comp
    ((fst _ _).fst'.prod
      ((computableInPolyTime_modularOutputs.comp (fst _ _)).prod (snd _ _)))

/-- A guess accepts exactly when it is smaller than the projected representative. -/
@[expose] def acceptsProjectedModularEval
    (input : ((ℕ × List ℕ × (List (ArithOp ℕ × List ℕ) × List ℕ)) × List ℕ) × ℕ) : Bool :=
  decide (input.2 < projectedModularEval input.1)

/-- The final comparison takes polynomial time, including the whole code and the guess. -/
theorem computableInPolyTime_acceptsProjectedModularEval :
    ComputableInPolyTime acceptsProjectedModularEval
      (encProd encProjectedModularEvalArgs encNat) encBool :=
  binary_lt' (snd _ _) (computableInPolyTime_projectedModularEval.comp (fst _ _))

/-- Reading an element in basis coordinates and taking a modular dot
product computes any specified modular linear functional. -/
theorem modularDot_basis {F : Type*} [AddCommMonoid F] {p b : ℕ} [NeZero p]
    [Module (ZMod p) F]
    (B : Module.Basis (Fin b) (ZMod p) F) (π : F →ₗ[ZMod p] ZMod p) (a : F) :
    modularDot p (List.ofFn fun i => (B.equivFun a i).val)
      (List.ofFn fun i => (π (B i)).val) = (π a).val := by
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have hv : (∑ i, B.equivFun a i * π (B i)) = π a := by
    have h := congrArg π (B.sum_repr a)
    simpa only [map_sum, LinearMap.map_smul, smul_eq_mul, Module.Basis.equivFun_apply] using h
  let left (i : Fin b) := (B.equivFun a i).val
  let right (i : Fin b) := (π (B i)).val
  have hzip : (List.ofFn left).zip (List.ofFn right) =
      List.ofFn (fun i => (left i, right i)) := by
    apply List.ext_getElem
    · simp
    · intro i hl hr
      simp
  have hval : (∑ i, left i * right i) % p = (π a).val := by
    rw [← ZMod.val_natCast]
    congr 1
    push_cast
    simpa only [left, right, ZMod.natCast_zmod_val] using hv
  change modularDot p (List.ofFn left) (List.ofFn right) = _
  rw [modularDot, hzip, List.map_ofFn]
  simpa only [Function.comp_def, List.sum_ofFn, max_eq_left hp] using hval


/-- A circuit over a finite free modular algebra admits binary code for the common
modulus-input evaluator and every linear projection. The code is independent
of the projected coordinate data supplied at runtime. -/
theorem exists_projected_modular_code {F : Type*} [Semiring F] {p b N : ℕ}
    [NeZero p] [Algebra (ZMod p) F]
    (B : Module.Basis (Fin b) (ZMod p) F) (c : Circuit (arithSignature F) N 1) :
    let G := c.size * (b * (1 + 4 * b ^ 2))
    let W := Nat.clog 2 (N * b + G + 1)
    let P := Nat.clog 2 p + 2
    ∃ code : List (ArithOp ℕ × List ℕ) × List ℕ,
      (Circuit.encCode (ArithOp.encoding encNat) code).length ≤
        2 * (G * (2 * (2 * P + 1 + 2 * (2 * W + 1)) + 1)) + 1 + b * (2 * W + 1) ∧
      ∀ x : Fin N → F, ∀ π : F →ₗ[ZMod p] ZMod p,
        let inputs := List.ofFn fun k : Fin (N * b) =>
          (B.equivFun (x (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2).val
        projectedModularEval ((p, inputs, code), List.ofFn fun i => (π (B i)).val) =
          (π (c.eval (arithInterpretation F) x 0)).val := by
  intro G W P
  obtain ⟨d, hd, hsize⟩ := exists_basis_coordinate_circuit B c
  refine ⟨(d.mapOp (ArithOp.map ZMod.val)).code, ?_, ?_⟩
  · simpa only [one_mul] using length_enc_modular_code_le d hsize
  · intro x π inputs
    let x₀ (j : Fin (N * b)) := B.equivFun (x (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2
    have h : List.ofFn (ZMod.val ∘ d.eval (arithInterpretation (ZMod p)) x₀) =
        List.ofFn (fun j => (B.equivFun (c.eval (arithInterpretation F) x 0) j).val) := by
      apply List.ext_getElem
      · simp
      · intro j h₁ h₂
        have hj : j < b := by simpa using h₂
        let j₀ : Fin b := ⟨j, hj⟩
        have hf : (finProdFinEquiv (0, j₀) : Fin (1 * b)).val = j := by
          simp [j₀, finProdFinEquiv]
        simp only [List.getElem_ofFn, Function.comp_apply]
        change (d.eval (arithInterpretation (ZMod p)) x₀ ⟨j, by simpa using h₁⟩).val = _
        rw [show (⟨j, by simpa using h₁⟩ : Fin (1 * b)) =
          finProdFinEquiv (0, j₀) from Fin.ext hf.symm]
        exact congrArg ZMod.val (hd x 0 j₀)
    change modularDot p
      (modularOutputs p (List.ofFn (ZMod.val ∘ x₀)) (d.mapOp (ArithOp.map ZMod.val)).code) _ = _
    rw [modularOutputs_code, h, modularDot_basis B π]

end Cslib.Circuits.Arithmetic
