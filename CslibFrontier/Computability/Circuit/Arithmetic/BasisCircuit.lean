/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Synthesis
import CslibFrontier.Computability.Circuit.Synthesis

/-!
# Arithmetic circuits in basis coordinates

A basis of a finite free algebra over a commutative semiring lets us simulate
arithmetic circuits over the algebra by circuits over the base. For each output
coordinate, a multiplication gate computes a bilinear form in the input coordinates.
Previously computed wires remain available to later gates.

## Main results

* `Cslib.Circuits.Arithmetic.exists_basis_coordinate_circuit`: simulate a circuit
  with at most `b * (1 + 4 * b ^ 2)` base gates per gate for a basis of size `b`.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Synthesis Finset

variable {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E] {b N : ℕ}

private theorem basis_mul_coordinate (B : Module.Basis (Fin b) R E)
    (x y : E) (l : Fin b) :
    B.equivFun (x * y) l = ∑ ij : Fin b × Fin b,
      B.equivFun x ij.1 * B.equivFun y ij.2 * B.equivFun (B ij.1 * B ij.2) l := by
  conv_lhs =>
    rw [← B.sum_equivFun x, ← B.sum_equivFun y, sum_mul]
    simp only [mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, map_sum]
  simp [Fintype.sum_prod_type, mul_comm]

private theorem synthesizeBasisGate (B : Module.Basis (Fin b) R E)
    {S : Set ((Fin N → R) → R)} (op : ArithOp E)
    (args : Fin ((arithSignature E).Arity op) → (Fin N → R) → E)
    (h : ∀ i j, (fun x => B.equivFun (args i x) j) ∈ S) (l : Fin b) :
    Synthesis (arithInterpretation R) S
      {fun x => B.equivFun (arithInterpretation E op (fun a => args a x)) l}
      (1 + 4 * b ^ 2) := by
  cases op with
  | const c =>
    exact (Synthesis.arith_const (constant := id) (B.equivFun c l)).mono Set.Subset.rfl
      Set.Subset.rfl (Nat.le_add_right ..)
  | add =>
    have hs := Synthesis.arith_add (constant := id) (h 0 l) (h 1 l)
    have he : (fun x => B.equivFun (arithInterpretation E .add (fun a => args a x)) l) =
        fun x => B.equivFun (args 0 x) l + B.equivFun (args 1 x) l := by
      funext x
      simp [arithInterpretation, arithInterpretationWith]
    rw [he]
    exact hs.mono Set.Subset.rfl Set.Subset.rfl (Nat.le_add_right ..)
  | mul =>
    let zero : (Fin N → R) → R := fun _ => 0
    let term (ij : Fin b × Fin b) (x : Fin N → R) :=
      B.equivFun (args 0 x) ij.1 * B.equivFun (args 1 x) ij.2 *
        B.equivFun (B ij.1 * B ij.2) l
    have hz : Synthesis (arithInterpretation R) S {zero} 1 :=
      Synthesis.arith_const (constant := id) 0
    have hterm (ij : Fin b × Fin b) :
        Synthesis (arithInterpretation R) (S ∪ {zero}) {term ij} 3 := by
      have hxy := Synthesis.arith_mul (constant := id)
        (Set.mem_union_left {zero} (h 0 ij.1)) (Set.mem_union_left {zero} (h 1 ij.2))
      exact hxy.combine (Synthesis.arith_const (constant := id) (B.equivFun (B ij.1 * B ij.2) l))
        (Synthesis.arith_mul (constant := id) (by simp) (by simp))
    have hs := hz.trans (Synthesis.arith_sum (constant := id) univ term
      (fun _ => 3) (Set.mem_union_right _ rfl) (fun ij _ => hterm ij))
    have he : (fun x => B.equivFun (arithInterpretation E .mul (fun a => args a x)) l) =
        fun x => ∑ ij, term ij x := by
      funext x
      exact basis_mul_coordinate B (args 0 x) (args 1 x) l
    rw [he]
    refine hs.mono Set.Subset.rfl Set.Subset.rfl ?_
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Nat.nsmul_eq_mul]
    simp [pow_two, mul_comm]

/-- Replace each input and output by its block of `b` basis coordinates.
The new circuit uses at most `b * (1 + 4 * b ^ 2)` gates over `R` per gate over `E`. -/
theorem exists_basis_coordinate_circuit (B : Module.Basis (Fin b) R E) {L M : ℕ}
    (c : Circuit (arithSignature E) L M) :
    ∃ d : Circuit (arithSignature R) (L * b) (M * b),
      (∀ x : Fin L → E, ∀ i j,
        d.eval (arithInterpretation R)
          (fun k => B.equivFun (x (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2)
          (finProdFinEquiv (i, j)) = B.equivFun (c.eval (arithInterpretation E) x i) j) ∧
      d.size ≤ c.size * (b * (1 + 4 * b ^ 2)) := by
  let φ (i : Fin L) (x : Fin (L * b) → R) :=
    B.equivFun.symm (fun j => x (finProdFinEquiv (i, j)))
  have hφ (i : Fin L) (j : Fin b) :
      (fun x => B.equivFun (φ i x) j) ∈ inputs (L * b) :=
    ⟨finProdFinEquiv (i, j), funext fun x => by
      change x (finProdFinEquiv (i, j)) = B.equivFun (φ i x) j
      exact (congrFun (B.equivFun.apply_symm_apply
        (fun j' => x (finProdFinEquiv (i, j')))) j).symm⟩
  let out (ij : Fin (M * b)) (x : Fin (L * b) → R) :=
    B.equivFun (c.eval (arithInterpretation E) (fun k => φ k x) (finProdFinEquiv.symm ij).1)
      (finProdFinEquiv.symm ij).2
  have h := Synthesis.encodeProgram (I := arithInterpretation R) (arithInterpretation E)
    B.equivFun (cost := 1 + 4 * b ^ 2) (synthesizeBasisGate B) c.program φ hφ
  obtain ⟨d, hd, hsize⟩ := (h.mono Set.Subset.rfl
    (t' := Set.range out) (by
      rintro _ ⟨ij, rfl⟩
      exact ⟨(c.outputs (finProdFinEquiv.symm ij).1, (finProdFinEquiv.symm ij).2), rfl⟩)
    le_rfl).exists_circuit_outputs
  refine ⟨d, fun x i j => ?_, hsize⟩
  let y (v : Fin (L * b)) := B.equivFun (x (finProdFinEquiv.symm v).1) (finProdFinEquiv.symm v).2
  have hxy : (fun k => φ k y) = x := by
    funext k
    simp only [φ, y, Equiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  simpa only [out, Equiv.symm_apply_apply, hxy] using congrFun (hd y) (finProdFinEquiv (i, j))

end Cslib.Circuits.Arithmetic
