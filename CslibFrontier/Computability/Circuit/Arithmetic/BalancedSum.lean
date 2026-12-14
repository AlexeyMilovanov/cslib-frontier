/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Computability.Circuit.Balanced

/-!
# Sums of arithmetic circuits

`Cslib.Circuits.Arithmetic.sumCircuit cs` adds the outputs of a list `cs` of single-output
arithmetic circuits on shared inputs. The additions are arranged along a balanced binary tree
(`Cslib.Circuits.Circuit.balanced`), so a nonempty sum of `k` circuits has their gates and
`k - 1` addition gates (`size_sumCircuit`); the empty sum is the constant `0`.

## Main definitions

* `Cslib.Circuits.Arithmetic.sumCircuit`: the sum of a list of single-output arithmetic circuits.

## Main results

* `Cslib.Circuits.Arithmetic.eval_sumCircuit`: it evaluates to the sum of the values of the
  circuits, in any additive monoid in which the constant `0` denotes zero.
* `Cslib.Circuits.Arithmetic.polynomial_sumCircuit`: it computes the sum of their polynomials.
* `Cslib.Circuits.Arithmetic.size_sumCircuit`: a nonempty sum of `k` circuits has their gates and
  `k - 1` additions.
-/

public section

namespace Cslib.Circuits.Arithmetic

universe u

variable {K : Type u} {n : ℕ}

/-- The sum of the single-output arithmetic circuits `cs` on shared inputs, added along a balanced
binary tree; the constant `0` when `cs` is empty. -/
@[expose] def sumCircuit [Zero K] (cs : List (Circuit (arithSignature K) n 1)) :
    Circuit (arithSignature K) n 1 :=
  Circuit.balanced (Circuit.oneGate (σ := arithSignature K) ArithOp.add _root_.id)
    (Circuit.oneGate (σ := arithSignature K) (ArithOp.const 0) Fin.elim0) cs

/-- A sum of circuits evaluates to the sum of their values, in any additive monoid in which the
constant `0` denotes zero. -/
theorem eval_sumCircuit [Zero K] {U : Type*} [AddMonoid U] [Mul U] {constant : K → U}
    (h0 : constant 0 = 0) (cs : List (Circuit (arithSignature K) n 1)) (x : Fin n → U) :
    (sumCircuit cs).eval (arithInterpretationWith K constant) x 0 =
      (cs.map fun c => c.eval (arithInterpretationWith K constant) x 0).sum := by
  have hadd (u v : Fin 1 → U) :
      (Circuit.oneGate (σ := arithSignature K) ArithOp.add _root_.id).eval
        (arithInterpretationWith K constant) (Fin.append u v) 0 = u 0 + v 0 := by
    simp only [Circuit.eval_oneGate, arithInterpretationWith_add, id_eq]
    rw [show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from rfl,
      show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) from rfl, Fin.append_left, Fin.append_right]
  have hzero : (Circuit.oneGate (σ := arithSignature K) (ArithOp.const 0) Fin.elim0).eval
      (arithInterpretationWith K constant) x 0 = 0 := by
    simp [h0]
  unfold sumCircuit
  rw [Circuit.eval_balanced,
    List.balancedFold_hom (fun f : Fin 1 → U => f 0) (op' := (· + ·)) hadd, hzero,
    List.balancedFold_eq_foldr, List.sum_eq_foldr]
  rfl

/-- A sum of circuits computes the sum of their polynomials. -/
theorem polynomial_sumCircuit [CommSemiring K] (cs : List (Circuit (arithSignature K) n 1)) :
    (sumCircuit cs).polynomial 0 = (cs.map fun c => c.polynomial 0).sum :=
  eval_sumCircuit (MvPolynomial.C_0) cs MvPolynomial.X

/-- A nonempty sum of `k` circuits has the gates of the circuits and `k - 1` additions. -/
theorem size_sumCircuit [Zero K] {cs : List (Circuit (arithSignature K) n 1)} (hcs : cs ≠ []) :
    (sumCircuit cs).size = (cs.map Circuit.size).sum + (cs.length - 1) := by
  unfold sumCircuit
  rw [Circuit.size_balanced _ _ hcs]
  simp

end Cslib.Circuits.Arithmetic
