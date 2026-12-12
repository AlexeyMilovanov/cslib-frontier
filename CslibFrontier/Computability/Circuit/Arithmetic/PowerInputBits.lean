/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Synthesis
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Arithmetic circuits with binary powering inputs

The exponent's bits can be input wires. At each bit a circuit squares the
higher part once and uses an arithmetic selector between the base and one.
This realizes the variable-exponent step of the local Cartier evaluator.

## Main definitions

* `powerByInputBits` repeatedly squares the value for the higher bits and applies
  the low-bit selector on the right.

## Main results

* `powerByInputBits_bitVal` identifies `powerByInputBits` on Boolean digits with powering.
* `Synthesis.powerByInputBits` uses at most four gates per input bit.
-/

public section

namespace Cslib.Circuits

variable {K : Type*} {n : ℕ}

/-- Evaluate a least-significant-first exponent with the base represented by its
value minus one. -/
def powerByInputBits [One K] [Add K] [Mul K] (shift : K) : {w : ℕ} → (Fin w → K) → K
  | 0, _ => 1
  | _w + 1, bits =>
    let y := powerByInputBits shift (bits ∘ Fin.succ)
    y * y * (1 + bits 0 * shift)

/-- With Boolean input wires, the arithmetic readout is exactly the power
of the base given by the binary exponent. -/
theorem powerByInputBits_bitVal [Ring K] (base : K) {w : ℕ} (bits : BitString w) :
    powerByInputBits (base - 1) (fun j => BitString.bitVal K (bits j)) =
      base ^ (BitString.equivFin w bits).val := by
  induction w with
  | zero => simp [powerByInputBits]
  | succ w ih =>
    let high : BitString w := bits ∘ Fin.succ
    have hcons : bits = Fin.cons (bits 0) high := by
      funext i
      exact Fin.cases (by simp) (fun i => by simp [high]) i
    have he : (BitString.equivFin (w + 1) bits).val =
        (bits 0).toNat + 2 * (BitString.equivFin w high).val := by
      conv_lhs => rw [hcons]
      rw [BitString.val_equivFin_cons]
    rw [powerByInputBits, show (fun j : Fin (w + 1) => BitString.bitVal K (bits j)) ∘ Fin.succ =
      (fun j => BitString.bitVal K (high j)) from rfl, ih high, he,
      Nat.add_comm (bits 0).toNat, pow_add, Nat.mul_comm 2, pow_mul]
    cases bits 0 <;> simp [pow_two, add_comm]

/-- The exponent wires, the shifted base, and the constant one suffice to
synthesize the power using at most four gates per bit. -/
theorem Synthesis.powerByInputBits [Semiring K]
    {S : Set ((Fin n → K) → K)} {shift : (Fin n → K) → K} {w : ℕ}
    (digits : Fin w → (Fin n → K) → K) (hshift : shift ∈ S)
    (hdigits : ∀ i, digits i ∈ S) (hone : (fun _ => 1) ∈ S) :
    Synthesis (arithInterpretation K) S
      {fun x => powerByInputBits (shift x) (fun i => digits i x)} (4 * w) := by
  induction w with
  | zero =>
    change Synthesis (arithInterpretation K) S {fun _ => 1} (4 * 0)
    exact Synthesis.of_mem hone
  | succ w ih =>
    have hprev := ih (digits ∘ Fin.succ) (fun i => hdigits i.succ)
    let y (x : Fin n → K) := Circuits.powerByInputBits (shift x) fun i => digits i.succ x
    have hs : Synthesis (arithInterpretation K) S {fun x => y x * y x} (4 * w + 1) :=
      hprev.unary .mul
    have ht : Synthesis (arithInterpretation K) S
        {fun x => 1 + digits 0 x * shift x} 2 :=
      (Synthesis.arith_mul (constant := id) (hdigits 0) hshift).trans
        (Synthesis.arith_add (Set.mem_union_left _ hone) (Set.mem_union_right _ rfl))
    have h := hs.combine ht (Synthesis.arith_mul (constant := id)
      (f := fun x => y x * y x) (g := fun x => 1 + digits 0 x * shift x) (by simp) (by simp))
    change Synthesis (arithInterpretation K) S
      {fun x => y x * y x * (1 + digits 0 x * shift x)} (4 * (w + 1))
    exact h.mono Set.Subset.rfl Set.Subset.rfl (by omega)

end Cslib.Circuits
