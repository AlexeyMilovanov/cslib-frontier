/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.Data.ZMod.Defs

/-!
# Cyclic convolution of bit strings

Mathlib represents cyclic convolution as a circulant matrix-vector product. Over the Boolean ring,
this operation is commutative and associative, and multiplies Hamming weights submultiplicatively
(`weight (circulant x *ᵥ y) ≤ weight x * weight y`). The results below expose those generator-level
laws directly, complementing Mathlib's matrix product laws.

## Main results

* `Cslib.BitString.circulant_mulVec_comm`: binary cyclic convolution is commutative.
* `Cslib.BitString.circulant_mulVec_assoc`: binary cyclic convolution is associative.
* `Cslib.BitString.weight_circulant_mulVec_le`: Hamming weight bound for binary cyclic convolution.
-/

public section

namespace Cslib.BitString

open Matrix

/-- Binary cyclic convolution is commutative. -/
theorem circulant_mulVec_comm {n : ℕ} (x y : BitString n) :
    circulant x *ᵥ y = circulant y *ᵥ x := by
  apply Fin.circulant_injective n
  simpa only [Fin.circulant_mul] using Fin.circulant_mul_comm x y

/-- Binary cyclic convolution is associative. -/
theorem circulant_mulVec_assoc {n : ℕ} (x y z : BitString n) :
    circulant (circulant x *ᵥ y) *ᵥ z = circulant x *ᵥ (circulant y *ᵥ z) := by
  simp only [← Fin.circulant_mul, mulVec_mulVec]

private theorem exists_mul_of_circulant_mulVec_eq_true {n : ℕ} (x y : BitString n) {i : Fin n}
    (hi : (circulant x *ᵥ y) i = true) :
    ∃ j : Fin n, x (i - j) = true ∧ y j = true := by
  by_contra h
  push Not at h
  have hzero : (circulant x *ᵥ y) i = false := by
    change ∑ j : Fin n, circulant x i j * y j = false
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.circulant_apply]
    cases hx : x (i - j) with
    | false => rfl
    | true =>
      have hy : y j = false := Bool.eq_false_iff.mpr (h j hx)
      rw [hy]
      rfl
  simp [hzero] at hi

/-- Binary cyclic convolution is submultiplicative in Hamming weight:
`weight (circulant x *ᵥ y) ≤ weight x * weight y`. -/
theorem weight_circulant_mulVec_le {n : ℕ} (x y : BitString n) :
    weight (circulant x *ᵥ y) ≤ weight x * weight y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [weight_eq_sum_toNat]
  have : NeZero n := ⟨hn.ne'⟩
  rw [weight_eq_card_subtype, weight_eq_card_subtype, weight_eq_card_subtype, ← Fintype.card_prod]
  let f : {i : Fin n // (circulant x *ᵥ y) i = true} →
      {a : Fin n // x a = true} × {b : Fin n // y b = true} := fun i =>
    let hj := exists_mul_of_circulant_mulVec_eq_true x y i.property
    (⟨i.val - hj.choose, hj.choose_spec.1⟩, ⟨hj.choose, hj.choose_spec.2⟩)
  refine Fintype.card_le_of_injective f fun a b hab => ?_
  have h₁ : a.val - (exists_mul_of_circulant_mulVec_eq_true x y a.property).choose =
      b.val - (exists_mul_of_circulant_mulVec_eq_true x y b.property).choose :=
    congrArg (fun p => p.1.val) hab
  have h₂ : (exists_mul_of_circulant_mulVec_eq_true x y a.property).choose =
      (exists_mul_of_circulant_mulVec_eq_true x y b.property).choose :=
    congrArg (fun p => p.2.val) hab
  have h₃ : a.val = b.val := by
    rw [← sub_add_cancel a.val
        (exists_mul_of_circulant_mulVec_eq_true x y a.property).choose,
      h₁, h₂, sub_add_cancel]
  exact Subtype.ext h₃

end Cslib.BitString
