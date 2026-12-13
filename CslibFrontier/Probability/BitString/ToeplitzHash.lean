/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Probability.PairwiseIndependentHash.Toeplitz
public import CslibFrontier.Probability.UniversalHash

/-!
# Toeplitz hashing of bit strings

The Toeplitz hash `Cslib.Probability.toeplitzHash` over `Bool`, the maps `x ↦ T x + v` of bit
strings for a Toeplitz matrix `T` and an offset `v`, is pairwise independent
(`Cslib.BitString.isPairwiseIndependentHash_toeplitzHash_bool`) [Katz and Lindell,
Exercise 4.26][KatzLindell2020]. Mathlib has no `Field Bool` instance, so the field case
`Cslib.Probability.isPairwiseIndependentHash_toeplitzHash` does not apply directly; the
surjectivity of `a ↦ toeplitz a *ᵥ d` for `d ≠ 0` transfers from `ZMod 2` along the ring isomorphism
`Cslib.BitString.bitEquiv` (`Cslib.BitString.toeplitz_mulVec_surjective_bool`). From `n` bits to
`m` bits, its seeds have `n + 2 m - 1` bits, against `m n + m` for the affine family
`Cslib.BitString.LinearHash.affineHash`.

Without the offset, the linear maps `w ↦ T w` (`Cslib.BitString.toeplitzMul`, seed `L + M - 1`
bits) map every nonzero input uniformly (`Cslib.BitString.uniform_toeplitzMul_nonzero`) and are
`2 ^ (-L)`-Δ-universal (`Cslib.BitString.isDeltaUniversalHash_toeplitzMul`) and two-universal
(`Cslib.BitString.isTwoUniversal_toeplitzMul`). Both families are images of the shared additive
seed map `Cslib.Probability.toeplitzMulVecHom`.

## Main definitions

* `Cslib.BitString.toeplitzMul`: the binary linear map `w ↦ Matrix.toeplitz a *ᵥ w` from
  `BitString M` to `BitString L`, seeded by `a : BitString (L + M - 1)`.

## Main results

* `Cslib.BitString.toeplitz_mulVec_surjective_bool`: Boolean Toeplitz matrices reach every vector
  from a nonzero vector.
* `Cslib.BitString.isPairwiseIndependentHash_toeplitzHash_bool`: Toeplitz hashing of bit strings
  is pairwise independent.
* `Cslib.BitString.uniform_toeplitzMul_nonzero`: `toeplitzMul a w` is uniform on `BitString L` for
  every nonzero `w : BitString M`.
* `Cslib.BitString.isDeltaUniversalHash_toeplitzMul`: `toeplitzMul` is `2 ^ (-L)`-Δ-universal.
* `Cslib.BitString.isTwoUniversal_toeplitzMul`: linear Toeplitz hashing of bit strings is
  two-universal.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, Section 4.6][KatzLindell2020]
-/

public section

namespace Cslib.BitString

open Cslib.Probability Cslib.Probability.PMF Matrix
open scoped ENNReal

variable {m n : ℕ}

/-- **Boolean Toeplitz matrices reach every vector**: for every nonzero bit string `d`, every bit
string is `T d` for some `m × n` Toeplitz matrix `T` over `Bool`. -/
theorem toeplitz_mulVec_surjective_bool {d : Fin n → Bool} (hd : d ≠ 0) :
    Function.Surjective fun a : Fin (m + n - 1) → Bool => toeplitz a *ᵥ d := by
  intro c
  have hd' : (bitEquiv.symm ∘ d : Fin n → ZMod 2) ≠ 0 := fun h =>
    hd (funext fun j => by simpa using congrArg bitEquiv (congrFun h j))
  obtain ⟨a, ha⟩ := toeplitz_mulVec_surjective (m := m) hd' (bitEquiv.symm ∘ c)
  refine ⟨bitEquiv ∘ a, funext fun i => ?_⟩
  simpa only [mulVec, dotProduct, toeplitz_apply, map_sum, map_mul, Function.comp_apply,
    RingEquiv.apply_symm_apply] using congrArg bitEquiv (congrFun ha i)

/-- **Toeplitz hashing of bit strings is pairwise independent**: the maps `x ↦ T x + v` from
`n`-bit strings to `m`-bit strings, for a uniformly random `m × n` Toeplitz matrix `T` over `Bool`
and an independent uniformly random offset `v`, form a pairwise independent hash family [Katz and
Lindell, Exercise 4.26][KatzLindell2020]. -/
theorem isPairwiseIndependentHash_toeplitzHash_bool :
    IsPairwiseIndependentHash
      (toeplitzHash : (Fin (m + n - 1) → Bool) × (Fin m → Bool) → (Fin n → Bool) → Fin m → Bool) :=
  isPairwiseIndependentHash_add_of_surjective toeplitzMulVecHom
    fun _ _ hx c => (toeplitz_mulVec_surjective_bool (m := m) (sub_ne_zero.2 hx) c).imp
      fun _ ha => by simpa only [toeplitzMulVecHom_apply, mulVec_sub] using ha

/-- The binary linear Toeplitz hash `w ↦ Matrix.toeplitz a *ᵥ w` from `M`-bit strings to
`L`-bit strings, seeded by `a : BitString (L + M - 1)`. -/
@[expose] def toeplitzMul {L M : ℕ} (a : BitString (L + M - 1)) (w : BitString M) : BitString L :=
  toeplitz a *ᵥ w

/-- Applying `toeplitzMul a` to `w` computes `Matrix.toeplitz a *ᵥ w`. -/
@[simp] theorem toeplitzMul_apply {L M : ℕ} (a : BitString (L + M - 1)) (w : BitString M) :
    toeplitzMul a w = toeplitz a *ᵥ w :=
  rfl

/-- For every nonzero `w : BitString M`, `toeplitzMul a w` is uniformly distributed on `BitString L`
when `a` is uniform. -/
theorem uniform_toeplitzMul_nonzero {L M : ℕ} {w : BitString M} (hw : w ≠ 0) :
    (PMF.uniformOfFintype (BitString (L + M - 1))).map (fun a => toeplitzMul a w) =
      PMF.uniformOfFintype (BitString L) :=
  uniformOfFintype_map_addHom
    ((Pi.evalAddMonoidHom (fun _ : Fin M → Bool => Fin L → Bool) w).comp toeplitzMulVecHom)
    (toeplitz_mulVec_surjective_bool (m := L) hw)

/-- The binary Toeplitz family `toeplitzMul` is `2 ^ (-L)`-Δ-universal. -/
theorem isDeltaUniversalHash_toeplitzMul (L M : ℕ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (BitString (L + M - 1)))
      (toeplitzMul (L := L) (M := M)) (Fintype.card (BitString L) : ℝ≥0∞)⁻¹ := by
  refine IsDeltaUniversalHash.of_map_sub_eq_uniform fun w w' hne => ?_
  have hsub (a : BitString (L + M - 1)) :
      toeplitzMul a w - toeplitzMul a w' = toeplitzMul a (w - w') := by
    simp [toeplitzMul, mulVec_sub]
  simp_rw [hsub]
  exact uniform_toeplitzMul_nonzero (sub_ne_zero.2 hne)

/-- **Linear Boolean Toeplitz hashing is two-universal**: without an additive offset, multiplying
`w : BitString M` by a uniformly random `L × M` Boolean Toeplitz matrix has collision probability
at most `2⁻ᴸ` on distinct inputs (via `isDeltaUniversalHash_toeplitzMul`). At the all-zero input a
linear Toeplitz hash always returns zero, so the affine sibling's uniform-marginal conclusion
requires the random offset [Katz and Lindell, 3rd ed., Exercise 4.26, p. 144 (locator not verified
against primary PDF)][KatzLindell2020]. -/
theorem isTwoUniversal_toeplitzMul (L M : ℕ) :
    IsTwoUniversal (PMF.uniformOfFintype (BitString (L + M - 1))) (toeplitzMul (L := L) (M := M)) :=
  (isDeltaUniversalHash_toeplitzMul L M).isTwoUniversal

end Cslib.BitString
