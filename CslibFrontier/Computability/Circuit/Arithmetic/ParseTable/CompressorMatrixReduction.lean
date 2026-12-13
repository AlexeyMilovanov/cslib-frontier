/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Field.ZMod

/-!
# Reducing algebraic compressor constants modulo a varying prime

The compressor uses a fixed finite list of scalars. Multiplication by each scalar
on their common number field is a rational matrix. Inverting one common denominator
allows reduction of every matrix product at every prime outside its divisors.
The number of rows stays fixed as the input size and the prime vary.

## Main results

* `exists_compressor_matrix_reduction` chooses a common matrix size and a finite
  set of excluded primes before the identity and its exponents are specified.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

private theorem common_denominators {ι : Type} [Finite ι] (a : ι → ℚ) :
    ∃ E : ℕ, 0 < E ∧ ∃ (f : Localization.Away (E : ℤ) →+* ℚ),
      Function.Injective f ∧ ∀ i, ∃ b, f b = a i := by
  classical
  let := Fintype.ofFinite ι
  let E := ∏ i, (a i).den
  have hE : 0 < E := Finset.prod_pos fun i _ => Rat.den_pos _
  let R := Localization.Away (E : ℤ)
  let f : R →+* ℚ := IsLocalization.Away.lift (E : ℤ) (g := Int.castRingHom ℚ)
    (by simp [hE.ne'])
  refine ⟨E, hE, f, ?_, ?_⟩
  · apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers (E : ℤ)) R
    intro x hx
    rw [show x = 0 by simpa using hx, map_zero]
  · intro i
    have hd : (a i).den ∣ E := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hu : IsUnit ((a i).den : R) := by
      have h := IsLocalization.Away.algebraMap_isUnit (S := R) (E : ℤ)
      rw [map_natCast] at h
      exact isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) h
    refine ⟨(a i).num * (↑hu.unit⁻¹ : R), ?_⟩
    rw [map_mul, map_intCast, map_units_inv, IsUnit.unit_spec, map_natCast,
      ← div_eq_mul_inv, Rat.num_div_den]

/-- Specialization preserves identities between sums of compressor monomials with natural
coefficients and a natural constant, with no bound on the exponents. The matrix size
and the excluded factor depend only on
the original list of algebraic constants. -/
theorem exists_compressor_matrix_reduction {s : ℕ} (a : Fin s → AlgebraicClosure ℚ) :
    ∃ E d : ℕ, 0 < E ∧ 0 < d ∧ ∀ p : ℕ, p.Prime → ¬p ∣ E →
      ∃ A : Fin s → Matrix (Fin d) (Fin d) (ZMod p),
        ∀ (ι : Type) [Fintype ι] (w : ι → ℕ) (t : ι → Fin s → ℕ) (k : ℕ),
          ∑ x, (w x : AlgebraicClosure ℚ) * ∏ i, a i ^ t x i = k →
          ∑ x, (w x : Matrix (Fin d) (Fin d) (ZMod p)) *
            (List.ofFn fun i => A i ^ t x i).prod = k := by
  classical
  let T := IntermediateField.adjoin ℚ (Set.range a)
  let : Finite (Set.range a) := (Set.finite_range a).to_subtype
  let : FiniteDimensional ℚ T := inferInstanceAs
    (FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range a)))
  let b (i : Fin s) : T := ⟨a i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)⟩
  let d := Module.finrank ℚ T
  let L := Algebra.leftMulMatrix (Module.finBasis ℚ T)
  let C (u : Fin s × Fin d × Fin d) := L (b u.1) u.2.1 u.2.2
  obtain ⟨E, hE, f, hf, hc⟩ := common_denominators C
  choose c h using hc
  let R := Localization.Away (E : ℤ)
  let B (i : Fin s) : Matrix (Fin d) (Fin d) R := Matrix.of fun j k => c (i, j, k)
  have hB (i) : f.mapMatrix (B i) = L (b i) := by
    ext j k
    exact h (i, j, k)
  refine ⟨E, d, hE, Module.finrank_pos, ?_⟩
  intro p hp hg
  let : Fact p.Prime := ⟨hp⟩
  let g : R →+* ZMod p := IsLocalization.Away.lift (E : ℤ) (g := Int.castRingHom (ZMod p))
    (by simpa [isUnit_iff_ne_zero, ZMod.natCast_eq_zero_iff] using hg)
  refine ⟨fun i => g.mapMatrix (B i), ?_⟩
  intro ι _ w t k hk
  have ht : ∑ x, (w x : T) * (List.ofFn fun i => b i ^ t x i).prod = k := by
    apply T.subtype.injective
    have hb (i) : T.subtype (b i) = a i := rfl
    simpa only [map_sum, map_mul, map_natCast, List.prod_ofFn, map_prod, map_pow, hb] using hk
  have hr : ∑ x, (w x : Matrix (Fin d) (Fin d) R) *
      (List.ofFn fun i => B i ^ t x i).prod = k := by
    apply (show Function.Injective (f.mapMatrix (m := Fin d)) from Matrix.map_injective hf)
    simpa only [map_sum, map_mul, map_list_prod, List.map_ofFn, Function.comp_def,
      map_natCast, map_pow, hB] using congrArg L ht
  simpa only [map_sum, map_mul, map_list_prod, List.map_ofFn, Function.comp_def,
    map_natCast, map_pow] using congrArg (g.mapMatrix (m := Fin d)) hr

end Cslib.Circuits.Arithmetic.ParseTable
