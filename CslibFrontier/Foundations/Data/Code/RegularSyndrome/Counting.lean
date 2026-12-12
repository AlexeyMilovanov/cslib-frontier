/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.RegularSyndrome
public import Mathlib.Data.Set.Card
import CslibFrontier.Foundations.LinearAlgebra.Majorization

/-!
# Counting regular words in an affine space

A binary regular word selects one coordinate per chunk. If all differences lie in a space of
dimension `d`, at most `d` coordinates suffice to distinguish the words. Selecting `t` coordinates
in a chunk gives at most `t + 1` possible observations, including the all-zero observation.
AM–GM turns the product of these bounds into a bound depending only on the dimension and the
number of chunks. This is an original argument for this application.

## Main results

* `Cslib.Code.ncard_regularWords_mul_pow_le` bounds a family with pairwise differences in a
  fixed subspace.
* `Cslib.Code.ncard_regularSyndromeSolutions_mul_pow_le` applies the bound to a syndrome fiber.
-/

public section

namespace Cslib.Code

open Finset Module

private theorem exists_coordinate_set {ι : Type*} [Finite ι] (V : Submodule Bool (ι → Bool)) :
    ∃ S : Finset ι, S.card ≤ finrank Bool V ∧
      ∀ x ∈ V, (∀ i ∈ S, x i = 0) → x = 0 := by
  classical
  let W := BitString.submoduleZModIso ι V
  let f : ι → Module.Dual (ZMod 2) W := fun i => (LinearMap.proj i).comp W.subtype
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' (ZMod 2) f
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  refine ⟨univ.image a, ?_, ?_⟩
  · rw [card_image_of_injective _ ha, card_univ, ← BitString.finrank_submoduleZModIso]
    exact hli.fintype_card_le_finrank.trans_eq Subspace.dual_finrank_eq
  intro x hx hzero
  let y : W := ⟨BitString.toZModSpace ι x, BitString.toZModSpace_mem_submoduleZModIso.mpr hx⟩
  have hker : Submodule.span (ZMod 2) (Set.range f) ≤
      LinearMap.ker (LinearMap.applyₗ (R := ZMod 2) (M₂ := ZMod 2) y) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change BitString.bitEquiv.symm (x (a i)) = 0
    rw [hzero _ (mem_image_of_mem a (mem_univ i)), map_zero]
  funext i
  have hi := hker (Submodule.subset_span (Set.mem_range_self i))
  exact BitString.bitEquiv.symm.injective (hi.trans (map_zero BitString.bitEquiv.symm).symm)

variable {chunks chunkSize : ℕ}

private theorem ncard_le_chunk_product (A : Set (Fin chunks × Fin chunkSize → Bool))
    (hA : ∀ x ∈ A, IsRegularWord x) (S : Finset (Fin chunks × Fin chunkSize))
    (hS : ∀ x ∈ A, ∀ y ∈ A, (∀ i ∈ S, x i = y i) → x = y) :
    A.ncard ≤ ∏ i : Fin chunks, (#{p ∈ S | p.1 = i} + 1) := by
  classical
  choose pos hpos using fun x : A => (isRegularWord_iff_exists_positions x.val).mp
    (hA x x.property)
  let T (i : Fin chunks) := S.filter fun p => p.1 = i
  let encode (x : A) (i : Fin chunks) : Option ↥(T i) :=
    if h : (i, pos x i) ∈ S then some ⟨(i, pos x i), mem_filter.mpr ⟨h, rfl⟩⟩ else none
  have read (x : A) (i : Fin chunks) (j : Fin chunkSize) (h : (i, j) ∈ S) :
      x.val (i, j) = true ↔ encode x i = some ⟨(i, j), mem_filter.mpr ⟨h, rfl⟩⟩ := by
    rw [hpos x, regularWord_eq_true_iff]
    unfold encode
    split
    · simp [eq_comm]
    · rename_i hn
      simp [show j ≠ pos x i from fun he => hn (he ▸ h)]
  have hinj : Function.Injective encode := by
    intro x y he
    apply Subtype.ext
    apply hS x x.property y y.property
    rintro ⟨i, j⟩ h
    exact Bool.eq_iff_iff.mpr ((read x i j h).trans (by rw [he, ← read y i j h]))
  have hcard := Fintype.card_le_of_injective encode hinj
  simpa only [Set.fintypeCard_eq_ncard, Fintype.card_pi, Fintype.card_option,
    Fintype.card_coe, T] using hcard

/-- If every pair of words in a regular family differs by a vector in `V`, then the family
has at most `(1 + dim V / chunks) ^ chunks` members for positive `chunks`. The bound is
denominator-free and also holds for the empty product. -/
theorem ncard_regularWords_mul_pow_le (A : Set (Fin chunks × Fin chunkSize → Bool))
    (V : Submodule Bool (Fin chunks × Fin chunkSize → Bool))
    (hA : ∀ x ∈ A, IsRegularWord x) (hdiff : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ V) :
    A.ncard * chunks ^ chunks ≤ (finrank Bool V + chunks) ^ chunks := by
  obtain ⟨S, hdim, hS⟩ := exists_coordinate_set V
  have hcard := ncard_le_chunk_product A hA S fun x hx y hy he =>
    sub_eq_zero.mp (hS _ (hdiff x hx y hy) fun i hi => sub_eq_zero.mpr (he i hi))
  let t (i : Fin chunks) := #{p ∈ S | p.1 = i} + 1
  have hsum : ∑ i, t i = S.card + chunks := by
    have hc := card_eq_sum_card_fiberwise (s := S) (t := univ) (f := Prod.fst)
      (fun _ _ => mem_univ _)
    simp only [t, sum_add_distrib, ← hc, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  have hmean : (∏ i, t i) * chunks ^ chunks ≤ (∑ i, t i) ^ chunks := by
    exact_mod_cast LinearAlgebra.Majorization.ordered_ring_am_gm
      (x := fun i => (t i : ℤ)) (fun _ => by positivity)
  rw [hsum] at hmean
  exact (Nat.mul_le_mul_right _ hcard).trans
    (hmean.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hdim _) _))

/-- Bound the number of regular witnesses for a prescribed syndrome in terms of the nullity
of the parity-check matrix, uniformly over the target. -/
theorem ncard_regularSyndromeSolutions_mul_pow_le {checks : ℕ}
    (H : Matrix (Fin checks) (Fin chunks × Fin chunkSize) Bool) (y : Fin checks → Bool) :
    {x | IsRegularSyndromeSolution H y x}.ncard * chunks ^ chunks ≤
      (finrank Bool (parityCheckCode H) + chunks) ^ chunks := by
  refine ncard_regularWords_mul_pow_le _ _ (fun _ hx => hx.1) ?_
  intro x hx z hz
  rw [mem_parityCheckCode, Matrix.mulVec_sub, sub_eq_zero, ← syndrome_eq, ← syndrome_eq]
  exact hx.2.trans hz.2.symm

end Cslib.Code
