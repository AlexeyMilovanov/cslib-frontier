/-
Copyright (c) 2026 Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.DirectSum
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.WireExponent
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Basic
import CslibFrontier.Tactic.SumRing

/-!
# Matrix rank as a spectral point on two parties

With two parties, local maps act by left and right matrix multiplication and tensor products
are Kronecker products. Ordinary matrix rank therefore gives a spectral point over any field.
Pulling it back along a cut gives the flattening rank in [OpenAI2026EuclideanSpectrum, §§2.1–2.2].
The resulting point is additive precisely when both sides of the cut are occupied.
-/

public section

namespace Cslib.PartyTensor

open scoped Kronecker Matrix

variable {K : Type*}

/-- The coefficient matrix of a two-party tensor, with party zero indexing rows. -/
@[expose] def toMatrix (t : PartyTensor K (Fin 2)) : Matrix (t.Index 0) (t.Index 1) K :=
  Matrix.of fun i j => t.entry ((piFinTwoEquiv t.Index).symm (i, j))

variable [Field K]

private theorem LocalMap.eval_matrix {s t : PartyTensor K (Fin 2)}
    (L : LocalMap K t.Index s.Index) (x : s.Index 0) (y : s.Index 1) :
    L.eval t.entry ((piFinTwoEquiv s.Index).symm (x, y)) =
      (L.matrix 0 * t.toMatrix * (L.matrix 1)ᵀ) x y := by
  rw [LocalMap.eval, ← (piFinTwoEquiv t.Index).symm.sum_comp, Fintype.sum_prod_type_right]
  sum_ring [toMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fin.prod_univ_two, piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]

private theorem rank_le_of_cover {κ : Type} [Fintype κ] (s : PartyTensor K (Fin 2))
    (b : κ → PartyTensor K (Fin 2)) (h : s.CoveredBy b) :
    s.toMatrix.rank ≤ ∑ k, (b k).toMatrix.rank := by
  obtain ⟨L, hL⟩ := h
  let M k := (L k).matrix 0 * (b k).toMatrix * ((L k).matrix 1)ᵀ
  have hM : s.toMatrix = ∑ k, M k := by
    ext i j
    rw [Matrix.sum_apply]
    exact (hL _).trans (Finset.sum_congr rfl fun k _ => LocalMap.eval_matrix (L k) i j)
  rw [hM]
  calc (∑ k, M k).rank ≤ ∑ k, (M k).rank := by
         classical
         exact Finset.le_sum_of_subadditive (Matrix.rank (R := K) (m := s.Index 0) (n := s.Index 1))
           Matrix.rank_zero.le Cslib.ForMathlib.Matrix.rank_add_le Finset.univ M
       _ ≤ _ := Finset.sum_le_sum fun k _ =>
         (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Matrix rank on two-party tensors. Pullback along a map of parties to `Fin 2` evaluates
the rank across that cut. -/
noncomputable def SpectralPoint.matrixRank (K : Type*) [Field K] : SpectralPoint K (Fin 2) where
  toFun t := t.toMatrix.rank
  nonneg _ := Nat.cast_nonneg _
  map_one := by
    have h : (1 : PartyTensor K (Fin 2)).toMatrix = 1 := by ext ⟨⟩ ⟨⟩; rfl
    rw [h, Matrix.rank_one]
    change ((Fintype.card Unit : ℕ) : ℝ) = 1
    simp
  map_mul s t := by
    have h : (s * t).toMatrix = s.toMatrix ⊗ₖ t.toMatrix := by
      ext x y
      simp only [toMatrix, Matrix.of_apply, Matrix.kroneckerMap_apply, mul_entry]
      congr 1 <;> congr 1 <;> exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    rw [h, Matrix.rank_kronecker, Nat.cast_mul]
  le_sum s b h := by exact_mod_cast rank_le_of_cover s b h

@[simp] theorem SpectralPoint.matrixRank_apply (t : PartyTensor K (Fin 2)) :
    matrixRank K t = t.toMatrix.rank := by rfl

/-- The direct sum of two-party tensors puts the original matrices on the diagonal. -/
theorem toMatrix_directSum (s t : PartyTensor K (Fin 2)) :
    (s.directSum t).toMatrix = Matrix.fromBlocks s.toMatrix 0 0 t.toMatrix := by
  ext (x | x) (y | y)
  · apply Eq.trans _ (directSum_entry_inl s t ((piFinTwoEquiv _).symm (x, y)))
    exact congrArg (s.directSum t).entry (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
  · exact directSum_entry_mixed s t _ (a := 0) (b := 1) rfl rfl
  · exact directSum_entry_mixed s t _ (a := 1) (b := 0) rfl rfl
  · apply Eq.trans _ (directSum_entry_inr s t ((piFinTwoEquiv _).symm (x, y)))
    exact congrArg (s.directSum t).entry (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

/-- The matrix-rank point is additive on block direct sums. -/
theorem SpectralPoint.matrixRank_isAdditive : (matrixRank K).IsAdditive := by
  intro s t
  calc matrixRank K (s.directSum t) = ((Matrix.fromBlocks s.toMatrix 0 0 t.toMatrix).rank : ℝ) :=
         congrArg (fun A : Matrix (s.Index 0 ⊕ t.Index 0) (s.Index 1 ⊕ t.Index 1) K =>
           (A.rank : ℝ)) (toMatrix_directSum s t)
       _ = _ := by rw [Matrix.rank_fromBlocks_zero_zero, Nat.cast_add]; rfl

/-- Flattening rank is additive on direct sums exactly when both sides of the cut are occupied.
The genuine-cut direction is the example of [OpenAI2026EuclideanSpectrum, §2.1, p. 7].
For the converse, if a side is empty the direct sum of two unit tensors has rank at most one. -/
theorem SpectralPoint.matrixRank_pull_isAdditive_iff {J : Type} [Fintype J] [DecidableEq J]
    (π : J → Fin 2) : ((matrixRank K).pull π).IsAdditive ↔ Function.Surjective π := by
  refine ⟨fun h => ?_, fun hπ => matrixRank_isAdditive.pull hπ⟩
  by_contra hn
  obtain ⟨i, hi⟩ := not_forall.mp hn
  have hp : π = fun _ => i.rev := by
    funext j
    exact (by decide : ∀ a b : Fin 2, a ≠ b → a = b.rev) _ _ (fun hj => hi ⟨j, hj⟩)
  subst π
  let F := (matrixRank K).pull (fun _ : J => i.rev)
  have hh := h (1 : PartyTensor K J) 1
  change F ((1 : PartyTensor K J).directSum 1) = F 1 + F 1 at hh
  rw [F.map_one] at hh
  have hu : F ((1 : PartyTensor K J).directSum 1) ≤ 1 :=
    (matrixRank K).toUpperFunctional.push_const_le i.rev _
  linarith

/-- On a two-party diagonal, matrix rank counts its labels, including dimension zero. -/
theorem SpectralPoint.matrixRank_unit (n : ℕ) :
    matrixRank K (unit K (Fin 2) n) = n := by
  have h : (unit K (Fin 2) n).toMatrix = (1 : Matrix (Fin n) (Fin n) K) := by
    ext x y
    exact (unit_two_entry _).trans Matrix.one_apply.symm
  exact (congrArg (fun A : Matrix (Fin n) (Fin n) K => (A.rank : ℝ)) h).trans (by simp)

/-- A binary wire has exponent one across the cut and zero when its ends coincide. -/
theorem SpectralPoint.matrixRank_wireExponent (a b : Fin 2) :
    (matrixRank K).wireExponent a b = if a = b then 0 else 1 := by
  have h : (matrixRank K).wireExponent 0 1 = 1 := by
    have hid : (![0, 1] : Fin 2 → Fin 2) = id := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    rw [wireExponent, wire, hid, (matrixRank K).congr (antisymmRel_push_id _), matrixRank_unit]
    exact Real.logb_self_eq_one (by norm_num)
  fin_cases a <;> fin_cases b <;>
    simp [wireExponent_self, (matrixRank K).wireExponent_comm 1 0, h]

end Cslib.PartyTensor
