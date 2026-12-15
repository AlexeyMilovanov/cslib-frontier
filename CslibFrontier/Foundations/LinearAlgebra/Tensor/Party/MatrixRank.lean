/-
Copyright (c) 2026 Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Semiring
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.WireExponent
public import Mathlib.Algebra.Order.Hom.Ring
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.SumRing

/-!
# Matrix rank classifies two-party tensors

Local maps on two parties act by left and right matrix multiplication. Over a field, a
matrix of rank `r` factors through the identity of size `r`, and that identity factors
through the matrix. Thus matrix rank identifies the ordered semiring of mutual restriction
classes with `ℕ`. This gives both the spectral point and the exact cost of a finite cover.

Pulling it back along a cut gives the flattening rank in [OpenAI2026EuclideanSpectrum, §§2.1–2.2].
The resulting point is additive precisely when both sides of the cut are occupied.

## Main results

* `antisymmRel_unit_rank`, `le_iff_rank_toMatrix_le`: the diagonal normal form and restriction
  criterion, including rectangular matrices and rank zero.
* `SpectralPoint.apply_two`, `SpectralPoint.bijective_wireExponent`: the full interval of
  two-party points, including the endpoints.
* `matrixRankEquiv`: the order-preserving semiring isomorphism to `ℕ`.
* `coveredBy_iff_rank_le_sum`: a family covers a tensor exactly when its total rank suffices.
* `SpectralPoint.matrixRank_pull_isAdditive_iff`: additivity across a cut.
-/

public section

namespace Cslib.PartyTensor

open scoped Matrix

variable {K : Type*}

/-- The coefficient matrix of a two-party tensor, with party zero indexing rows. -/
@[expose] def toMatrix (t : PartyTensor K (Fin 2)) : Matrix (t.Index 0) (t.Index 1) K :=
  Matrix.of fun i j => t.entry ((piFinTwoEquiv t.Index).symm (i, j))

section

variable [CommSemiring K]

private theorem LocalMap.eval_matrix {s t : PartyTensor K (Fin 2)}
    (L : LocalMap K t.Index s.Index) (x : s.Index 0) (y : s.Index 1) :
    L.eval t.entry ((piFinTwoEquiv s.Index).symm (x, y)) =
      (L.matrix 0 * t.toMatrix * (L.matrix 1)ᵀ) x y := by
  rw [LocalMap.eval, ← (piFinTwoEquiv t.Index).symm.sum_comp, Fintype.sum_prod_type_right]
  sum_ring [toMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fin.prod_univ_two, piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]

private theorem le_iff_exists_mul_mul {s t : PartyTensor K (Fin 2)} :
    s ≤ t ↔ ∃ (L : Matrix (s.Index 0) (t.Index 0) K) (R : Matrix (t.Index 1) (s.Index 1) K),
      s.toMatrix = L * t.toMatrix * R := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.matrix 0, (f.matrix 1)ᵀ, Matrix.ext fun x y =>
      (congrFun hf _).symm.trans (f.eval_matrix x y)⟩
  · rintro ⟨L, R, h⟩
    let f : LocalMap K t.Index s.Index :=
      ⟨(piFinTwoEquiv fun p => Matrix (s.Index p) (t.Index p) K).symm (L, Rᵀ)⟩
    refine ⟨f, funext fun z => ?_⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := (piFinTwoEquiv s.Index).symm.surjective z
    exact (f.eval_matrix x y).trans (congrArg (fun A => A x y) h.symm)

private theorem toMatrix_unit (n : ℕ) :
    (unit K (Fin 2) n).toMatrix = (1 : Matrix (Fin n) (Fin n) K) := by
  ext x y
  exact (unit_two_entry _).trans Matrix.one_apply.symm

end

variable [Field K]

private theorem rank_toMatrix_unit (n : ℕ) : (unit K (Fin 2) n).toMatrix.rank = n :=
  (congrArg (fun M : Matrix (Fin n) (Fin n) K => M.rank) (toMatrix_unit n)).trans
    (Matrix.rank_one.trans (Fintype.card_fin n))

/-- Each two-party tensor is mutually restrictable with the diagonal of its matrix rank. -/
theorem antisymmRel_unit_rank (t : PartyTensor K (Fin 2)) :
    AntisymmRel (· ≤ ·) t (unit K (Fin 2) t.toMatrix.rank) := by
  obtain ⟨C, D, h⟩ := t.toMatrix.exists_eq_mul_rank
  obtain ⟨L, R, h'⟩ := t.toMatrix.exists_mul_mul_eq_one_rank
  refine ⟨le_iff_exists_mul_mul.mpr ⟨C, D, ?_⟩,
    le_iff_exists_mul_mul.mpr ⟨L, R, (toMatrix_unit _).trans h'.symm⟩⟩
  rw [toMatrix_unit]
  exact h.trans (congrArg (· * D) (Matrix.mul_one C).symm)

/-- Ordinary two-party restriction is exactly comparison of matrix ranks. -/
theorem le_iff_rank_toMatrix_le {s t : PartyTensor K (Fin 2)} :
    s ≤ t ↔ s.toMatrix.rank ≤ t.toMatrix.rank := by
  refine ⟨fun h => ?_, fun h => (antisymmRel_unit_rank s).le.trans
    ((unit_le_unit h).trans (antisymmRel_unit_rank t).ge)⟩
  obtain ⟨L, R, h⟩ := le_iff_exists_mul_mul.mp h
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Matrix rank identifies the two-party restriction semiring with the natural numbers.
The inverse sends `n` to the class of the diagonal of size `n`. -/
noncomputable def matrixRankEquiv (K : Type*) [Field K] :
    Antisymmetrization (PartyTensor K (Fin 2)) (· ≤ ·) ≃+*o ℕ :=
  OrderRingIso.symm {
    toFun := Nat.cast
    invFun := Quotient.lift (fun t : PartyTensor K (Fin 2) => t.toMatrix.rank)
      fun _ _ h => le_antisymm (le_iff_rank_toMatrix_le.mp h.1) (le_iff_rank_toMatrix_le.mp h.2)
    left_inv n := by
      rw [← toAntisymmetrization_unit]
      exact rank_toMatrix_unit n
    right_inv x := by
      induction x using Antisymmetrization.ind with | _ t
      rw [← toAntisymmetrization_unit]
      exact (toAntisymmetrization_eq _ _ _).mpr (antisymmRel_unit_rank t).symm
    map_mul' := Nat.cast_mul
    map_add' := Nat.cast_add
    map_le_map_iff' {_ _} := by
      rw [← toAntisymmetrization_unit, ← toAntisymmetrization_unit,
        toAntisymmetrization_le_toAntisymmetrization_iff, le_iff_rank_toMatrix_le,
        rank_toMatrix_unit, rank_toMatrix_unit] }

@[simp] theorem matrixRankEquiv_apply (t : PartyTensor K (Fin 2)) :
    matrixRankEquiv K (toAntisymmetrization (· ≤ ·) t) = t.toMatrix.rank := by rfl

/-- A two-party cover exists exactly when the total matrix rank of the family suffices. -/
theorem coveredBy_iff_rank_le_sum {κ : Type} [Fintype κ] {s : PartyTensor K (Fin 2)}
    {b : κ → PartyTensor K (Fin 2)} :
    s.CoveredBy b ↔ s.toMatrix.rank ≤ ∑ k, (b k).toMatrix.rank := by
  rw [← toAntisymmetrization_le_sum_iff, ← map_le_map_iff (matrixRankEquiv K), map_sum]
  simp only [matrixRankEquiv_apply]

/-- Matrix rank on two-party tensors. Pullback along a map of parties to `Fin 2` evaluates
the rank across that cut. -/
noncomputable def SpectralPoint.matrixRank (K : Type*) [Field K] : SpectralPoint K (Fin 2) where
  toFun t := matrixRankEquiv K (toAntisymmetrization (· ≤ ·) t)
  nonneg _ := Nat.cast_nonneg _
  map_one := by rw [toAntisymmetrization_one, _root_.map_one, Nat.cast_one]
  map_mul s t := by rw [toAntisymmetrization_mul, _root_.map_mul, Nat.cast_mul]
  le_sum _ _ h := by exact_mod_cast coveredBy_iff_rank_le_sum.mp h

@[simp] theorem SpectralPoint.matrixRank_apply (t : PartyTensor K (Fin 2)) :
    matrixRank K t = t.toMatrix.rank := by rfl

/-- The direct sum of two-party tensors puts the original matrices on the diagonal. -/
theorem toMatrix_directSum {K : Type*} [AddZeroClass K] (s t : PartyTensor K (Fin 2)) :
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
  simp only [matrixRank_apply, ← matrixRankEquiv_apply, toAntisymmetrization_directSum,
    map_add, Nat.cast_add]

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
  rw [matrixRank_apply, rank_toMatrix_unit]

private theorem wire_eq_unit (F : SpectralPoint K (Fin 2)) (n : ℕ) :
    F (wire K n 0 1) = F (unit K (Fin 2) n) := by
  have h : (![0, 1] : Fin 2 → Fin 2) = id := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  rw [wire, h, F.congr (antisymmRel_push_id _)]

/-- A binary wire has exponent one across the cut and zero when its ends coincide. -/
theorem SpectralPoint.matrixRank_wireExponent (a b : Fin 2) :
    (matrixRank K).wireExponent a b = if a = b then 0 else 1 := by
  have h : (matrixRank K).wireExponent 0 1 = 1 := by
    rw [wireExponent, wire_eq_unit, matrixRank_unit]
    exact Real.logb_self_eq_one (by norm_num)
  fin_cases a <;> fin_cases b <;>
    simp [wireExponent_self, (matrixRank K).wireExponent_comm 1 0, h]

/-- A two-party spectral point evaluates a matrix of positive rank by raising the rank
to its wire exponent. At rank zero the value is zero even for the support point. -/
theorem SpectralPoint.apply_two (F : SpectralPoint K (Fin 2)) (t : PartyTensor K (Fin 2)) :
    F t = if t.toMatrix.rank = 0 then 0 else (t.toMatrix.rank : ℝ) ^ F.wireExponent 0 1 := by
  rw [F.congr (antisymmRel_unit_rank t)]
  split
  · rename_i h
    rw [h]
    exact F.toUpperFunctional.eq_zero (fun x => Fin.elim0 (x 0))
  · rename_i h
    rw [← wire_eq_unit, F.apply_wire 0 1 (Nat.pos_of_ne_zero h)]

/-- On two parties the full family of subadditive spectral points is parametrized
by the unit interval. Its endpoints are support and ordinary matrix rank. -/
theorem SpectralPoint.bijective_wireExponent (K : Type*) [Field K] :
    Function.Bijective (fun F : SpectralPoint K (Fin 2) =>
      (⟨F.wireExponent 0 1, F.wireExponent_nonneg _ _, F.wireExponent_le_one _ _⟩ :
        Set.Icc (0 : ℝ) 1)) := by
  constructor
  · intro F G h
    have he : F.wireExponent 0 1 = G.wireExponent 0 1 := congrArg Subtype.val h
    exact ext fun t => by rw [F.apply_two, G.apply_two, he]
  · rintro ⟨s, h0, h1⟩
    rcases h0.eq_or_lt with rfl | hs
    · exact ⟨support K _, Subtype.ext (wireExponent_support 0 1)⟩
    refine ⟨(matrixRank K).rpow s hs h1, Subtype.ext ?_⟩
    change ((matrixRank K).rpow s hs h1).wireExponent 0 1 = s
    simp [wireExponent_rpow, matrixRank_wireExponent]

end Cslib.PartyTensor
