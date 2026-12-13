/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.HashFamily
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Probability.LinearCombination
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Product

/-!
# Uniform finite-field matrix hashing

A uniform matrix over a finite field maps every nonzero vector to a uniform vector. Consequently,
ordinary matrix-vector multiplication satisfies the existing `IsDeltaUniversalHash` predicate.
These are finite probability laws, with no claim about sampling the matrix with bounded fair coins.

## Main results

* `uniformOfFintype_map_mulVec`: uniform output at each fixed nonzero input.
* `isDeltaUniversalHash_mulVec`: distinct inputs have uniformly distributed hash differences.
* `toOuterMeasure_uniform_matrix_mulVec_eq_le`, `prob_uniform_matrix_mulVec_eq_le`: uniform-matrix
  linear collision bound `((2 : ℝ≥0∞) ^ m)⁻¹` over arbitrary finite rings (including composite
  `ZMod (2 ^ w)`).

The proofs reuse surjectivity of scalar linear combinations and uniformity under surjective
additive homomorphisms. These elementary API lemmas are original; the universality predicate is
the existing one from `Probability.HashFamily`.
-/

public section

namespace Cslib.Probability

open scoped Matrix ENNReal

variable {ι κ F : Type*} [Fintype ι] [Fintype κ] [Field F] [Fintype F]
  [DecidableEq ι] [DecidableEq κ]

/-- A uniform finite-field matrix sends a fixed nonzero vector to a uniform vector. -/
theorem uniformOfFintype_map_mulVec (x : κ → F) (hx : x ≠ 0) :
    (PMF.uniformOfFintype (Matrix ι κ F)).map (fun A => A *ᵥ x) =
      PMF.uniformOfFintype (ι → F) := by
  classical
  let transform : Matrix ι κ F →+ (ι → F) := {
    toFun := fun A => A *ᵥ x
    map_zero' := Matrix.zero_mulVec x
    map_add' := fun A B => Matrix.add_mulVec A B x }
  apply PMF.uniformOfFintype_map_addHom transform
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  intro y
  choose row hrow using fun i => linearCombAddHom_surjective hj (y i)
  refine ⟨Matrix.of row, ?_⟩
  funext i
  change (Matrix.of row *ᵥ x) i = y i
  simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, linearCombAddHom_apply] using hrow i

/-- Finite-field matrices are delta-universal under their uniform law: the difference at any
two distinct inputs hits each output with probability exactly the reciprocal output cardinality.
The predicate records the resulting upper bound. -/
theorem isDeltaUniversalHash_mulVec :
    IsDeltaUniversalHash (PMF.uniformOfFintype (Matrix ι κ F)) (fun A x => A *ᵥ x)
      (Fintype.card (ι → F) : ℝ≥0∞)⁻¹ := by
  apply IsDeltaUniversalHash.of_map_sub_eq_uniform
  intro x y hxy
  simp only [← Matrix.mulVec_sub]
  exact uniformOfFintype_map_mulVec (x - y) (sub_ne_zero.mpr hxy)

section RingMulVec

open Classical in
private lemma toOuterMeasure_uniform_dotProduct_eq_le {κ R : Type*} [Fintype κ] [DecidableEq κ]
    [Ring R] [Fintype R] {v : κ → R} (hv : v ≠ 0) (c : R) :
    (PMF.uniformOfFintype (κ → R)).toOuterMeasure {row | row ⬝ᵥ v = c} ≤ (2 : ℝ≥0∞)⁻¹ := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : κ, v j₀ ≠ 0 := by
    by_contra h
    exact hv (funext fun j => not_not.mp fun hj => h ⟨j, hj⟩)
  let μ : PMF (κ → R) := PMF.uniformOfFintype (κ → R)
  let s : Set (κ → R) := {row | row ⬝ᵥ v = c}
  let t : Set (κ → R) := {row | row ⬝ᵥ v = c + v j₀}
  have hsingle : Pi.single j₀ (1 : R) ⬝ᵥ v = v j₀ := by
    simp [dotProduct, Pi.single_apply]
  have heq : μ.toOuterMeasure s = μ.toOuterMeasure t := by
    simp only [PMF.toOuterMeasure_apply]
    refine (((Equiv.addRight (Pi.single j₀ (1 : R))).tsum_eq
      (fun row => t.indicator (⇑μ) row)).symm.trans (tsum_congr fun row => ?_)).symm
    have hmem : row + Pi.single j₀ (1 : R) ∈ t ↔ row ∈ s := by
      simp [s, t, add_dotProduct, hsingle]
    by_cases hr : row ∈ s
    · change t.indicator (⇑μ) (row + Pi.single j₀ (1 : R)) = s.indicator (⇑μ) row
      simp only [Set.indicator_of_mem (hmem.mpr hr), Set.indicator_of_mem hr, μ,
        PMF.uniformOfFintype_apply]
    · have hnot : row + Pi.single j₀ (1 : R) ∉ t := fun ht => hr (hmem.mp ht)
      change t.indicator (⇑μ) (row + Pi.single j₀ (1 : R)) = s.indicator (⇑μ) row
      simp only [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hr]
  have hdisj : Disjoint s t := Set.disjoint_left.mpr fun row hs ht => by
    have hs' : row ⬝ᵥ v = c := hs
    have ht' : row ⬝ᵥ v = c + v j₀ := ht
    exact hj₀ (add_left_cancel ((ht'.symm.trans hs').trans (add_zero c).symm))
  have hsum : μ.toOuterMeasure s + μ.toOuterMeasure s ≤ 1 := by
    calc μ.toOuterMeasure s + μ.toOuterMeasure s
        = μ.toOuterMeasure s + μ.toOuterMeasure t := by rw [heq]
      _ = μ.toOuterMeasure (s ∪ t) := by
            simp only [PMF.toOuterMeasure_apply, ← tsum_add]
            exact tsum_congr fun y => (congrFun (Set.indicator_union_of_disjoint hdisj (⇑μ)) y).symm
      _ ≤ μ.toOuterMeasure Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
      _ = 1 := by simp only [PMF.toOuterMeasure_apply, Set.indicator_univ]; exact μ.tsum_coe
  calc μ.toOuterMeasure s
      = (2 : ℝ≥0∞)⁻¹ * (2 * μ.toOuterMeasure s) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero (by simp), one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ * (μ.toOuterMeasure s + μ.toOuterMeasure s) := by rw [two_mul]
    _ ≤ (2 : ℝ≥0∞)⁻¹ * 1 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 : ℝ≥0∞)⁻¹ := mul_one _

open Classical in
/-- Over a uniform matrix `A : Matrix ι κ R` over any finite ring `R` and any nonzero column
vector `v ≠ 0`, `A *ᵥ v = b` holds with probability at most `((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹`. -/
theorem toOuterMeasure_uniform_matrix_mulVec_eq_le {ι κ R : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Ring R] [Fintype R] {v : κ → R} (hv : v ≠ 0) (b : ι → R) :
    (PMF.uniformOfFintype (Matrix ι κ R)).toOuterMeasure {A | A *ᵥ v = b} ≤
      ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ := by
  have : Nonempty R := ⟨0⟩
  have hpi : (PMF.uniformOfFintype (Matrix ι κ R)).toOuterMeasure {A | A *ᵥ v = b} =
      ∏ i : ι, (PMF.uniformOfFintype (κ → R)).toOuterMeasure {row | row ⬝ᵥ v = b i} := by
    rw [PMF.toOuterMeasure_apply, ← (Matrix.of : (ι → κ → R) ≃ Matrix ι κ R).tsum_eq]
    have hlaw (A : ι → κ → R) :
        (PMF.uniformOfFintype (Matrix ι κ R)) (Matrix.of A) =
          ∏ i : ι, (PMF.uniformOfFintype (κ → R)) (A i) := by
      have hpi_law : (PMF.pi fun _ : ι => PMF.uniformOfFintype (κ → R)) A =
          (PMF.uniformOfFintype (ι → κ → R)) A := by
        rw [PMF.pi_uniformOfFintype]
      have hcard : Fintype.card (Matrix ι κ R) = Fintype.card (ι → κ → R) :=
        Fintype.card_congr Matrix.of.symm
      calc (PMF.uniformOfFintype (Matrix ι κ R)) (Matrix.of A)
          = (PMF.uniformOfFintype (ι → κ → R)) A := by simp [PMF.uniformOfFintype_apply, hcard]
        _ = (PMF.pi fun _ : ι => PMF.uniformOfFintype (κ → R)) A := hpi_law.symm
        _ = ∏ i : ι, (PMF.uniformOfFintype (κ → R)) (A i) := PMF.pi_apply _ _
    have hterm (A : ι → κ → R) :
        {M : Matrix ι κ R | M *ᵥ v = b}.indicator
            (⇑(PMF.uniformOfFintype (Matrix ι κ R))) (Matrix.of A) =
          ∏ i : ι, ({row : κ → R | row ⬝ᵥ v = b i}.indicator
            (⇑(PMF.uniformOfFintype (κ → R)))) (A i) := by
      by_cases h : ∀ i, A i ⬝ᵥ v = b i
      · have hm : Matrix.of A ∈ {M : Matrix ι κ R | M *ᵥ v = b} := funext h
        have hi (i : ι) : A i ∈ {row : κ → R | row ⬝ᵥ v = b i} := h i
        rw [Set.indicator_of_mem hm, hlaw]
        exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hi i) _).symm
      · have hm : Matrix.of A ∉ {M : Matrix ι κ R | M *ᵥ v = b} := fun hM =>
          h fun i => congrFun hM i
        rw [Set.indicator_of_notMem hm]
        obtain ⟨i₀, hi₀⟩ := not_forall.mp h
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
          (Set.indicator_of_notMem (show A i₀ ∉ {row : κ → R | row ⬝ᵥ v = b i₀} from hi₀) _)).symm
    simp_rw [hterm, tsum_fintype, ← Fintype.prod_sum, PMF.toOuterMeasure_apply, tsum_fintype]
  rw [hpi]
  refine (Finset.prod_le_prod fun i _ =>
    toOuterMeasure_uniform_dotProduct_eq_le hv (b i)).trans_eq ?_
  simp [ENNReal.inv_pow]

/-- Bind form of `toOuterMeasure_uniform_matrix_mulVec_eq_le` for `Fin m × Fin n` matrices. -/
theorem prob_uniform_matrix_mulVec_eq_le {m n : ℕ} {R : Type*}
    [Ring R] [Fintype R] [DecidableEq R] {v : Fin n → R} (hv : v ≠ 0) (b : Fin m → R) :
    ((PMF.uniformOfFintype (Matrix (Fin m) (Fin n) R)).bind fun A =>
        _root_.PMF.pure (decide (A *ᵥ v = b))) true ≤ ((2 : ℝ≥0∞) ^ m)⁻¹ := by
  rw [PMF.bind_pure_decide_apply_true]
  simpa only [Fintype.card_fin] using toOuterMeasure_uniform_matrix_mulVec_eq_le hv b

end RingMulVec

end Cslib.Probability
