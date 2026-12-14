/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierExteriorValue
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierCopyBlocks
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SpanningSector
import Mathlib.Analysis.Subadditive

/-!
# The exterior value as a limit over copy counts

At each positive copy count, a spanning family has a nonzero sector and only finitely
many possible degree vectors. Combining two maximizing sectors makes the unnormalized
maxima superadditive at nonnegative rates. The multiplicative form of Fekete's lemma
then shows that any strict lower bound witnessed at one copy count holds eventually.

## Main results

* `exists_score_eq_supplierCopyPrice` gives a maximizing sector at a positive copy count.
* `tendsto_supplierCopyPrice` identifies the limit of the maxima with the exterior value.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Exterior price rules][OpenAI2026HamiltonianPermanent]
-/

public section

open Module Filter Set
open scoped Topology

namespace Cslib.PartyTensor
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {n : ℕ} (A : Fin n → Submodule K E)

private instance (k : ℕ) : Finite {w : SupplierSectorIndex A // w.copies = k} := by
  let f (w : {w : SupplierSectorIndex A // w.copies = k}) (i) :
      Fin (k * finrank K (A i) + 1) :=
    ⟨w.val.degree i, Nat.lt_succ_of_le (by simpa only [← w.property] using w.val.degree_le i)⟩
  apply Finite.of_injective f
  rintro ⟨⟨h, hh, p, hp⟩, rfl⟩ ⟨⟨k, hk, q, hq⟩, he⟩ hf
  cases he
  have hpq : p = q := funext fun i => congrArg Fin.val (congrFun hf i)
  subst q
  rfl

/-- Supremum of the normalized scores of nonzero sectors with a prescribed copy count. -/
@[expose] noncomputable def supplierCopyPrice (F : SpectralPoint K (Fin n)) (r : ℝ) (θ : Fin n → ℝ)
    (k : ℕ) : ℝ :=
  ⨆ w : {w : SupplierSectorIndex A // w.copies = k}, w.val.score F r θ

variable (F : SpectralPoint K (Fin n)) (r : ℝ) (θ : Fin n → ℝ)

/-- At any positive copy count, a spanning family attains the finite-copy maximum. -/
theorem exists_score_eq_supplierCopyPrice (hA : ⨆ i, A i = ⊤) {k : ℕ} (hk : 0 < k) :
    ∃ w : SupplierSectorIndex A, w.copies = k ∧ w.score F r θ = supplierCopyPrice A F r θ k := by
  obtain ⟨p, hp⟩ := exists_nonzero_supplierSector A hA k (topVolume K (Fin k → E))
  have : Nonempty {w : SupplierSectorIndex A // w.copies = k} := ⟨⟨⟨k, hk, p, hp⟩, rfl⟩⟩
  obtain ⟨w, hw⟩ := Finite.ciSup_mem (fun z : {z : SupplierSectorIndex A // z.copies = k} =>
    z.val.score F r θ)
  exact ⟨w.val, w.property, hw⟩

/-- A sector gives a lower bound for the optimum at its own copy count. -/
theorem SupplierSectorIndex.score_le_copyPrice (w : SupplierSectorIndex A) :
    w.score F r θ ≤ supplierCopyPrice A F r θ w.copies :=
  le_ciSup (Set.finite_range (fun z : {z : SupplierSectorIndex A // z.copies = w.copies} =>
    z.val.score F r θ)).bddAbove ⟨w, rfl⟩

variable {r}

private theorem subadditive_neg_copyPrice (hA : ⨆ i, A i = ⊤) (hr : 0 ≤ r) :
    Subadditive (fun k : ℕ => -(k * supplierCopyPrice A F r θ k)) := by
  intro a b
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  obtain ⟨w, hw, hw'⟩ := exists_score_eq_supplierCopyPrice A F r θ hA ha
  obtain ⟨v, hv, hv'⟩ := exists_score_eq_supplierCopyPrice A F r θ hA hb
  have h := w.le_score_combine v F hr θ
  have h' := mul_le_mul_of_nonneg_left ((w.combine v).score_le_copyPrice A F r θ)
    (Nat.cast_nonneg (w.combine v).copies)
  have hc : (w.combine v).copies = a + b := congrArg₂ (· + ·) hw hv
  rw [hw, hv, hw', hv', hc] at h
  rw [hc] at h'
  exact (neg_le_neg (h.trans h')).trans_eq (neg_add ..)

/-- For spanning suppliers, optimizing at each copy count and then taking the limit
gives the exterior value in Equation (8.1). -/
theorem tendsto_supplierCopyPrice (hA : ⨆ i, A i = ⊤) (hr : 0 ≤ r) :
    Tendsto (supplierCopyPrice A F r θ) atTop (𝓝 (supplierExteriorValue A F r θ)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨_, ⟨w, rfl⟩, hw, _⟩ := (isLUB_supplierExteriorValue A F hA θ).exists_between ha
    have hu := (subadditive_neg_copyPrice A F θ hA hr).submultiplicative_exp
    have he (k : ℕ) (hk : 0 < k) :
        Real.exp (-(k * supplierCopyPrice A F r θ k)) ^ (k : ℝ)⁻¹ =
          Real.exp (-supplierCopyPrice A F r θ k) := by
      rw [← Real.exp_mul]
      congr 1
      field_simp
    have h := Real.exp_lt_exp.mpr (neg_lt_neg (hw.trans_le (w.score_le_copyPrice A F r θ)))
    rw [← he _ w.copies_pos] at h
    filter_upwards [hu.eventually_rpow_lt_of_rpow_lt (fun _ => Real.exp_nonneg _)
      w.copies_pos.ne' h, eventually_gt_atTop (0 : ℕ)] with k hk hk'
    rwa [he k hk', Real.exp_lt_exp, neg_lt_neg_iff] at hk
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    obtain ⟨w, _, hw⟩ := exists_score_eq_supplierCopyPrice A F r θ hA hk
    exact hw.ge.trans_lt ((w.score_le_value A F θ).trans_lt hb)

end Cslib.PartyTensor
