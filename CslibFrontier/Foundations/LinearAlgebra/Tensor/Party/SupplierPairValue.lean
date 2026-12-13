/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.SpecialFunctions.Softplus
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierExteriorValue
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.ExteriorPair
import CslibFrontier.Foundations.Analysis.SpecialFunctions.BinomialPrice

/-!
# The exterior value of two suppliers of a line

With both suppliers equal to the full line, complementary degree sectors give
binomial-dimensional perfect pairings. At positive distance the normalized prices
of these sectors give the transport cost. At distance zero the larger bias wins.

## Main results

* `supplierSector_pair_equiv_unit` identifies the restriction class of each sector.
* `SpectralSpace.supplierExteriorValue_pair` computes the value at any two sites.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 10.2, exterior.tex, lines 63–75 and 85][OpenAI2026HamiltonianPermanent]
-/

public section

open Module

namespace Cslib.PartyTensor

variable {K : Type*} [Field K]

/-- The general supplier-list construction for two full lines has the binomial wire
class in every complementary pair of degrees. -/
theorem supplierSector_pair_equiv_unit (K : Type*) [Field K] (h : ℕ) (p : Fin 2 → ℕ)
    (vol : ⋀[K]^(finrank K (Fin h → K)) (Fin h → K) ≃ₗ[K] K) (hs : p 0 + p 1 = h) :
    AntisymmRel (· ≤ ·) (supplierSector (fun _ : Fin 2 => (⊤ : Submodule K K)) h p vol)
      (unit K (Fin 2) (h.choose (p 0))) := by
  let e : (Fin h → (⊤ : Submodule K K)) ≃ₗ[K] (Fin h → K) :=
    LinearEquiv.piCongrRight fun _ => Submodule.topEquiv
  let A := fun _ : Fin 2 => LinearMap.id (R := K) (M := Fin h → K)
  have haux : AntisymmRel (· ≤ ·)
      (supplierSector (fun _ : Fin 2 => (⊤ : Submodule K K)) h p vol)
      (exteriorSectorTensor A p vol) := by
    refine ⟨exteriorSectorTensor_comp_le A (fun _ => e.toLinearMap) p vol, ?_⟩
    have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := LinearMap.ext fun x =>
      e.apply_symm_apply x
    have hl := exteriorSectorTensor_comp_le (fun _ : Fin 2 => e.toLinearMap)
      (fun _ => e.symm.toLinearMap) p vol
    rwa [hcomp] at hl
  apply haux.trans
  simpa only [Module.finrank_fin_fun] using
    (exteriorSectorTensor_id_equiv_unit p vol (by simpa only [Module.finrank_fin_fun] using hs))

private theorem pair_nonzero (K : Type*) [Field K] (h : ℕ) (p : Fin 2 → ℕ)
    (hs : p 0 + p 1 = h) :
    ∃ x, (supplierSector (fun _ : Fin 2 => (⊤ : Submodule K K)) h p
      (topVolume K (Fin h → K))).entry x ≠ 0 := by
  have he := supplierSector_pair_equiv_unit K h p (topVolume K (Fin h → K)) hs
  let j : Fin (h.choose (p 0)) := ⟨0, Nat.choose_pos (by omega)⟩
  have hu : (unit K (Fin 2) (h.choose (p 0))).entry (fun _ => j) ≠ 0 := by
    rw [unit_entry_of (fun _ _ => rfl)]
    exact one_ne_zero
  obtain ⟨_, hnz⟩ := (CoveredBy.single he.2).exists_entry_ne_zero hu
  exact hnz

/-- The normalized two-line formula for the supremum over actual sectors of the
general supplier-list construction, at a two-party spectral point normalized on units. -/
private theorem value_pair (F : SpectralPoint K (Fin 2))
    (hF : ∀ d : ℕ, 1 ≤ d → F (unit K (Fin 2) d) = d) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    supplierExteriorValue (fun _ : Fin 2 => (⊤ : Submodule K K)) F r ![t, 0] =
      Real.transportCost r t := by
  let A := fun _ : Fin 2 => (⊤ : Submodule K K)
  have hA : ⨆ i, A i = ⊤ := iSup_const
  have := SupplierSectorIndex.nonempty_of_spanning hA
  have hp (h : ℕ) (p : Fin 2 → ℕ) (hs : p 0 + p 1 = h) :
      F (supplierSector A h p (topVolume K (Fin h → K))) = h.choose (p 0) := by
    rw [F.congr (supplierSector_pair_equiv_unit K h p _ hs)]
    exact hF _ (Nat.choose_pos (by omega))
  have hw (w : SupplierSectorIndex A) : w.score F r ![t, 0] =
      (r * Real.log (w.copies.choose (w.degree 0)) + t * w.degree 0) / w.copies := by
    have hs : w.degree 0 + w.degree 1 = w.copies := by
      simpa only [Fin.sum_univ_two, Module.finrank_self, mul_one] using w.sum_degree
    rw [SupplierSectorIndex.score, SupplierSectorIndex.tensor, hp _ _ hs, Fin.sum_univ_two]
    simp
  apply le_antisymm
  · change (⨆ w : SupplierSectorIndex A, w.score F r ![t, 0]) ≤ _
    apply ciSup_le
    intro w
    rw [hw]
    apply le_trans _ (Logistic.binomialPrice_bounds hr t w.copies_pos).2
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.le_sup' (fun j : ℕ => r * Real.log (w.copies.choose j) + t * j)
    have hs := w.sum_degree
    simp only [Fin.sum_univ_two, Module.finrank_self, mul_one] at hs
    exact Finset.mem_range.mpr (by omega)
  · rw [← Logistic.iSup_binomialPrice hr t]
    apply ciSup_le
    intro k
    let h := k + 1
    have hh : (0 : ℝ) < h := Nat.cast_pos.mpr (Nat.succ_pos k)
    apply (div_le_iff₀ hh).mpr
    apply Finset.sup'_le
    intro j hj
    have hj' : j ≤ h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    let p : Fin 2 → ℕ := ![j, h - j]
    have hs : p 0 + p 1 = h := by dsimp [p]; omega
    let w : SupplierSectorIndex A := ⟨h, Nat.succ_pos k, p, pair_nonzero K h p hs⟩
    have hle := w.score_le_value A F (r := r) ![t, 0]
    rw [hw] at hle
    exact (div_le_iff₀ hh).mp hle

/-- At zero distance only the bias credits contribute. Either supplier alone can fill
the target, giving the greater of the two biases. -/
private theorem value_pair_zero (F : SpectralPoint K (Fin 2)) (a b : ℝ) :
    supplierExteriorValue (fun _ : Fin 2 => (⊤ : Submodule K K)) F 0 ![a, b] = max a b := by
  let A := fun _ : Fin 2 => (⊤ : Submodule K K)
  have := SupplierSectorIndex.nonempty_of_spanning (show ⨆ i, A i = ⊤ from iSup_const)
  apply le_antisymm
  · change (⨆ w : SupplierSectorIndex A, w.score F 0 ![a, b]) ≤ _
    apply ciSup_le
    intro w
    have hs : (w.degree 0 : ℝ) + w.degree 1 = w.copies := by
      exact_mod_cast (by simpa using w.sum_degree : w.degree 0 + w.degree 1 = w.copies)
    apply (div_le_iff₀ (Nat.cast_pos.mpr w.copies_pos)).mpr
    simp only [zero_mul, zero_add, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hs, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  · have hsector (p : Fin 2 → ℕ) (hs : p 0 + p 1 = 1) :
        a * p 0 + b * p 1 ≤ supplierExteriorValue A F 0 ![a, b] := by
      let w : SupplierSectorIndex A := ⟨1, one_pos, p, pair_nonzero K 1 p hs⟩
      simpa [SupplierSectorIndex.score, w, Fin.sum_univ_two] using
        w.score_le_value A F (r := 0) ![a, b]
    exact max_le (by simpa using hsector ![1, 0] (by simp))
      (by simpa using hsector ![0, 1] (by simp))

/-- The value of two suppliers of the full line at arbitrary sites and biases.
At distance zero this is the maximum of the biases. At positive distance the
transport cost smooths that maximum. -/
theorem SpectralSpace.supplierExteriorValue_pair {X : Type*} [PseudoMetricSpace X]
    [DecidableEq X] (S : SpectralSpace K X) (y z : X) (a b : ℝ) :
    supplierExteriorValue (fun _ : Fin 2 => (⊤ : Submodule K K)) (S.point ![y, z]) (dist y z)
      ![a, b] =
      if dist y z = 0 then max a b else b + Real.transportCost (dist y z) (a - b) := by
  rcases (dist_nonneg : 0 ≤ dist y z).eq_or_lt with h | h
  · rw [← h, value_pair_zero, ite_eq_left rfl]
  rw [ite_eq_right h.ne']
  have he : (fun i : Fin 2 => ![a - b, 0] i + b) = ![a, b] := by
    funext i
    fin_cases i <;> simp
  have hδ : 0 < S.delta (Finset.univ.image ![y, z]) := by
    simpa [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, S.delta_pair] using h
  rw [← he, supplierExteriorValue_shift _ _ iSup_const, value_pair _ (S.point_unit _ hδ) h,
    Module.finrank_self, Nat.cast_one, mul_one, add_comm]

end Cslib.PartyTensor
