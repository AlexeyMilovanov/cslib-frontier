/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierSector
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierProductSectors

/-!
# Determinant coordinates of an exterior sector

Evaluating an exterior sector on decomposable wedges gives the determinant of the concatenated
columns, multiplied by the volume of the chosen ordered basis.
-/

public section

open Module

namespace Cslib.PartyTensor

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {m n : ℕ}

variable {X : Fin n → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]

/-- On ordered local wedges, a sector is the basis volume times the determinant of the
supplier columns in concatenation order. -/
theorem exteriorSectorForm_ιMulti_eq_det (A : ∀ i, X i →ₗ[K] E) (p : Fin n → ℕ)
    (vol : ⋀[K]^(finrank K E) E ≃ₗ[K] K) (b : Basis (Fin m) K E)
    (v : ∀ i, Fin (p i) → X i) (c : Fin m → E)
    (hc : List.ofFn c = (List.ofFn fun i => List.ofFn fun j => A i (v i j)).flatten) :
    exteriorSectorForm A p vol (fun i => exteriorPower.ιMulti K (p i) (v i)) =
      vol b.topVector * b.det c := by
  have hd : finrank K E = m := by simpa using finrank_eq_card_basis b
  subst m
  let F := (topFunctional vol).compAlternatingMap (ExteriorAlgebra.ιMulti K (finrank K E))
  have hdet := DFunLike.congr_fun (F.eq_smul_basis_det b) c
  have hv : F b = vol b.topVector := by
    change topFunctional vol (ExteriorAlgebra.ιMulti K _ b) = _
    rw [← topFunctional_coe, b.coe_topVector, ExteriorAlgebra.basis_apply_ofCard b
      (show (Finset.univ : Finset (Fin (finrank K E))).card = finrank K E by simp)]
    congr 2
    exact congrArg (fun e => b ∘ e) (Finset.orderEmbOfFin_unique
      (show (Finset.univ : Finset (Fin (finrank K E))).card = finrank K E by simp)
      (fun _ => Finset.mem_univ _) strictMono_id)
  rw [hv] at hdet
  change topFunctional vol ((List.ofFn fun i =>
    (exteriorPower.map (p i) (A i) (exteriorPower.ιMulti K (p i) (v i)) :
      ExteriorAlgebra K E)).prod) = _
  refine Eq.trans (congrArg (topFunctional vol) ?_) hdet
  change _ = ExteriorAlgebra.ιMulti K (finrank K E) c
  simp only [exteriorPower.map_apply_ιMulti, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_apply, Function.comp_apply]
  have h := congrArg (fun l : List E => (l.map (ExteriorAlgebra.ι K)).prod) hc
  simpa only [List.map_flatten, List.prod_flatten, List.map_ofFn, Function.comp_def] using h.symm

end Cslib.PartyTensor
