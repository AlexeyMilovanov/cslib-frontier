/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.OfWirePrice
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.SpectralDiagonal

/-! Tests for a non-vacuous two-point `Cslib.PartyTensor.SpectralSpace` over `ℚ` obtained from
`PricedSpace.twoSite_hasExactWirePrices` and `SpectralSpace.nonempty_iff_isPrice`, exercising
positive rate `δ({0, 1}) = 1`, non-vacuous `point_unit`, nontrivial `price_push`, the single-site
zero-rate cover bound, empty placements, and the unconditional lemmas of `SpectralDiagonal`. -/

set_option linter.privateModule false

open Cslib Cslib.PartyTensor

namespace CslibFrontierTests.SpectralSpace

local instance : MetricSpace (Fin 2) :=
  MetricSpace.induced (fun i : Fin 2 => (i.val : ℝ))
    (fun _ _ h => Fin.ext (Nat.cast_injective h)) inferInstance

private theorem dist_fin2_zero_one : dist (0 : Fin 2) 1 = 1 := by
  change dist ((0 : Fin 2).val : ℝ) ((1 : Fin 2).val : ℝ) = 1
  norm_num

private noncomputable def twoPointSpace : SpectralSpace ℚ (Fin 2) :=
  Classical.choice <|
    SpectralSpace.nonempty_iff_isPrice.mpr
      (PricedSpace.twoSite_hasExactWirePrices (K := ℚ) (Equiv.refl (Fin 2))).isPrice_dist

private theorem image_id_fin2 :
    (Finset.univ : Finset (Fin 2)).image id = {0, 1} := by
  ext i
  fin_cases i <;> simp

example :
    let S := twoPointSpace
    let z : Fin 2 → Fin 2 := id
    S.delta {0, 1} = 1 ∧
      0 < S.delta {0, 1} ∧
      S.point z (unit ℚ (Fin 2) 2) = 2 ∧
      S.toPricedSpace.price z (wire ℚ 2 0 1) = Real.log 2 ∧
      0 < S.toPricedSpace.price z (wire ℚ 2 0 1) := by
  let S := twoPointSpace
  let z : Fin 2 → Fin 2 := id
  have hdelta : S.delta {0, 1} = 1 := by
    rw [S.delta_pair, dist_fin2_zero_one]
  have hpos : 0 < S.delta (Finset.univ.image z) := by
    rw [image_id_fin2, hdelta]
    exact zero_lt_one
  have hunit : S.point z (unit ℚ (Fin 2) 2) = 2 := by
    simpa using S.point_unit z hpos 2 one_le_two
  have hwire : S.toPricedSpace.price z (wire ℚ 2 0 1) = Real.log 2 := by
    rw [S.toPricedSpace_hasExactWirePrices.price_wire z 0 1 (by decide)]
    simp only [z, id, dist_fin2_zero_one, one_mul, Nat.cast_ofNat]
  exact ⟨hdelta, by linarith, hunit, hwire, hwire ▸ Real.log_pos one_lt_two⟩

example :
    let S := twoPointSpace
    let z : Fin 3 → Fin 2 := ![0, 1, 0]
    let π : Fin 2 → Fin 3 := ![0, 1]
    let t := unit ℚ (Fin 2) 2
    S.delta (Finset.univ.image z) * Real.log (S.point z (push π t)) =
        S.delta (Finset.univ.image (z ∘ π)) * Real.log (S.point (z ∘ π) t) ∧
      S.delta (Finset.univ.image (z ∘ π)) * Real.log (S.point (z ∘ π) t) = Real.log 2 ∧
      0 < S.delta (Finset.univ.image z) * Real.log (S.point z (push π t)) := by
  let S := twoPointSpace
  let z : Fin 3 → Fin 2 := ![0, 1, 0]
  let π : Fin 2 → Fin 3 := ![0, 1]
  let t := unit ℚ (Fin 2) 2
  have hcomp : z ∘ π = id := by
    funext i
    fin_cases i <;> rfl
  have hy : t.entry (fun _ => (0 : Fin 2)) ≠ 0 := by simp [t, unit_entry]
  have hpush := S.price_push z π t (fun _ => (0 : Fin 2)) hy
  have hrhs : S.delta (Finset.univ.image (z ∘ π)) * Real.log (S.point (z ∘ π) t) = Real.log 2 := by
    rw [hcomp, image_id_fin2]
    have hdelta : S.delta {0, 1} = 1 := by rw [S.delta_pair, dist_fin2_zero_one]
    have hpos : 0 < S.delta (Finset.univ.image (id : Fin 2 → Fin 2)) := by
      rw [image_id_fin2, hdelta]
      exact zero_lt_one
    have hunit : S.point (id : Fin 2 → Fin 2) t = 2 := by
      simpa [t] using S.point_unit (id : Fin 2 → Fin 2) hpos 2 one_le_two
    rw [hdelta, hunit, one_mul]
  exact ⟨hpush, hrhs, by rw [hpush, hrhs]; exact Real.log_pos one_lt_two⟩

example :
    let S := twoPointSpace
    let z : Fin 2 → Fin 2 := fun _ => 0
    let t := wire ℚ 2 (0 : Fin 2) 1
    (∀ v : Fin 2, t.entry (fun _ _ => v) = 1) ∧
      S.toPricedSpace.scale z = 0 ∧ S.toPricedSpace.price z t ≤ 0 := by
  let S := twoPointSpace
  let z : Fin 2 → Fin 2 := fun _ => 0
  have hrate : S.toPricedSpace.scale z = 0 := by
    change S.delta (Finset.univ.image z) = 0
    have hsites : Finset.univ.image z = {(0 : Fin 2), 0} := by
      ext u
      simp [z, eq_comm]
    rw [hsites, S.delta_pair, dist_self]
  let t := wire ℚ 2 (0 : Fin 2) 1
  have hprice : S.toPricedSpace.price z t = 0 := by
    rw [S.toPricedSpace_hasExactWirePrices.price_wire z 0 1 (by decide), dist_self, zero_mul]
  have hentry (v : Fin 2) : t.entry (fun _ _ => v) = 1 := by
    change (unit ℚ (Fin 2) 2).entry (fun _ => v) = 1
    exact unit_entry_of (fun _ _ => rfl)
  have hcover : t.CoveredBy (fun _ : Fin 1 => t) := by
    exact coveredBy_iff.2 ⟨fun _ => t.entry, fun x => by simp, fun _ => le_rfl⟩
  refine ⟨hentry, hrate, ?_⟩
  have hnonzero : t.entry (fun _ _ => (0 : Fin 2)) ≠ 0 := (hentry 0).trans_ne one_ne_zero
  simpa only [hrate, zero_mul, add_zero] using
    S.toPricedSpace.price_le_of_coveredBy z hcover hnonzero (fun _ => Or.inr hprice.le)

example (P : PricedSpace ℚ (Fin 2)) :
    let z : Empty → Fin 2 := Empty.elim
    let t : PartyTensor ℚ Empty := 1
    P.price z t ≤ P.price z t ∧ P.price z (t * t) = P.price z t + P.price z t := by
  dsimp only
  let z : Empty → Fin 2 := Empty.elim
  let t : PartyTensor ℚ Empty := 1
  have ht : t.entry (fun _ => ()) ≠ 0 := one_ne_zero
  exact ⟨P.price_le_of_le z le_rfl ht, P.price_mul z ht ht⟩

example : twoPointSpace.toPricedSpace.price (Empty.elim : Empty → Fin 2)
    (1 : PartyTensor ℚ Empty) = 0 :=
  twoPointSpace.price_isEmpty _ _

example :
    twoPointSpace.delta {0} = 0 ∧
      twoPointSpace.delta {0} ≤ twoPointSpace.delta {0, 1} ∧
      dist (SpectralSpace.zeroLift (0 : ℝ)) (SpectralSpace.zeroLift (2 : ℝ)) = 2 ∧
      CAT0.IsBarycenter (![1, 1] : Fin 2 → ℝ) (SpectralSpace.zeroLift ∘ (![0, 2] : Fin 2 → ℝ))
        (SpectralSpace.zeroLift (1 : ℝ)) := by
  have h0 : twoPointSpace.delta {(0 : Fin 2)} = 0 := by
    have hpair := twoPointSpace.delta_pair (0 : Fin 2) 0
    simpa [dist_self] using hpair
  have hmono : twoPointSpace.delta {(0 : Fin 2)} ≤ twoPointSpace.delta {0, 1} :=
    twoPointSpace.delta_mono (by simp)
  have hdist : dist (SpectralSpace.zeroLift (0 : ℝ)) (SpectralSpace.zeroLift (2 : ℝ)) = 2 := by
    rw [SpectralSpace.dist_zeroLift]
    norm_num [Real.dist_eq]
  have hbary : CAT0.IsBarycenter (![1, 1] : Fin 2 → ℝ) (![0, 2] : Fin 2 → ℝ) (1 : ℝ) := by
    intro y
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
    linarith
  exact ⟨h0, hmono, hdist, SpectralSpace.isBarycenter_zeroLift hbary⟩

end CslibFrontierTests.SpectralSpace
