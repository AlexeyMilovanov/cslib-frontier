/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Privacy.DifferentialPrivacy.Histogram

/-!
# Add/remove histogram adjacency and lower bounds: witnesses and boundary checks

* **Negative adjacency boundary:** replacing one record keeps `histogramWeight` fixed at `2`
  while giving `histogramL1Dist = 2`, so `HistogramAdjacent` fails even though `HammingAdjacent`
  holds on the underlying `Fin 2 → Bool` row tuples.
* **De's small-universe lower bound (`[DworkRoth2014]`, Theorem 8.8):** non-vacuity witness at
  `k = 2`, `d = 33`, `ε = 1 / 40` (`n = 40`, noise `5 / 128`), witnessed by a constant
  `(0, 0)`-private mechanism.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Privacy.HistogramLowerBound

open Cslib Cslib.Privacy

/-! ### Negative boundary: row replacement is distance 2, not adjacent -/

/-- A one-record replacement on weight `2` over `Bool` changes two histogram bins by `1` each,
giving `histogramL1Dist = 2` and therefore failing `HistogramAdjacent`. -/
example :
    let h₁ : Histogram Bool := fun b => if b = false then 2 else 0
    let h₂ : Histogram Bool := fun _ => 1
    histogramWeight h₁ = 2 ∧ histogramWeight h₂ = 2 ∧
      histogramL1Dist h₁ h₂ = 2 ∧ ¬ HistogramAdjacent h₁ h₂ := by
  simp only [histogramWeight, histogramL1Dist, HistogramAdjacent, Fintype.sum_bool, Nat.dist]
  norm_num

/-- Transferring row-replacement `HammingAdjacent` through `rowCount` gives `histogramL1Dist = 2`,
showing why `DifferentiallyPrivate.comp_rowCount` doubles `ε`. -/
example :
    let x : Fin 2 → Bool := ![false, true]
    let y : Fin 2 → Bool := ![true, true]
    HammingAdjacent x y ∧ histogramL1Dist (rowCount x) (rowCount y) = 2 ∧
      ¬ HistogramAdjacent (rowCount x) (rowCount y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hammingAdjacent_iff_hammingDist_le_one]
    decide
  · simp only [histogramL1Dist, rowCount_apply, Fintype.sum_bool, Nat.dist]
    decide
  · simp only [HistogramAdjacent, histogramL1Dist, rowCount_apply, Fintype.sum_bool, Nat.dist]
    decide

/-! ### Theorem 8.8 non-vacuity witness in add/remove histogram adjacency -/

/-- At `k = 2`, `d = 33`, `ε = 1 / 40`, and `n = 40`, `exists_histogram_query_forall_exists_half_lt`
is non-vacuous and produces sensitivity `≤ 1` and a weight-`40` histogram where the constant `0`
mechanism incurs noise at least `5 / 128`. -/
example :
    ∃ F : Histogram (Fin 33) → Fin 2 → ℝ,
      PointwiseSensitivity HistogramAdjacent F 1 ∧
      ∃ h : Histogram (Fin 33), histogramWeight h = 40 ∧ ∃ j, (5 / 128 : ℝ) ≤ |F h j| := by
  obtain ⟨F, hFsens, hF⟩ := exists_histogram_query_forall_exists_half_lt
    (X := Fin 33) (k := 2) (n := 40) le_rfl (by simp only [Fintype.card_fin]; norm_num)
    (by norm_num : (0 : ℝ) < 1 / 40) (by norm_num : (1 / 40 : ℝ) ≤ 1 / 36)
    (by simp only [Nat.cast_ofNat, Fintype.card_fin]; norm_num)
  have h0 : DifferentiallyPrivate HistogramAdjacent
      (fun _ : Histogram (Fin 33) => PMF.pure (0 : Fin 2 → ℝ)) 0 0 := fun _ _ _ S => by simp
  obtain ⟨h, hw, hgt⟩ := hF _ (h0.mono (by norm_num : (0 : ℝ) ≤ 1 / 40) le_rfl)
  refine ⟨F, hFsens, h, hw, ?_⟩
  by_contra! hlt
  have hnot : (0 : Fin 2 → ℝ) ∉
      {a | ∃ j, min (2 : ℝ) (Fintype.card (Fin 33)) / (2048 * (1 / 40)) ≤ |a j - F h j|} := by
    rintro ⟨j, hj⟩
    simp only [Fintype.card_fin, Pi.zero_apply, zero_sub, abs_neg] at hj
    have hconst : min (2 : ℝ) (33 : ℕ) / (2048 * (1 / 40)) = 5 / 128 := by norm_num
    rw [hconst] at hj
    linarith [hlt j]
  have hzero : (PMF.pure (0 : Fin 2 → ℝ)).toOuterMeasure
      {a | ∃ j, min (2 : ℝ) (Fintype.card (Fin 33)) / (2048 * (1 / 40)) ≤ |a j - F h j|} =
        0 := by
    rw [PMF.toOuterMeasure_pure_apply]
    split
    · exact absurd ‹_› hnot
    · rfl
  rw [Nat.cast_ofNat, hzero] at hgt
  norm_num at hgt

end CslibFrontierTests.Privacy.HistogramLowerBound
