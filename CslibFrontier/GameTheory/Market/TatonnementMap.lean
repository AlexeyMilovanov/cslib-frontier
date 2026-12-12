/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Market.GaleNikaidoDebreu
public import CslibFrontier.GameTheory.Market.GrossSubstitutes
public import Mathlib.Dynamics.FixedPoints.Defs
import CslibFrontier.Foundations.Analysis.Brouwer.Simplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# The Brouwer simplex price-adjustment map for single-valued excess demand

This module formalizes the Brouwer simplex price-raising adjustment map on the unit price
simplex `priceSimplex G` for single-valued excess demand (an intermediate step for #8637
supporting `CslibFrontier.GameTheory.Market.GaleNikaidoDebreu`):

`gndPriceMap z p g = (p g + max (z p g) 0) / (1 + ∑ k, max (z p k) 0)`.

At each price vector `p ∈ priceSimplex G`, goods in positive excess demand (`z p g > 0`) have
their relative prices raised, and dividing by `1 + ∑ k, max (z p k) 0 ≥ 1` renormalizes back
into `priceSimplex G`. Under Walras's law (`expenditure p (z p) ≤ 0`), fixed points of
`gndPriceMap z` on `priceSimplex G` coincide exactly with excess-demand clearing vectors
`∀ g, z p g ≤ 0`. Combined with Brouwer's fixed-point theorem on the simplex
(`Cslib.Brouwer.exists_isFixedPt_simplex`), this gives a direct single-valued fixed-point proof
of the Gale–Nikaido–Debreu equilibrium existence lemma
(`exists_excessDemand_le_zero_of_continuousOn` in `GaleNikaidoDebreu.lean`, whose set-valued
existence theorem historically traces to [Gale1955], [Nikaido1956], and [Debreu1956]).

## Main definitions

* `Cslib.GameTheory.Market.gndPriceMap`: the price-raising simplex self-map
  `p ↦ (p + max(z p, 0)) / (1 + ∑ k, max(z p k, 0))`.

## Main results

* `Cslib.GameTheory.Market.gndPriceMap_mapsTo`,
  `Cslib.GameTheory.Market.continuousOn_gndPriceMap`: simplex invariance and continuity.
* `Cslib.GameTheory.Market.lt_gndPriceMap_div`: strict relative price increase for goods with
  positive excess demand over goods with nonpositive excess demand.
* `Cslib.GameTheory.Market.isFixedPt_gndPriceMap_iff`: under weak Walras's law
  `expenditure p (z p) ≤ 0`, `IsFixedPt (gndPriceMap z) p ↔ ∀ g, z p g ≤ 0`.
* `Cslib.GameTheory.Market.isWalrasianEquilibrium_iff_isFixedPt_gndPriceMap`: equivalence with
  `IsWalrasianEquilibrium z p` at strictly positive simplex prices.
* `Cslib.GameTheory.Market.exists_isFixedPt_gndPriceMap`: Brouwer fixed-point existence on
  `priceSimplex G` (combining with `isFixedPt_gndPriceMap_iff` yields an alternative fixed-point
  proof of `exists_excessDemand_le_zero_of_continuousOn`).

## References

* Background for the Gale–Nikaido–Debreu theorem: [D. Gale, *The Law of Supply and
  Demand*][Gale1955] (primary PDF unverified), [H. Nikaido, *On the Classical Multilateral
  Exchange Problem*][Nikaido1956] (primary PDF unverified), [G. Debreu, *Market
  Equilibrium*][Debreu1956] (primary PDF unverified)
-/

public section

namespace Cslib.GameTheory.Market

open Finset Function Set

section TatonnementMap

variable {G : Type*} [Fintype G]

/-- The **Brouwer simplex price-raising map** on `G → ℝ` for single-valued excess demand:
`gndPriceMap z p g = (p g + max (z p g) 0) / (1 + ∑ k, max (z p k) 0)`. -/
noncomputable def gndPriceMap (z : (G → ℝ) → G → ℝ) (p : G → ℝ) (g : G) : ℝ :=
  (p g + max (z p g) 0) / (1 + ∑ k : G, max (z p k) 0)

@[simp]
theorem gndPriceMap_apply (z : (G → ℝ) → G → ℝ) (p : G → ℝ) (g : G) :
    gndPriceMap z p g = (p g + max (z p g) 0) / (1 + ∑ k : G, max (z p k) 0) := by
  unfold gndPriceMap
  rfl

private lemma gndPriceMap_denom_pos (z : (G → ℝ) → G → ℝ) (p : G → ℝ) :
    0 < 1 + ∑ k : G, max (z p k) 0 := by
  have hsum : 0 ≤ ∑ k : G, max (z p k) 0 := sum_nonneg fun k _ => le_max_right _ _
  linarith

/-- `gndPriceMap z` maps `priceSimplex G` into itself for every `z`. -/
theorem gndPriceMap_mapsTo (z : (G → ℝ) → G → ℝ) :
    MapsTo (gndPriceMap z) (priceSimplex G) (priceSimplex G) := by
  intro p hp
  set S : ℝ := ∑ k : G, max (z p k) 0
  have hdenom : 0 < 1 + S := gndPriceMap_denom_pos z p
  refine ⟨fun g => div_nonneg (add_nonneg (hp.1 g) (le_max_right _ _)) hdenom.le, ?_⟩
  simp only [gndPriceMap_apply, ← sum_div, sum_add_distrib, hp.2]
  exact div_self hdenom.ne'

/-- If `z` is continuous on `s`, then `gndPriceMap z` is continuous on `s`. -/
theorem continuousOn_gndPriceMap {z : (G → ℝ) → G → ℝ} {s : Set (G → ℝ)}
    (hz : ContinuousOn z s) : ContinuousOn (gndPriceMap z) s := by
  have hmax : ∀ k : G, ContinuousOn (fun p => max (z p k) 0) s := fun k =>
    (continuous_id.max continuous_const).comp_continuousOn
      ((continuous_apply k).comp_continuousOn hz)
  have hden : ContinuousOn (fun p => 1 + ∑ k : G, max (z p k) 0) s :=
    continuousOn_const.add (continuousOn_finsetSum Finset.univ fun k _ => hmax k)
  refine continuousOn_pi.2 fun g => ContinuousOn.div ?_ hden fun p _ =>
    (gndPriceMap_denom_pos z p).ne'
  exact ((continuous_apply g).continuousOn.mono (subset_univ s)).add (hmax g)

/-- **Relative price-raising property**: if `p i > 0`, good `i` has nonpositive excess demand
`z p i ≤ 0`, and good `j` has strictly positive excess demand `0 < z p j`, then one step of
`gndPriceMap z` strictly increases the relative price `p j / p i`. -/
theorem lt_gndPriceMap_div {z : (G → ℝ) → G → ℝ} {p : G → ℝ} {i j : G}
    (hpi : 0 < p i) (hzi : z p i ≤ 0) (hzj : 0 < z p j) :
    p j / p i < gndPriceMap z p j / gndPriceMap z p i := by
  have hden : (1 + ∑ k : G, max (z p k) 0) ≠ 0 := (gndPriceMap_denom_pos z p).ne'
  rw [gndPriceMap_apply, gndPriceMap_apply, max_eq_right hzi, add_zero, max_eq_left hzj.le,
    div_div_div_cancel_right₀ hden]
  exact div_lt_div_of_pos_right (lt_add_of_pos_right (p j) hzj) hpi

/-- **Exact fixed-point characterization** of `gndPriceMap`: at any price vector `p` satisfying
weak Walras's law `expenditure p (z p) ≤ 0`, `p` is a fixed point of `gndPriceMap z` if and only
if every good has nonpositive excess demand (`∀ g, z p g ≤ 0`). -/
theorem isFixedPt_gndPriceMap_iff {z : (G → ℝ) → G → ℝ} {p : G → ℝ}
    (hwalras : expenditure p (z p) ≤ 0) :
    IsFixedPt (gndPriceMap z) p ↔ ∀ g, z p g ≤ 0 := by
  set S : ℝ := ∑ k : G, max (z p k) 0
  have hS_nn : 0 ≤ S := sum_nonneg fun k _ => le_max_right _ _
  have hdenom : 0 < 1 + S := gndPriceMap_denom_pos z p
  constructor
  · intro hfix g
    have hmul : ∀ k : G, p k + max (z p k) 0 = p k * (1 + S) := fun k =>
      (div_eq_iff hdenom.ne').1 (congrFun hfix k)
    have hmax_eq : ∀ k : G, max (z p k) 0 = S * p k := fun k => by linarith [hmul k]
    have hsq_eq : ∀ k : G, z p k * max (z p k) 0 = (max (z p k) 0) ^ 2 := fun k => by
      rcases le_total (z p k) 0 with hk | hk
      · simp [max_eq_right hk]
      · simp [max_eq_left hk, sq]
    have hsum_sq : ∑ k : G, (max (z p k) 0) ^ 2 = S * expenditure p (z p) := by
      simp_rw [← hsq_eq, hmax_eq, expenditure_eq_sum]
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    have hsum_le : ∑ k : G, (max (z p k) 0) ^ 2 ≤ 0 :=
      hsum_sq ▸ mul_nonpos_of_nonneg_of_nonpos hS_nn hwalras
    have hsq0 : (max (z p g) 0) ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1
        (le_antisymm hsum_le (sum_nonneg fun k _ => sq_nonneg _)) g (mem_univ g)
    have hmax0 : max (z p g) 0 = 0 := sq_eq_zero_iff.1 hsq0
    exact (le_max_left (z p g) 0).trans_eq hmax0
  · intro hnonpos
    funext g
    have hmax0 : ∀ k : G, max (z p k) 0 = 0 := fun k => max_eq_right (hnonpos k)
    have hS0 : S = 0 := sum_eq_zero fun k _ => hmax0 k
    simp [gndPriceMap_apply, hmax0 g, show ∑ k : G, max (z p k) 0 = 0 from hS0]

/-- At strictly positive prices satisfying weak Walras's law, `IsWalrasianEquilibrium`
coincides with being a fixed point of `gndPriceMap z`. -/
theorem isWalrasianEquilibrium_iff_isFixedPt_gndPriceMap
    {z : (G → ℝ) → G → ℝ} {p : G → ℝ}
    (hp_pos : ∀ g, 0 < p g) (hwalras : expenditure p (z p) ≤ 0) :
    IsWalrasianEquilibrium z p ↔ IsFixedPt (gndPriceMap z) p := by
  rw [IsWalrasianEquilibrium, and_iff_right hp_pos, isFixedPt_gndPriceMap_iff hwalras]

/-- Existence of a fixed point of `gndPriceMap z` on `priceSimplex G` via Brouwer's fixed-point
theorem on the simplex (`Cslib.Brouwer.exists_isFixedPt_simplex`). -/
theorem exists_isFixedPt_gndPriceMap [Nonempty G] {z : (G → ℝ) → G → ℝ}
    (hz : ContinuousOn z (priceSimplex G)) :
    ∃ p ∈ priceSimplex G, IsFixedPt (gndPriceMap z) p := by
  obtain ⟨p, hp, hfix⟩ := Cslib.Brouwer.exists_isFixedPt_simplex
    (gndPriceMap_mapsTo z) (continuousOn_gndPriceMap hz)
  exact ⟨p, hp, hfix⟩

end TatonnementMap

end Cslib.GameTheory.Market
