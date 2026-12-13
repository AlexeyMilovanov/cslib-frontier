/-
Copyright (c) 2026 OpenAI, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Asymptotics
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption
import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Padding
import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Product

/-!
# From finite-scale capped seeds to Theorem 1.2 (`ExcessTheorem`)

Proves `Cslib.Polyhedra.Hirsch.pad_excess` (padding any regular rational H-polytope to a prescribed
dimension and facet excess without decreasing face-graph distance) and the conditional step
`Cslib.Polyhedra.Hirsch.excess_of_cap : CapLemma → ExcessTheorem`. Neither `CapLemma` nor
`ExcessTheorem` is proved unconditionally here (`#9001`).

## Main results

* `Cslib.Polyhedra.Hirsch.pad_excess`: taking the product with a simplex and a polygon raises a
  regular rational H-polytope to any prescribed dimension `d ≥ dim + 3` and excess satisfying
  `facetCount + 2 ≤ excess + dim` without shrinking vertex distances.
* `Cslib.Polyhedra.Hirsch.excess_of_cap`: `CapLemma` implies `ExcessTheorem`
  ([OpenAI2026Hirsch, Theorem 1.2]).

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Excess` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

public section

noncomputable section

open Filter

namespace Cslib.Polyhedra.Hirsch

/-- Any regular rational H-polytope can be padded (via a product with a simplex and a polygon) to
prescribed dimension `d ≥ poly.dimension + 3` and facet excess satisfying
`poly.facetCount + 2 ≤ excess + poly.dimension` while preserving regularity and not decreasing
`moves`-move distance (`1 ≤ moves`). -/
theorem pad_excess (poly : RationalHPolytope) (reg : poly.sys.IsRegular)
    {d excess moves : ℕ} (hd : poly.dimension + 3 ≤ d)
    (hf : poly.facetCount + 2 ≤ excess + poly.dimension)
    (hm : 1 ≤ moves) (first last : poly.V) :
    ∃ padded : RationalHPolytope, padded.sys.IsRegular ∧ padded.dimension = d ∧
      padded.facetCount = d + excess ∧ ∃ src dst : padded.V,
        poly.dist moves first last ≤ padded.dist moves src dst := by
  obtain ⟨sim, hs, hsd, hsf⟩ := simplex (d - poly.dimension - 2) (by omega)
  obtain ⟨gon, hg, hgd, hgf⟩ := polygon (excess + poly.dimension - poly.facetCount + 1) (by omega)
  let pad := sim.product gon
  have hp := sim.product_isRegular gon hs hg
  refine ⟨poly.product pad, poly.product_isRegular pad reg hp, ?_, ?_, ?_⟩
  · rw [poly.product_dimension pad, sim.product_dimension gon, hsd, hgd]
    omega
  · rw [poly.product_facetCount pad reg hp, sim.product_facetCount gon hs hg, hsf, hgf]
    omega
  · let anchor : pad.V := Classical.arbitrary _
    exact ⟨poly.pair pad first anchor, poly.pair pad last anchor, by
      simpa only [RationalHPolytope.project_pair] using
        poly.product_dist pad reg hp hm (poly.pair pad first anchor) (poly.pair pad last anchor)⟩

private theorem min_rpow_le_scale_pow {d excess power scale : ℕ} {aa bb : ℝ}
    (hs : (1 : ℝ) ≤ (min d excess : ℕ)) (hpow : max aa bb < power)
    (lower : ((min d excess : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ scale) :
    min ((excess : ℝ) ^ aa) ((d : ℝ) ^ bb) ≤ (scale : ℝ) ^ (4 * power) := by
  have hmin : min ((excess : ℝ) ^ aa) ((d : ℝ) ^ bb) ≤ ((min d excess : ℕ) : ℝ) ^ (power : ℝ) := by
    rcases le_total d excess with hle | hle
    · rw [min_eq_left hle]
      exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_le (min_eq_left hle ▸ hs)
        ((le_max_right _ _).trans hpow.le))
    · rw [min_eq_right hle]
      exact (min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_le (min_eq_right hle ▸ hs)
        ((le_max_left _ _).trans hpow.le))
  refine hmin.trans ?_
  rw [show (power : ℝ) = (1 / 4) * (4 * power : ℕ) by simp,
    Real.rpow_mul (by positivity), Real.rpow_natCast]
  exact pow_le_pow_left₀ (by positivity) lower _

/-- A step toward [OpenAI2026Hirsch, Theorem 1.2] (`#9001`): `CapLemma`, which is not proved here,
implies `ExcessTheorem` by choosing a scale `scale ∈ [m^{1/4}, m^{1/3}]` (`m = min d excess`),
scaling multiplicity to match `excess / (2 * scale ^ 2)`, and padding with `pad_excess`. -/
theorem excess_of_cap (cap : CapLemma) : ExcessTheorem := by
  intro aa bb ha hb
  obtain ⟨power, hpow⟩ := exists_nat_gt (max aa bb)
  obtain ⟨base, hbase, gamma, hg, hseed⟩ :=
    cap (4 * power + 2) (by omega) (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨start, hseed⟩ := eventually_atTop.mp hseed
  obtain ⟨threshold, hth⟩ := eventually_atTop.mp ((eventually_ge_atTop 8).and
    ((eventually_scale hbase start (lo := 1 / 4) (hi := 1 / 3) (by norm_num) (by norm_num)).and
      (eventually_mul_rpow_le_rpow (a := (1 / 3) * 2) (b := 1) (by norm_num) 8)))
  refine ⟨1 / 4, (1 / 4) * gamma, by norm_num, by positivity, threshold, fun d excess hlarge => ?_⟩
  let size := min d excess
  obtain ⟨hsize, ⟨height, hh, lower, upper⟩, hbudget⟩ := hth size hlarge
  let scale := base ^ height
  have hv : (8 : ℝ) ≤ size := Nat.cast_le.mpr hsize
  have hs : (1 : ℝ) ≤ size := by linarith
  have hd : (size : ℝ) ≤ d := Nat.cast_le.mpr (min_le_left _ _)
  have he : (size : ℝ) ≤ excess := Nat.cast_le.mpr (min_le_right _ _)
  have hn : (1 : ℝ) ≤ scale := (Real.one_le_rpow hs (by norm_num)).trans lower
  have hbnd : 8 * (scale : ℝ) ^ 2 ≤ size := by
    rw [Real.rpow_one, Real.rpow_mul (by positivity), Real.rpow_two] at hbudget
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) upper 2)
      (by norm_num)).trans hbudget
  have hden : 0 < 2 * (scale : ℝ) ^ 2 := by positivity
  let ratio := (excess : ℝ) / (2 * (scale : ℝ) ^ 2)
  let mult := ⌊ratio⌋₊
  have hr : 2 ≤ ratio := (le_div_iff₀ hden).mpr (by linarith)
  have hru : (mult : ℝ) * (2 * (scale : ℝ) ^ 2) ≤ excess :=
    (le_div_iff₀ hden).mp (Nat.floor_le (by linarith))
  have hrl : (excess : ℝ) ≤ 2 * mult * (2 * (scale : ℝ) ^ 2) :=
    (div_le_iff₀ hden).mp (by linarith [Nat.lt_floor_add_one ratio])
  obtain ⟨poly, obj, reg, hdim, hfac, cost⟩ :=
    hseed height hh mult (Nat.le_floor (by simpa using one_le_two.trans hr))
  have hsq (e : ℝ) (hx : e ≤ 2) : (scale : ℝ) ^ e ≤ (scale : ℝ) ^ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn hx
  have hdim' : poly.dimension + 3 ≤ d := by
    have hu := hdim.trans (hsq _ (by norm_num))
    exact_mod_cast (show (poly.dimension : ℝ) + 3 ≤ d by linarith)
  have hfac' : poly.facetCount + 2 ≤ excess := by
    have hu := hfac.trans (mul_le_mul_of_nonneg_left (hsq _ (by norm_num)) (Nat.cast_nonneg _))
    exact_mod_cast (show (poly.facetCount : ℝ) + 2 ≤ excess by linarith)
  let moves := ⌊(size : ℝ) ^ ((1 / 4) * gamma)⌋₊
  have hm : 1 ≤ moves :=
    Nat.le_floor (by simpa using Real.one_le_rpow hs (show 0 ≤ 1 / 4 * gamma by positivity))
  have hm' : moves ≤ ⌊(scale : ℝ) ^ gamma⌋₊ := Nat.floor_mono <| by
    rw [Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) lower hg.le
  obtain ⟨padded, hp, hpd, hpf, src, dst, hdist⟩ :=
    pad_excess poly reg hdim' (hfac'.trans (Nat.le_add_right _ _)) hm obj.high obj.low
  refine ⟨padded, hp.isSimple, padded.connected hp le_rfl, hpd, hpf, src, dst, ?_⟩
  calc
    _ ≤ ((mult : ℝ) * (scale : ℝ) ^ 2) * (scale : ℝ) ^ (4 * power) :=
      mul_le_mul (by linarith) (min_rpow_le_scale_pow hs hpow lower) (by positivity) (by positivity)
    _ = (mult * scale ^ (4 * power + 2) : ℕ) := by
      simp only [Nat.cast_mul, Nat.cast_pow, pow_add]
      ring
    _ ≤ _ := Nat.cast_le.mpr (((cost _ _).1 obj.gap_extremes).trans
      ((poly.dist_anti reg hm hm' obj.high obj.low).trans hdist))

end Cslib.Polyhedra.Hirsch
