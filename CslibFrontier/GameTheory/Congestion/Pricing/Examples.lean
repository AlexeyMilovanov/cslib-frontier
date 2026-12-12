/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.Pricing.Oligopoly
public import CslibFrontier.GameTheory.Congestion.Pricing.ParallelSerial
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Worked examples and boundary families for network pricing games

This module formalizes the canonical worked example and the two unbounded-inefficiency boundary
families of [OzdaglarSrikant2007], Section 22.2:

1. **NRTV Example 22.1** ([OzdaglarSrikant2007], §22.2.1, Figure 22.1, pp. 579–580):
   Two parallel links routing `d = 1` unit of traffic with reservation utility `R = 1` and
   latencies `l₀(x) = x² / 3`, `l₁(x) = 2 x / 3`. We verify all four regimes:
   * unique social optimum `x^S = ![2 / 3, 1 / 3]` with surplus `67 / 81` and Pigovian tolls
     `![8 / 27, 2 / 9]`;
   * unique unpriced Wardrop flow `x^{WE} = ![√3 - 1, 2 - √3]` (`0.73 < x^{WE}_0 < 0.74`,
     strictly suboptimal);
   * Monopoly Equilibrium `(![23 / 27, 7 / 9], ![2 / 3, 1 / 3])` achieving `100%` efficiency and
     zero consumer surplus;
   * Duopoly Oligopoly Equilibrium
     `x^{OE} = ![(2 √6 - 2) / 5, (7 - 2 √6) / 5]` (`0.57 < x^{OE}_0 < 0.59 < 2 / 3`),
     `p^{OE} = ![(4 √6 + 36) / 75, (16 √6 - 6) / 75]` (`0.60 < p^{OE}_0 < 0.62`,
     `0.43 < p^{OE}_1 < 0.45`), satisfying Eq. (22.27), strictly positive consumer surplus, and
     strictly lower social surplus than the monopoly equilibrium.
2. **Elastic-traffic unbounded inefficiency without concave marginal utility**
   ([OzdaglarSrikant2007], §22.2.6, p. 585): using the smooth strictly increasing, strictly concave
   utility `u(x) = 1 - (1 + x)⁻¹ + (1 / 8) log (1 + x)` (whose marginal utility `u'` is not
   concave) on a single linear-latency link `l(x) = δ x`, pure-strategy elastic oligopoly
   efficiency becomes arbitrarily close to `0` as `δ → 0⁺`, showing concavity of `u'` in Theorem
   22.4 is indispensable.
3. **Parallel-serial unbounded inefficiency with positive zero-flow latency `l_i(0) > 0`**
   ([OzdaglarSrikant2007], §22.2.6, p. 586; [AcemogluOzdaglar2007JSAC]): relaxing `l_i(0) = 0` on
   a two-path parallel-serial network yields full-demand strict oligopoly equilibria
   (`IsStrongSerialOligopolyEquilibrium`) with social surplus arbitrarily close to `0` against
   optimal surplus `1`, showing `l_i(0) = 0` in Theorem 22.5 is indispensable.

## Main definitions

* `Cslib.GameTheory.twoLinkQuadLatency`, `twoLinkQuadLatencyDeriv`, `twoLinkQuadUnpricedFlow`,
  `twoLinkQuadDuopolyFlow`, `twoLinkQuadDuopolyPrice`: data of Example 22.1 ([OzdaglarSrikant2007],
  pp. 579–580).
* `Cslib.GameTheory.nonConcaveDerivUtility`, `nonConcaveDerivUtilityDeriv`: smooth strictly concave
  utility with convex marginal utility for the elastic-traffic boundary family.
* `Cslib.GameTheory.SerialPosBaseLink`, `serialPosBaseLatency`, `serialPosBasePrice`,
  `serialPosBaseFlow`: two-path parallel-serial family with positive zero-flow latency `l₁(0) > 0`.

## Main results

* `Cslib.GameTheory.ex22_1_isSocialOptimum`, `ex22_1_socialSurplus_opt`, `ex22_1_pigovianPrice`,
  `ex22_1_isPricedWardrop_unpriced`, `ex22_1_unpriced_bounds`, `ex22_1_monopoly_properties`,
  `ex22_1_duopoly_isOligopolyEquilibrium`, `ex22_1_duopoly_markup`,
  `ex22_1_duopoly_consumerSurplus_pos`, `ex22_1_duopoly_surplus_lt_opt`, `ex22_1_duopoly_bounds`:
  full analysis of Example 22.1 ([OzdaglarSrikant2007], pp. 579–580).
* `Cslib.GameTheory.elasticNonConcaveDeriv_efficiency_lt`: elastic oligopoly efficiency can be
  arbitrarily close to `0` without concave `u'` ([OzdaglarSrikant2007], §22.2.6, p. 585).
* `Cslib.GameTheory.serialPosBase_isStrongSerialOligopolyEquilibrium`,
  `Cslib.GameTheory.serialPosBase_efficiency_lt`: full-demand strict serial OE efficiency can be
  arbitrarily close to `0` when `l_i(0) > 0` ([OzdaglarSrikant2007], §22.2.6, p. 586).

## References

* [AcemogluOzdaglar2007JSAC]
* [OzdaglarSrikant2007]
-/

public section

namespace Cslib.GameTheory

/-! ### 1. NRTV Example 22.1 (pp. 579–580) -/

section Example22_1

/-- Latency functions `l₀(x) = x² / 3` and `l₁(x) = 2 x / 3` of NRTV Example 22.1
([OzdaglarSrikant2007], §22.2.1, Figure 22.1, pp. 579–580). -/
@[expose] noncomputable def twoLinkQuadLatency (i : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 then x ^ 2 / 3 else 2 * x / 3

/-- Latency derivatives `l₀'(x) = 2 x / 3` and `l₁'(x) = 2 / 3` of `twoLinkQuadLatency`. -/
@[expose] noncomputable def twoLinkQuadLatencyDeriv (i : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 then 2 * x / 3 else 2 / 3

/-- Unique unpriced Wardrop flow `x^{WE} = ![√3 - 1, 2 - √3]` of NRTV Example 22.1. -/
@[expose] noncomputable def twoLinkQuadUnpricedFlow : Fin 2 → ℝ :=
  ![Real.sqrt 3 - 1, 2 - Real.sqrt 3]

/-- Duopoly equilibrium flow `x^{OE} = ![(2 √6 - 2) / 5, (7 - 2 √6) / 5]` of NRTV Example 22.1. -/
@[expose] noncomputable def twoLinkQuadDuopolyFlow : Fin 2 → ℝ :=
  ![(2 * Real.sqrt 6 - 2) / 5, (7 - 2 * Real.sqrt 6) / 5]

/-- Duopoly equilibrium prices `p^{OE} = ![(4 √6 + 36) / 75, (16 √6 - 6) / 75]` of NRTV
Example 22.1. -/
@[expose] noncomputable def twoLinkQuadDuopolyPrice : Fin 2 → ℝ :=
  ![(4 * Real.sqrt 6 + 36) / 75, (16 * Real.sqrt 6 - 6) / 75]

theorem ex22_1_smoothConvex :
    SmoothConvexLatencies twoLinkQuadLatency twoLinkQuadLatencyDeriv where
  zero_at_zero i := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [twoLinkQuadLatency]
  monotoneOn i := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · intro a ha b _ hab
      simp only [twoLinkQuadLatency, ↓reduceIte]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hab 2) (by positivity)
    · intro a _ b _ hab
      simp only [twoLinkQuadLatency, one_ne_zero, ↓reduceIte]
      linarith
  convexOn i := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · refine ⟨convex_Ici 0, fun a _ b _ w₁ w₂ hw₁ hw₂ hw => ?_⟩
      simp only [twoLinkQuadLatency, ↓reduceIte, smul_eq_mul]
      have hdiff : w₁ * (a ^ 2 / 3) + w₂ * (b ^ 2 / 3) - (w₁ * a + w₂ * b) ^ 2 / 3 =
          w₁ * w₂ * (a - b) ^ 2 / 3 := by
        rw [show w₁ = 1 - w₂ by linarith]
        ring
      have hnn : 0 ≤ w₁ * w₂ * (a - b) ^ 2 / 3 := by positivity
      linarith
    · refine ⟨convex_Ici 0, fun a _ b _ w₁ w₂ _ _ _ => ?_⟩
      simp only [twoLinkQuadLatency, one_ne_zero, ↓reduceIte, smul_eq_mul]
      linarith
  hasDerivAt i x _ := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp only [twoLinkQuadLatencyDeriv, ↓reduceIte]
      have hfun : twoLinkQuadLatency 0 = fun y => (y * y) / 3 := by
        ext y
        simp only [twoLinkQuadLatency, ↓reduceIte]
        ring
      rw [hfun]
      convert (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 3) using 1
      ring
    · simp only [twoLinkQuadLatencyDeriv, one_ne_zero, ↓reduceIte]
      have hfun : twoLinkQuadLatency 1 = fun y => (2 * y) / 3 := by
        ext y
        simp [twoLinkQuadLatency, one_ne_zero]
      rw [hfun]
      convert (((hasDerivAt_id' x).const_mul 2).div_const 3) using 1
      ring

private theorem ex22_1_strictMonoOn (i : Fin 2) :
    StrictMonoOn (twoLinkQuadLatency i) (Set.Ici 0) := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · intro a ha b _ hab
    simp only [twoLinkQuadLatency, ↓reduceIte]
    have hsq : a ^ 2 < b ^ 2 := by nlinarith [Set.mem_Ici.mp ha]
    linarith
  · intro a _ b _ hab
    simp only [twoLinkQuadLatency, one_ne_zero, ↓reduceIte]
    linarith

/-- Optimal social surplus `67 / 81` at `x^S = ![2 / 3, 1 / 3]` in Example 22.1
([OzdaglarSrikant2007], §22.2.1, p. 579). -/
theorem ex22_1_socialSurplus_opt :
    socialSurplus 1 twoLinkQuadLatency ![2 / 3, 1 / 3] = 67 / 81 := by
  simp [socialSurplus, Fin.sum_univ_two, twoLinkQuadLatency]
  norm_num

/-- Pigovian marginal-congestion tolls `![8 / 27, 2 / 9]` at `x^S = ![2 / 3, 1 / 3]` in
Example 22.1 ([OzdaglarSrikant2007], §22.2.1–22.2.2, pp. 579–581). -/
theorem ex22_1_pigovianPrice :
    pigovianPrice twoLinkQuadLatencyDeriv ![2 / 3, 1 / 3] = ![8 / 27, 2 / 9] := by
  funext i
  fin_cases i <;> simp [pigovianPrice, twoLinkQuadLatencyDeriv] <;> norm_num

/-- Unique social optimum `x^S = ![2 / 3, 1 / 3]` in Example 22.1
([OzdaglarSrikant2007], §22.2.1, p. 579). -/
theorem ex22_1_isSocialOptimum :
    IsSocialOptimum 1 1 twoLinkQuadLatency ![2 / 3, 1 / 3] ∧
      ∀ y, IsSocialOptimum 1 1 twoLinkQuadLatency y → y = ![2 / 3, 1 / 3] := by
  have hopt : IsSocialOptimum 1 1 twoLinkQuadLatency ![2 / 3, 1 / 3] := by
    rw [ex22_1_smoothConvex.isSocialOptimum_iff_kkt]
    refine ⟨⟨fun i => by fin_cases i <;> norm_num, by
        simp [Fin.sum_univ_two]
        norm_num⟩,
      5 / 9, by norm_num, by
        simp [Fin.sum_univ_two]
        norm_num,
      fun i => ?_, fun i _ => ?_⟩
    · fin_cases i <;> simp [twoLinkQuadLatency, twoLinkQuadLatencyDeriv] <;> norm_num
    · fin_cases i <;> simp [twoLinkQuadLatency, twoLinkQuadLatencyDeriv] <;> norm_num
  refine ⟨hopt, fun y hy => ?_⟩
  have hge : (67 : ℝ) / 81 ≤ socialSurplus 1 twoLinkQuadLatency y := by
    rw [← ex22_1_socialSurplus_opt]
    exact hy.2 ![2 / 3, 1 / 3] hopt.1
  have hid : 67 / 81 - socialSurplus 1 twoLinkQuadLatency y =
      (5 / 9) * (1 - y 0 - y 1) + (y 0 - 2 / 3) ^ 2 * (y 0 + 4 / 3) / 3 +
        (2 / 3) * (y 1 - 1 / 3) ^ 2 := by
    simp only [socialSurplus, Fin.sum_univ_two, twoLinkQuadLatency, ↓reduceIte, one_ne_zero]
    ring
  have hysum : y 0 + y 1 ≤ 1 := by simpa only [Fin.sum_univ_two] using hy.1.2
  have hy0 : 0 ≤ y 0 := hy.1.1 0
  have hterm0 : 0 ≤ (5 / 9 : ℝ) * (1 - y 0 - y 1) := by linarith
  have hterm1 : 0 ≤ (y 0 - 2 / 3) ^ 2 * (y 0 + 4 / 3) / 3 := by positivity
  have hterm2 : 0 ≤ (2 / 3 : ℝ) * (y 1 - 1 / 3) ^ 2 := by positivity
  have hsq0 : (y 0 - 2 / 3) ^ 2 = 0 := by nlinarith
  have hsq1 : (y 1 - 1 / 3) ^ 2 = 0 := by nlinarith
  have heq0 : y 0 = 2 / 3 := by nlinarith [sq_eq_zero_iff.mp hsq0]
  have heq1 : y 1 = 1 / 3 := by nlinarith [sq_eq_zero_iff.mp hsq1]
  funext i
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simpa only [Matrix.cons_val_zero] using heq0
  · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using heq1

private theorem sqrt_pow_three {c : ℝ} (hc : 0 ≤ c) : Real.sqrt c ^ 3 = c * Real.sqrt c := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Real.sq_sqrt hc]

private theorem sqrt_three_bounds : (173 : ℝ) / 100 < Real.sqrt 3 ∧ Real.sqrt 3 < 174 / 100 := by
  have hlo : (173 / 100 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 3 < 174 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact ⟨hlo, hhi⟩

private theorem sqrt_six_bounds : (244 : ℝ) / 100 < Real.sqrt 6 ∧ Real.sqrt 6 < 245 / 100 := by
  have hlo : (244 / 100 : ℝ) < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 6 < 245 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact ⟨hlo, hhi⟩

/-- Unpriced Wardrop equilibrium `x^{WE} = ![√3 - 1, 2 - √3]` in Example 22.1 and its uniqueness
([OzdaglarSrikant2007], §22.2.1, p. 579). -/
theorem ex22_1_isPricedWardrop_unpriced :
    IsPricedWardrop 1 1 twoLinkQuadLatency 0 twoLinkQuadUnpricedFlow ∧
      ∀ y, IsPricedWardrop 1 1 twoLinkQuadLatency 0 y → y = twoLinkQuadUnpricedFlow := by
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hlo, hhi⟩ := sqrt_three_bounds
  have heq_lat : twoLinkQuadLatency 0 (Real.sqrt 3 - 1) =
      twoLinkQuadLatency 1 (2 - Real.sqrt 3) := by
    simp only [twoLinkQuadLatency, ↓reduceIte, one_ne_zero]
    nlinarith [h3sq]
  have hsum : ∑ i : Fin 2, twoLinkQuadUnpricedFlow i = 1 := by
    simp only [Fin.sum_univ_two, twoLinkQuadUnpricedFlow, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hw : IsPricedWardrop 1 1 twoLinkQuadLatency 0 twoLinkQuadUnpricedFlow :=
    isPricedWardrop_of_effectiveCost_eq (K := 2 * (2 - Real.sqrt 3) / 3)
      ⟨fun i => by
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
          simp only [twoLinkQuadUnpricedFlow, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
          linarith,
        hsum.le⟩
      (fun k => by
        rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
          simp only [twoLinkQuadUnpricedFlow, Matrix.cons_val_zero, Matrix.cons_val_one,
            Pi.zero_apply, add_zero]
        · rw [heq_lat]
          simp only [twoLinkQuadLatency, one_ne_zero, ↓reduceIte]
        · simp only [twoLinkQuadLatency, one_ne_zero, ↓reduceIte])
      (by linarith) (fun _ => hsum)
  exact ⟨hw, fun y hy => hy.eq_of_strictMonoOn ex22_1_strictMonoOn hw⟩

/-- Numerical bounds and strict suboptimality of the unpriced Wardrop flow in Example 22.1:
`0.73 < x^{WE}_0 < 0.74`, `0.26 < x^{WE}_1 < 0.27`, `x^S_0 < x^{WE}_0`, and
`S(x^{WE}) < S(x^S) = 67 / 81` ([OzdaglarSrikant2007], §22.2.1, p. 579). -/
theorem ex22_1_unpriced_bounds :
    (73 : ℝ) / 100 < twoLinkQuadUnpricedFlow 0 ∧ twoLinkQuadUnpricedFlow 0 < 74 / 100 ∧
      (26 : ℝ) / 100 < twoLinkQuadUnpricedFlow 1 ∧ twoLinkQuadUnpricedFlow 1 < 27 / 100 ∧
      (2 : ℝ) / 3 < twoLinkQuadUnpricedFlow 0 ∧
      socialSurplus 1 twoLinkQuadLatency twoLinkQuadUnpricedFlow <
        socialSurplus 1 twoLinkQuadLatency ![2 / 3, 1 / 3] := by
  obtain ⟨hlo, hhi⟩ := sqrt_three_bounds
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsurp_we : socialSurplus 1 twoLinkQuadLatency twoLinkQuadUnpricedFlow =
      (2 * Real.sqrt 3 - 1) / 3 := by
    simp only [socialSurplus, Fin.sum_univ_two, twoLinkQuadUnpricedFlow,
      Matrix.cons_val_zero, Matrix.cons_val_one, twoLinkQuadLatency, ↓reduceIte, one_ne_zero]
    nlinarith [h3sq, sqrt_pow_three (by norm_num : (0 : ℝ) ≤ 3)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [twoLinkQuadUnpricedFlow, Matrix.cons_val_zero]
    linarith
  · simp only [twoLinkQuadUnpricedFlow, Matrix.cons_val_zero]
    linarith
  · simp only [twoLinkQuadUnpricedFlow, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith
  · simp only [twoLinkQuadUnpricedFlow, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith
  · simp only [twoLinkQuadUnpricedFlow, Matrix.cons_val_zero]
    linarith
  · rw [hsurp_we, ex22_1_socialSurplus_opt]
    have hsq_lt : (27 * Real.sqrt 3) ^ 2 < 47 ^ 2 := by nlinarith [h3sq]
    have hlt : 27 * Real.sqrt 3 < 47 := by nlinarith [Real.sqrt_nonneg 3]
    linarith

/-- Monopoly Equilibrium characterization in Example 22.1: `p^{ME} = ![23 / 27, 7 / 9]`,
`x^{ME} = ![2 / 3, 1 / 3]`, zero consumer surplus, and full efficiency `67 / 81`
([OzdaglarSrikant2007], §22.2.1, p. 580). -/
theorem ex22_1_monopoly_properties :
    (∃ p : Fin 2 → ℝ, IsMonopolyEquilibrium 1 1 twoLinkQuadLatency p ![2 / 3, 1 / 3]) ∧
      ∀ p : Fin 2 → ℝ, IsMonopolyEquilibrium 1 1 twoLinkQuadLatency p ![2 / 3, 1 / 3] →
        p 0 = 23 / 27 ∧ p 1 = 7 / 9 ∧
        consumerSurplus 1 twoLinkQuadLatency p ![2 / 3, 1 / 3] = 0 ∧
        monopolyProfit p ![2 / 3, 1 / 3] = 67 / 81 := by
  have hex := (exists_isMonopolyEquilibrium_iff_isSocialOptimum (d := 1) (R := 1) zero_le_one
    ex22_1_smoothConvex.zero_at_zero).mpr ex22_1_isSocialOptimum.1
  have hlat0 : ∀ k, 0 ≤ twoLinkQuadLatency k 0 := fun k => (ex22_1_smoothConvex.zero_at_zero k).ge
  refine ⟨hex, fun p hme => ?_⟩
  have hp0 := hme.price_eq_sub_latency hlat0 (i := 0) (by simp)
  have hp1 := hme.price_eq_sub_latency hlat0 (i := 1) (by simp)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, twoLinkQuadLatency, ↓reduceIte,
    one_ne_zero] at hp0 hp1
  refine ⟨?_, ?_, hme.consumerSurplus_eq_zero hlat0,
    (hme.monopolyProfit_eq_socialSurplus hlat0).trans ex22_1_socialSurplus_opt⟩
  · rw [hp0]
    norm_num
  · rw [hp1]
    norm_num

/-- **Duopoly Oligopoly Equilibrium of NRTV Example 22.1** ([OzdaglarSrikant2007], §22.2.1, p. 580):
with each link controlled by an independent provider (`owner = id`), `(twoLinkQuadDuopolyPrice,
twoLinkQuadDuopolyFlow)` is a pure-strategy Oligopoly Equilibrium satisfying Eq. (22.27). -/
theorem ex22_1_duopoly_isOligopolyEquilibrium :
    IsOligopolyEquilibrium 1 1 twoLinkQuadLatency id
      twoLinkQuadDuopolyPrice twoLinkQuadDuopolyFlow := by
  have h6sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  obtain ⟨hlo, hhi⟩ := sqrt_six_bounds
  set a : ℝ := (2 * Real.sqrt 6 - 2) / 5 with ha_def
  set b : ℝ := (7 - 2 * Real.sqrt 6) / 5 with hb_def
  set p0 : ℝ := (4 * Real.sqrt 6 + 36) / 75 with hp0_def
  set p1 : ℝ := (16 * Real.sqrt 6 - 6) / 75 with hp1_def
  have hab : a + b = 1 := by linarith
  have ha_quad : 5 * a ^ 2 + 4 * a - 4 = 0 := by nlinarith [h6sq]
  have hp0_eq : p0 = 2 / 3 * a * (a + 1) := by nlinarith [h6sq]
  have hp1_eq : p1 = 2 / 3 * b * (a + 1) := by nlinarith [h6sq]
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hp0_pos : 0 < p0 := by linarith
  have hp1_pos : 0 < p1 := by linarith
  have heff_eq : a ^ 2 / 3 + p0 = 2 * b / 3 + p1 := by nlinarith [hab, ha_quad, hp0_eq, hp1_eq]
  have heff_lt : 2 * b / 3 + p1 < 1 := by linarith
  have hsum : ∑ i : Fin 2, twoLinkQuadDuopolyFlow i = 1 := by
    simpa only [Fin.sum_univ_two, twoLinkQuadDuopolyFlow, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hab
  have hp_nn : ∀ i : Fin 2, 0 ≤ twoLinkQuadDuopolyPrice i := fun i => by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · exact hp0_pos.le
    · exact hp1_pos.le
  have hw : IsPricedWardrop 1 1 twoLinkQuadLatency
      twoLinkQuadDuopolyPrice twoLinkQuadDuopolyFlow :=
    isPricedWardrop_of_effectiveCost_eq (K := 2 * b / 3 + p1)
      ⟨fun i => by
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
        · exact ha_pos.le
        · exact hb_pos.le,
        hsum.le⟩
      (fun k => by
        rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
          simp only [twoLinkQuadDuopolyFlow, twoLinkQuadDuopolyPrice, Matrix.cons_val_zero,
            Matrix.cons_val_one, twoLinkQuadLatency, ↓reduceIte, one_ne_zero]
        · exact heff_eq
        · rfl)
      heff_lt.le (fun _ => hsum)
  refine ⟨hp_nn, hw, fun s p' x' _ hp'other hw' => ?_⟩
  have hsum' : x' 0 + x' 1 ≤ 1 := by simpa only [Fin.sum_univ_two] using hw'.1.2
  simp only [providerProfit, id_eq, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_singleton]
  rcases (hw'.1.1 s).eq_or_lt with hs0 | hspos
  · rw [← hs0, mul_zero]
    exact mul_nonneg (hp_nn s) (hw.1.1 s)
  · rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
    · change p' 0 * x' 0 ≤ p0 * a
      have hp'1 : p' 1 = p1 := hp'other 1 (by decide)
      have hward := hw'.2.1 0 1 hspos
      simp only [twoLinkQuadLatency, ↓reduceIte, one_ne_zero, hp'1] at hward
      have hle_p : p' 0 ≤ 2 * (1 - x' 0) / 3 + p1 - x' 0 ^ 2 / 3 := by linarith
      have hprof_le : p' 0 * x' 0 ≤ (2 * (1 - x' 0) / 3 + p1 - x' 0 ^ 2 / 3) * x' 0 :=
        mul_le_mul_of_nonneg_right hle_p hspos.le
      have hcubic : p0 * a - (2 * (1 - x' 0) / 3 + p1 - x' 0 ^ 2 / 3) * x' 0 =
          (x' 0 - a) ^ 2 * (x' 0 + 2 * a + 2) / 3 := by
        have hp0_val : p0 = 2 * (1 - a) / 3 + p1 - a ^ 2 / 3 := by linarith [hab, heff_eq]
        have hlin : p1 = a ^ 2 + 4 * a / 3 - 2 / 3 := by nlinarith [hab, ha_quad, hp1_eq]
        rw [hp0_val, hlin]
        ring
      have hnn : 0 ≤ (x' 0 - a) ^ 2 * (x' 0 + 2 * a + 2) / 3 := by
        have hx0 := hw'.1.1 0
        positivity
      linarith
    · change p' 1 * x' 1 ≤ p1 * b
      have hp'0 : p' 0 = p0 := hp'other 0 (by decide)
      have hward := hw'.2.1 1 0 hspos
      simp only [twoLinkQuadLatency, ↓reduceIte, one_ne_zero, hp'0] at hward
      have hx'0_le : x' 0 ^ 2 ≤ (1 - x' 1) ^ 2 :=
        pow_le_pow_left₀ (hw'.1.1 0) (by linarith) 2
      have hle_p : p' 1 ≤ (1 - x' 1) ^ 2 / 3 + p0 - 2 * x' 1 / 3 := by linarith
      have hprof_le : p' 1 * x' 1 ≤ ((1 - x' 1) ^ 2 / 3 + p0 - 2 * x' 1 / 3) * x' 1 :=
        mul_le_mul_of_nonneg_right hle_p hspos.le
      have hcubic : p1 * b - ((1 - x' 1) ^ 2 / 3 + p0 - 2 * x' 1 / 3) * x' 1 =
          (x' 1 - b) ^ 2 * (4 - 2 * b - x' 1) / 3 := by
        have hp1_val : p1 = (1 - b) ^ 2 / 3 + p0 - 2 * b / 3 := by
          rw [show (1 : ℝ) - b = a by linarith [hab]]
          linarith [heff_eq]
        have hlin : p0 = 8 * b / 3 - b ^ 2 - 1 / 3 := by nlinarith [hab, ha_quad, hp0_eq]
        rw [hp1_val, hlin]
        ring
      have hfac_pos : 0 ≤ 4 - 2 * b - x' 1 := by linarith [hw'.1.1 0]
      have hnn : 0 ≤ (x' 1 - b) ^ 2 * (4 - 2 * b - x' 1) / 3 := by positivity
      linarith

/-- Duopoly Eq. (22.27) markup identity in Example 22.1 ([OzdaglarSrikant2007], §22.2.1 & §22.2.4,
pp. 580, 583). -/
theorem ex22_1_duopoly_markup (i : Fin 2) :
    twoLinkQuadDuopolyPrice i = twoLinkQuadDuopolyFlow i *
      (twoLinkQuadLatencyDeriv 0 (twoLinkQuadDuopolyFlow 0) +
        twoLinkQuadLatencyDeriv 1 (twoLinkQuadDuopolyFlow 1)) := by
  obtain ⟨hlo, hhi⟩ := sqrt_six_bounds
  have h6sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  refine ex22_1_duopoly_isOligopolyEquilibrium.price_eq_two_link_markup ex22_1_smoothConvex
    ⟨0, by
      simp only [twoLinkQuadDuopolyPrice, twoLinkQuadDuopolyFlow, Matrix.cons_val_zero]
      nlinarith⟩ ?_
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    simp only [twoLinkQuadDuopolyPrice, twoLinkQuadDuopolyFlow, Matrix.cons_val_zero,
      Matrix.cons_val_one, twoLinkQuadLatency, ↓reduceIte, one_ne_zero] <;>
    nlinarith [h6sq]

/-- Strictly positive consumer surplus at the duopoly equilibrium of Example 22.1
([OzdaglarSrikant2007], §22.2.1, p. 580). -/
theorem ex22_1_duopoly_consumerSurplus_pos :
    0 < consumerSurplus 1 twoLinkQuadLatency twoLinkQuadDuopolyPrice twoLinkQuadDuopolyFlow := by
  obtain ⟨hlo, hhi⟩ := sqrt_six_bounds
  have h6sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h6cube : Real.sqrt 6 ^ 3 = 6 * Real.sqrt 6 := sqrt_pow_three (by norm_num)
  simp only [consumerSurplus, Fin.sum_univ_two, twoLinkQuadDuopolyPrice, twoLinkQuadDuopolyFlow,
    Matrix.cons_val_zero, Matrix.cons_val_one, twoLinkQuadLatency, ↓reduceIte, one_ne_zero]
  nlinarith [h6sq, h6cube]

/-- Strict inefficiency of the duopoly equilibrium relative to the social optimum (and monopoly)
in Example 22.1 ([OzdaglarSrikant2007], §22.2.1, p. 580). -/
theorem ex22_1_duopoly_surplus_lt_opt :
    socialSurplus 1 twoLinkQuadLatency twoLinkQuadDuopolyFlow <
      socialSurplus 1 twoLinkQuadLatency ![2 / 3, 1 / 3] := by
  obtain ⟨hlo, hhi⟩ := sqrt_six_bounds
  have h6sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h6cube : Real.sqrt 6 ^ 3 = 6 * Real.sqrt 6 := sqrt_pow_three (by norm_num)
  rw [ex22_1_socialSurplus_opt]
  simp only [socialSurplus, Fin.sum_univ_two, twoLinkQuadDuopolyFlow, Matrix.cons_val_zero,
    Matrix.cons_val_one, twoLinkQuadLatency, ↓reduceIte, one_ne_zero]
  nlinarith [h6sq, h6cube]

/-- Numerical interval bounds for the duopoly equilibrium flow and prices of Example 22.1
([OzdaglarSrikant2007], §22.2.1, p. 580). -/
theorem ex22_1_duopoly_bounds :
    (57 : ℝ) / 100 < twoLinkQuadDuopolyFlow 0 ∧ twoLinkQuadDuopolyFlow 0 < 59 / 100 ∧
      (41 : ℝ) / 100 < twoLinkQuadDuopolyFlow 1 ∧ twoLinkQuadDuopolyFlow 1 < 43 / 100 ∧
      (60 : ℝ) / 100 < twoLinkQuadDuopolyPrice 0 ∧ twoLinkQuadDuopolyPrice 0 < 62 / 100 ∧
      (43 : ℝ) / 100 < twoLinkQuadDuopolyPrice 1 ∧ twoLinkQuadDuopolyPrice 1 < 45 / 100 := by
  obtain ⟨hlo, hhi⟩ := sqrt_six_bounds
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [twoLinkQuadDuopolyFlow, twoLinkQuadDuopolyPrice, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    linarith

end Example22_1

/-! ### 2. Unbounded elastic inefficiency without concave marginal utility (§22.2.6, p. 585) -/

section ElasticNonConcaveDeriv

/-- Smooth strictly increasing, strictly concave utility `u(x) = 1 - (1 + x)⁻¹ + (1 / 8) log(1 + x)`
on `[0, ∞)` whose marginal utility `u'` is strictly convex rather than concave. -/
@[expose] noncomputable def nonConcaveDerivUtility (x : ℝ) : ℝ :=
  1 - (1 + x)⁻¹ + (1 / 8) * Real.log (1 + x)

/-- Marginal utility `u'(x) = (1 + x)⁻² + (1 / 8) (1 + x)⁻¹` of `nonConcaveDerivUtility`. -/
@[expose] noncomputable def nonConcaveDerivUtilityDeriv (x : ℝ) : ℝ :=
  (1 + x)⁻¹ ^ 2 + (1 / 8) * (1 + x)⁻¹

/-- `nonConcaveDerivUtility` vanishes at `0`. -/
@[simp]
theorem nonConcaveDerivUtility_zero : nonConcaveDerivUtility 0 = 0 := by
  simp [nonConcaveDerivUtility]

/-- Derivative certificate linking `nonConcaveDerivUtility` and `nonConcaveDerivUtilityDeriv` on
`[0, ∞)`. -/
theorem hasDerivAt_nonConcaveDerivUtility {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt nonConcaveDerivUtility (nonConcaveDerivUtilityDeriv x) x := by
  have h1x : 1 + x ≠ 0 := by linarith
  have hadd : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id' x).const_add 1
  have hinv : HasDerivAt (fun y : ℝ => (1 + y)⁻¹) (-(1 / (1 + x) ^ 2)) x := by
    simpa only [neg_div] using hadd.fun_inv h1x
  have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := hadd.log h1x
  have hcomb : HasDerivAt (fun y : ℝ => 1 - (1 + y)⁻¹ + (1 / 8) * Real.log (1 + y))
      (0 - -(1 / (1 + x) ^ 2) + (1 / 8) * (1 / (1 + x))) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_sub hinv).fun_add (hlog.const_mul (1 / 8))
  have hder : 0 - -(1 / (1 + x) ^ 2) + (1 / 8) * (1 / (1 + x)) =
      nonConcaveDerivUtilityDeriv x := by
    unfold nonConcaveDerivUtilityDeriv
    field_simp [h1x]
    ring
  rw [hder] at hcomb
  exact hcomb

private theorem strictAntiOn_nonConcaveDerivUtilityDeriv :
    StrictAntiOn nonConcaveDerivUtilityDeriv (Set.Ici 0) := by
  intro a ha b hb hab
  have ha1 : 0 < 1 + a := by linarith [Set.mem_Ici.mp ha]
  have hb1 : 0 < 1 + b := by linarith [Set.mem_Ici.mp hb]
  have hinv : (1 + b)⁻¹ < (1 + a)⁻¹ := inv_strictAnti₀ ha1 (by linarith)
  have hinv_pos : 0 < (1 + b)⁻¹ := inv_pos.mpr hb1
  unfold nonConcaveDerivUtilityDeriv
  nlinarith

theorem nonConcaveDerivUtility_strictConcaveOn :
    StrictConcaveOn ℝ (Set.Ici 0) nonConcaveDerivUtility := by
  have hcont : ContinuousOn nonConcaveDerivUtility (Set.Ici 0) := fun x hx =>
    (hasDerivAt_nonConcaveDerivUtility hx).continuousAt.continuousWithinAt
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) hcont ?_
  intro x hx y hy hxy
  rw [interior_Ici] at hx hy
  rw [(hasDerivAt_nonConcaveDerivUtility hx.le).deriv,
    (hasDerivAt_nonConcaveDerivUtility hy.le).deriv]
  exact strictAntiOn_nonConcaveDerivUtilityDeriv hx.le hy.le hxy

theorem nonConcaveDerivUtility_strictMonoOn :
    StrictMonoOn nonConcaveDerivUtility (Set.Ici 0) := by
  have hcont : ContinuousOn nonConcaveDerivUtility (Set.Ici 0) := fun x hx =>
    (hasDerivAt_nonConcaveDerivUtility hx).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_nonConcaveDerivUtility hx.le).deriv]
  unfold nonConcaveDerivUtilityDeriv
  have h1x : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
  positivity

theorem not_concaveOn_nonConcaveDerivUtilityDeriv :
    ¬ ConcaveOn ℝ (Set.Ici 0) nonConcaveDerivUtilityDeriv := by
  intro hconc
  have hmid := hconc.2 (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 0))
    (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, nonConcaveDerivUtilityDeriv] at hmid
  norm_num at hmid

private theorem continuousAt_nonConcaveDerivUtilityDeriv {t : ℝ} (ht : 0 ≤ t) :
    ContinuousAt nonConcaveDerivUtilityDeriv t := by
  have h1t : 1 + t ≠ 0 := by positivity
  unfold nonConcaveDerivUtilityDeriv
  fun_prop (disch := assumption)

/-- Monopolist elastic Oligopoly Equilibrium on `[0, 9 / 7]` for `nonConcaveDerivUtility` and
single-link linear latency `δ * t` (`0 < δ ≤ 1 / 8`). -/
private theorem exists_elasticNonConcaveDeriv_oe {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le8 : δ ≤ 1 / 8) :
    ∃ p0 x0 : ℝ, 0 ≤ x0 ∧ x0 ≤ 9 / 7 ∧
      IsElasticOligopolyEquilibrium nonConcaveDerivUtilityDeriv (fun (_ : Fin 1) t => δ * t)
        (fun _ => p0) (fun _ => x0) := by
  let prof : ℝ → ℝ := fun t => t * (nonConcaveDerivUtilityDeriv t - δ * t)
  have hprof_cont : ContinuousOn prof (Set.Icc 0 (9 / 7)) := fun t ht =>
    ContinuousAt.continuousWithinAt <|
      continuousAt_id.mul
        ((continuousAt_nonConcaveDerivUtilityDeriv ht.1).sub
          (continuousAt_const.mul continuousAt_id))
  obtain ⟨x0, hx0_mem, hx0_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), by norm_num, by norm_num⟩ hprof_cont
  have hx0_global : ∀ t : ℝ, 0 ≤ t → prof t ≤ prof x0 := by
    intro t ht
    rcases le_or_gt t (9 / 7) with hle | hgt
    · exact hx0_max ⟨ht, hle⟩
    · have hgap : 81 / 256 - t * nonConcaveDerivUtilityDeriv t =
          (7 * t - 9) ^ 2 / (256 * (1 + t) ^ 2) := by
        unfold nonConcaveDerivUtilityDeriv
        field_simp [show 1 + t ≠ 0 by positivity]
        ring
      have h1 : t * nonConcaveDerivUtilityDeriv t ≤ 81 / 256 := by
        rw [← sub_nonneg, hgap]
        positivity
      have hcut : (9 / 7 : ℝ) * nonConcaveDerivUtilityDeriv (9 / 7) = 81 / 256 := by
        norm_num [nonConcaveDerivUtilityDeriv]
      have h2 : δ * (9 / 7 : ℝ) ^ 2 ≤ δ * t ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hδ_pos.le
      have h3 : prof t ≤ prof (9 / 7) := by
        dsimp only [prof]
        nlinarith
      exact h3.trans (hx0_max ⟨by norm_num, le_rfl⟩)
  have hprof_pos : 0 < prof x0 := by
    have h1 : prof 1 ≤ prof x0 := hx0_max ⟨by norm_num, by norm_num⟩
    have hprof1 : 0 < prof 1 := by
      dsimp only [prof, nonConcaveDerivUtilityDeriv]
      norm_num at hδ_le8 ⊢
      linarith
    linarith
  have hx0_pos : 0 < x0 := lt_of_le_of_ne hx0_mem.1 fun hz => by
    rw [← hz] at hprof_pos
    simp only [prof, zero_mul, lt_self_iff_false] at hprof_pos
  let p0 : ℝ := nonConcaveDerivUtilityDeriv x0 - δ * x0
  have hp0_pos : 0 < p0 := pos_of_mul_pos_right hprof_pos hx0_pos.le
  refine ⟨p0, x0, hx0_mem.1, hx0_mem.2, fun _ => hp0_pos.le,
    ⟨fun _ => hx0_pos.le, fun _ _ => by simp only [Fin.sum_univ_one, p0, add_sub_cancel],
      fun _ => by simp only [Fin.sum_univ_one, p0, add_sub_cancel, le_refl]⟩,
    fun i p' x' _ hw' => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rcases (hw'.1 0).eq_or_lt with hz | hx'pos
  · rw [← hz, mul_zero]
    exact mul_nonneg hp0_pos.le hx0_pos.le
  · have heff := hw'.2.1 0 hx'pos
    simp only [Function.update_self, Fin.sum_univ_one] at heff
    have hglob := hx0_global (x' 0) hx'pos.le
    dsimp only [prof, p0] at hglob ⊢
    nlinarith [show p' = nonConcaveDerivUtilityDeriv (x' 0) - δ * x' 0 by linarith]

/-- **Unbounded elastic-traffic inefficiency without concave `u'`** ([OzdaglarSrikant2007], §22.2.6,
p. 585): for every `ε > 0`, there exist `δ > 0`, a single-link linear latency `l(x) = δ x`
satisfying `SmoothConvexLatencies`, a pure-strategy elastic Oligopoly Equilibrium `(p, x)`, and an
elastic social optimum `xS` for the smooth strictly increasing, strictly concave utility
`nonConcaveDerivUtility` such that `0 < S_u(xS)` and `S_u(x) < ε * S_u(xS)`. -/
theorem elasticNonConcaveDeriv_efficiency_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (_ : 0 < δ) (p x xS : Fin 1 → ℝ),
      SmoothConvexLatencies (fun (_ : Fin 1) t => δ * t) (fun (_ : Fin 1) _ => δ) ∧
      IsElasticOligopolyEquilibrium nonConcaveDerivUtilityDeriv (fun _ t => δ * t) p x ∧
      IsElasticSocialOptimum nonConcaveDerivUtility (fun _ t => δ * t) xS ∧
      0 < elasticSocialSurplus nonConcaveDerivUtility (fun _ t => δ * t) xS ∧
      elasticSocialSurplus nonConcaveDerivUtility (fun _ t => δ * t) x <
        ε * elasticSocialSurplus nonConcaveDerivUtility (fun _ t => δ * t) xS := by
  let A : ℝ := 2 / ε + 1
  let δ : ℝ := min (1 / 8) (Real.exp (-16 * A))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
  have hδ_le8 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_exp : δ ≤ Real.exp (-16 * A) := min_le_right _ _
  have hlat : SmoothConvexLatencies (fun (_ : Fin 1) t => δ * t) (fun (_ : Fin 1) _ => δ) :=
    SmoothConvexLatencies.linear fun _ => hδ_pos.le
  obtain ⟨p0, x0, hx0_nn, hx0_le, hoe⟩ := exists_elasticNonConcaveDeriv_oe hδ_pos hδ_le8
  let g : ℝ → ℝ := fun y => nonConcaveDerivUtilityDeriv y - 2 * δ * y
  have hg_cont : ContinuousOn g (Set.Icc 0 (2 / δ)) := fun t ht =>
    ((continuousAt_nonConcaveDerivUtilityDeriv ht.1).sub
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hg0 : 0 ≤ g 0 := by
    dsimp only [g, nonConcaveDerivUtilityDeriv]
    norm_num
  have hg_hi : g (2 / δ) ≤ 0 := by
    have h2δ : (0 : ℝ) ≤ 2 / δ := by positivity
    have hle : nonConcaveDerivUtilityDeriv (2 / δ) ≤ nonConcaveDerivUtilityDeriv 0 :=
      (strictAntiOn_nonConcaveDerivUtilityDeriv.antitoneOn) le_rfl h2δ h2δ
    have h0 : nonConcaveDerivUtilityDeriv 0 = 9 / 8 := by
      unfold nonConcaveDerivUtilityDeriv
      norm_num
    have hmul : 2 * δ * (2 / δ) = 4 := by
      rw [mul_assoc, mul_div_cancel₀ _ hδ_pos.ne']
      norm_num
    dsimp only [g]
    linarith
  obtain ⟨yS, hyS_mem, hyS_eq⟩ := isPreconnected_Icc.intermediate_value₂ (g := fun _ => (0 : ℝ))
    ⟨by positivity, le_rfl⟩ ⟨le_rfl, by positivity⟩ hg_cont continuousOn_const hg_hi hg0
  have hyS_kkt : nonConcaveDerivUtilityDeriv yS = δ * yS + yS * δ := by
    dsimp only [g] at hyS_eq
    linarith
  have hyS_opt : IsElasticSocialOptimum nonConcaveDerivUtility
      (fun (_ : Fin 1) t => δ * t) (fun _ => yS) :=
    isElasticSocialOptimum_of_concave_kkt nonConcaveDerivUtility_strictConcaveOn.concaveOn
      (fun _ ht => hasDerivAt_nonConcaveDerivUtility ht) hlat (fun _ => hyS_mem.1)
      (fun _ => by simpa [Fin.sum_univ_one] using hyS_kkt.le)
      (fun _ _ => by simpa [Fin.sum_univ_one] using hyS_kkt.symm)
  have hSx0_lt : elasticSocialSurplus nonConcaveDerivUtility
      (fun (_ : Fin 1) t => δ * t) (fun _ => x0) < 2 := by
    simp only [elasticSocialSurplus, Fin.sum_univ_one]
    have hu_le : nonConcaveDerivUtility x0 ≤ nonConcaveDerivUtility (9 / 7) :=
      nonConcaveDerivUtility_strictMonoOn.monotoneOn hx0_nn (by norm_num) hx0_le
    have hlog_le : Real.log (1 + 9 / 7 : ℝ) ≤ (1 + 9 / 7 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have hquad_nn : 0 ≤ δ * x0 * x0 := by positivity
    unfold nonConcaveDerivUtility at hu_le ⊢
    norm_num at hu_le hlog_le
    linarith
  have hSyS_gt : 2 / ε <
      elasticSocialSurplus nonConcaveDerivUtility
        (fun (_ : Fin 1) t => δ * t) (fun _ => yS) := by
    let yTest := Real.exp (8 * A)
    have hy : 0 < yTest := Real.exp_pos _
    have hlog : 8 * A < Real.log (1 + yTest) := by
      simpa only [yTest, Real.log_exp] using Real.log_lt_log hy (lt_one_add yTest)
    have hcost : δ * yTest * yTest ≤ 1 := by real_log [hδ_exp, yTest]
    apply lt_of_lt_of_le ?_ (hyS_opt.2 (fun _ => yTest) fun _ => hy.le)
    simp only [elasticSocialSurplus, Fin.sum_univ_one, nonConcaveDerivUtility]
    have hinv := inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 hy)
    dsimp only [A] at hlog
    linarith
  exact ⟨δ, hδ_pos, fun _ => p0, fun _ => x0, fun _ => yS, hlat, hoe, hyS_opt,
    (div_pos two_pos hε).trans hSyS_gt, hSx0_lt.trans ((div_lt_iff₀' hε).mp hSyS_gt)⟩

end ElasticNonConcaveDeriv

/-! ### 3. Parallel-serial unbounded inefficiency when `l_i(0) > 0` (§22.2.6, p. 586) -/

section ParallelSerialPosBase

/-- Serial link index type for the nonzero-base-latency parallel-serial family: `(m + 4)^2`
zero-latency links on path `0` and `1` link on path `1`. -/
abbrev SerialPosBaseLink (m : ℕ) (i : Fin 2) : Type :=
  Fin (if i = 0 then (m + 4) ^ 2 else 1)

instance (m : ℕ) (i : Fin 2) : Nonempty (SerialPosBaseLink m i) :=
  match i with
  | ⟨0, _⟩ => ⟨⟨0, pow_pos (Nat.succ_pos _) 2⟩⟩
  | ⟨1, _⟩ => ⟨⟨0, Nat.zero_lt_one⟩⟩

/-- Latency functions with positive zero-flow latency `l₁(0) = 1 - 3 / (m + 4) > 0` on path `1`
and identically zero latency on path `0` ([OzdaglarSrikant2007], §22.2.6, p. 586). -/
@[expose] noncomputable def serialPosBaseLatency (m : ℕ) (i : Fin 2)
    (_ : SerialPosBaseLink m i) (u : ℝ) : ℝ :=
  if i = 0 then 0 else (1 - 3 / ((m : ℝ) + 4)) + u / ((m : ℝ) + 4)

/-- Equilibrium link prices of the nonzero-base-latency parallel-serial family. -/
@[expose] noncomputable def serialPosBasePrice (m : ℕ) (i : Fin 2)
    (_ : SerialPosBaseLink m i) : ℝ :=
  let k : ℝ := (m : ℝ) + 4
  if i = 0 then (k - 1) / (k * (k ^ 2 + 2)) else (k ^ 2 - k + 3) / (k * (k ^ 2 + 2))

/-- Equilibrium path flows of the nonzero-base-latency parallel-serial family. -/
@[expose] noncomputable def serialPosBaseFlow (m : ℕ) (i : Fin 2) : ℝ :=
  let k : ℝ := (m : ℝ) + 4
  if i = 0 then (k - 1) / (k ^ 2 + 2) else (k ^ 2 - k + 3) / (k ^ 2 + 2)

private theorem serialPosBase_pathLatency_zero (m : ℕ) (u : ℝ) :
    serialPathLatency (serialPosBaseLatency m) 0 u = 0 := by
  simp [serialPathLatency, SerialPosBaseLink, serialPosBaseLatency]

private theorem serialPosBase_pathLatency_one (m : ℕ) (u : ℝ) :
    serialPathLatency (serialPosBaseLatency m) 1 u =
      (1 - 3 / ((m : ℝ) + 4)) + u / ((m : ℝ) + 4) := by
  simp [serialPathLatency, SerialPosBaseLink, serialPosBaseLatency]

private theorem serialPosBase_pathPrice_zero (m : ℕ) :
    serialPathPrice (serialPosBasePrice m) 0 =
      ((m : ℝ) + 4) * (((m : ℝ) + 4) - 1) / (((m : ℝ) + 4) ^ 2 + 2) := by
  have hk : ((m : ℝ) + 4) ≠ 0 := by positivity
  simp only [serialPathPrice, SerialPosBaseLink, ↓reduceIte, serialPosBasePrice,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  push_cast
  field_simp [hk]

private theorem serialPosBase_pathPrice_one (m : ℕ) :
    serialPathPrice (serialPosBasePrice m) 1 =
      (((m : ℝ) + 4) ^ 2 - ((m : ℝ) + 4) + 3) /
        (((m : ℝ) + 4) * (((m : ℝ) + 4) ^ 2 + 2)) := by
  simp [serialPathPrice, SerialPosBaseLink, serialPosBasePrice]

/-- `(serialPosBasePrice m, serialPosBaseFlow m)` is a full-demand strict oligopoly equilibrium
(`IsStrongSerialOligopolyEquilibrium`) for every `m : ℕ` despite `l₁(0) > 0`. -/
theorem serialPosBase_isStrongSerialOligopolyEquilibrium (m : ℕ) :
    IsStrongSerialOligopolyEquilibrium 1 1 (serialPosBaseLatency m)
      (serialPosBasePrice m) (serialPosBaseFlow m) := by
  set k : ℝ := (m : ℝ) + 4
  have hk4 : 4 ≤ k := by
    dsimp only [k]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hk_pos : 0 < k := by linarith
  have hk2_pos : 0 < k ^ 2 + 2 := by positivity
  refine isStrongSerialOligopolyEquilibrium_twoPath_affine (b := 1 - 3 / k) (c := k)
    (cStar := k * (k - 1) / (k ^ 2 + 2)) hk_pos (serialPosBase_pathLatency_zero m)
    (serialPosBase_pathLatency_one m)
    (fun i _ => by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        simp only [serialPosBasePrice, ↓reduceIte, one_ne_zero]
      · exact div_pos (by linarith) (mul_pos hk_pos hk2_pos)
      · exact div_pos (by nlinarith) (mul_pos hk_pos hk2_pos))
    (by
      simp only [serialPosBaseFlow, ↓reduceIte]
      exact div_nonneg (by linarith) hk2_pos.le)
    (by
      simp only [serialPosBaseFlow, one_ne_zero, ↓reduceIte]
      exact div_nonneg (by nlinarith) hk2_pos.le)
    (by
      simp only [serialPosBaseFlow, ↓reduceIte, one_ne_zero]
      field_simp [hk2_pos.ne']
      ring)
    (serialPosBase_pathPrice_zero m)
    (by
      rw [serialPosBase_pathPrice_one]
      simp only [serialPosBaseFlow, one_ne_zero, ↓reduceIte]
      field_simp [hk_pos.ne', hk2_pos.ne']
      ring)
    ((div_le_one hk2_pos).mpr (by nlinarith)) fun i _ => by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        simp only [serialPosBasePrice, serialPosBaseFlow, ↓reduceIte, one_ne_zero]
      · change k * ((k - 1) / (k * (k ^ 2 + 2))) = (k - 1) / (k ^ 2 + 2)
        field_simp [hk_pos.ne', hk2_pos.ne']
      · change k * ((k ^ 2 - k + 3) / (k * (k ^ 2 + 2))) = (k ^ 2 - k + 3) / (k ^ 2 + 2)
        field_simp [hk_pos.ne', hk2_pos.ne']

/-- **Unbounded parallel-serial strict OE inefficiency when `l_i(0) > 0`** ([OzdaglarSrikant2007],
§22.2.6, p. 586; [AcemogluOzdaglar2007JSAC]): for every `ε > 0`, there exists `m : ℕ` such that
the checked full-demand strict oligopoly equilibrium `(serialPosBasePrice m, serialPosBaseFlow m)`
(with positive zero-flow latency `l₁(0) = 1 - 3 / (m + 4) > 0`) has social surplus strictly below
`ε` times the optimal social surplus `1`. -/
theorem serialPosBase_efficiency_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ,
      0 < serialPosBaseLatency m 1 ⟨0, Nat.zero_lt_one⟩ 0 ∧
      IsStrongSerialOligopolyEquilibrium 1 1 (serialPosBaseLatency m)
        (serialPosBasePrice m) (serialPosBaseFlow m) ∧
      IsSocialOptimum 1 1 (serialPathLatency (serialPosBaseLatency m)) serialTightnessOptFlow ∧
      socialSurplus 1 (serialPathLatency (serialPosBaseLatency m)) (serialPosBaseFlow m) <
        ε * socialSurplus 1 (serialPathLatency (serialPosBaseLatency m))
          serialTightnessOptFlow := by
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / ε)
  set k : ℝ := (m : ℝ) + 4
  have hk4 : 4 ≤ k := by
    dsimp only [k]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hk_pos : 0 < k := by linarith
  have hk2_pos : 0 < k ^ 2 + 2 := by positivity
  have hbase_pos : 0 < serialPosBaseLatency m 1 ⟨0, Nat.zero_lt_one⟩ 0 := by
    simp only [serialPosBaseLatency, one_ne_zero, ↓reduceIte, zero_div, add_zero]
    rw [sub_pos, div_lt_one hk_pos]
    linarith
  obtain ⟨hopt, hopt_val⟩ := isSocialOptimum_unit_zero
    (latency := serialPathLatency (serialPosBaseLatency m)) (0 : Fin 2)
    (serialPosBase_pathLatency_zero m 1) fun i u hu => by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rw [serialPosBase_pathLatency_zero]
      · rw [serialPosBase_pathLatency_one]
        have h1 : 0 ≤ 1 - 3 / k := sub_nonneg.mpr ((div_le_one hk_pos).mpr (by linarith))
        have h2 : 0 ≤ u / k := div_nonneg hu hk_pos.le
        linarith
  have hsurp_le : socialSurplus 1 (serialPathLatency (serialPosBaseLatency m))
      (serialPosBaseFlow m) ≤ 4 / k := by
    simp only [socialSurplus, Fin.sum_univ_two, serialPosBaseFlow, ↓reduceIte, one_ne_zero,
      serialPosBase_pathLatency_zero, serialPosBase_pathLatency_one]
    change (1 - 0) * ((k - 1) / (k ^ 2 + 2)) +
      (1 - ((1 - 3 / k) + (k ^ 2 - k + 3) / (k ^ 2 + 2) / k)) *
        ((k ^ 2 - k + 3) / (k ^ 2 + 2)) ≤ 4 / k
    have hx0_le : (k - 1) / (k ^ 2 + 2) ≤ 1 / k := by
      rw [div_le_div_iff₀ hk2_pos hk_pos]
      nlinarith
    have hx1_le1 : (k ^ 2 - k + 3) / (k ^ 2 + 2) ≤ 1 := by
      rw [div_le_one hk2_pos]
      linarith
    have hx1_nn : 0 ≤ (k ^ 2 - k + 3) / (k ^ 2 + 2) := div_nonneg (by nlinarith) hk2_pos.le
    have hterm1_le : (1 - ((1 - 3 / k) + (k ^ 2 - k + 3) / (k ^ 2 + 2) / k)) *
        ((k ^ 2 - k + 3) / (k ^ 2 + 2)) ≤ 3 / k := by
      have h1 : 1 - ((1 - 3 / k) + (k ^ 2 - k + 3) / (k ^ 2 + 2) / k) ≤ 3 / k := by
        have hpos_div : 0 ≤ (k ^ 2 - k + 3) / (k ^ 2 + 2) / k := div_nonneg hx1_nn hk_pos.le
        linarith
      have h3k_nn : 0 ≤ 3 / k := by positivity
      calc (1 - ((1 - 3 / k) + (k ^ 2 - k + 3) / (k ^ 2 + 2) / k)) *
              ((k ^ 2 - k + 3) / (k ^ 2 + 2))
          ≤ (3 / k) * ((k ^ 2 - k + 3) / (k ^ 2 + 2)) := mul_le_mul_of_nonneg_right h1 hx1_nn
        _ ≤ (3 / k) * 1 := mul_le_mul_of_nonneg_left hx1_le1 h3k_nn
        _ = 3 / k := mul_one _
    have hsum_k : 1 / k + 3 / k = 4 / k := by ring
    linarith
  have hlt : 4 / k < ε := by
    rw [div_lt_iff₀ hk_pos]
    have h1 := (div_lt_iff₀ hε).mp hm
    dsimp only [k]
    nlinarith
  refine ⟨m, hbase_pos, serialPosBase_isStrongSerialOligopolyEquilibrium m, hopt, ?_⟩
  change socialSurplus 1 (serialPathLatency (serialPosBaseLatency m)) serialTightnessOptFlow = 1
    at hopt_val
  rw [hopt_val, mul_one]
  linarith

end ParallelSerialPosBase

end Cslib.GameTheory
