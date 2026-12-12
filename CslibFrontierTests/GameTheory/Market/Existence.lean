/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Market.Existence
public import CslibFrontier.GameTheory.Market.GaleNikaidoDebreu
public import CslibFrontier.GameTheory.Market.GrossSubstitutes
public import CslibFrontier.GameTheory.Market.Welfare
import CslibFrontier.GameTheory.Market.ScarfInstability
import CslibFrontier.GameTheory.Market.TatonnementMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the Gale–Nikaido–Debreu lemma and competitive equilibrium existence

* Direct test of single-valued GND (`exists_excessDemand_le_zero_of_continuousOn`) on a smooth
  Walras-law excess demand field `z p = ![p 1 - p 0, p 0 - p 1]`.
* Asymmetric 2-trader, 2-good Cobb–Douglas exchange economy (`cd2x2`) proving equilibrium existence
  via `ExchangeMarket.exists_isCompetitiveEquilibrium` and verifying exact agreement with
  `Market/GrossSubstitutes.lean`'s `cobbDouglasDemand` and the normalized equilibrium price vector
  `![7 / 17, 10 / 17]`.
* Boundary/zero-endowment counterexample showing that relaxing strict positivity of endowments
  (`∀ i g, 0 < E.endowment i g`) allows markets with no competitive equilibrium at all.
* Tâtonnement regression tests verifying `gndPriceMap` fixed points and relative price-raising
  steps, `cd2x2` Arrow–Block–Hurwicz Lyapunov decay (`-3 < 0`), sphere conservation
  (`∑ p_g^2 = 2`), and convergence to the equilibrium ray `![7, 10]`, as well as Scarf's 1960
  3-good Leontief conservation laws (`∑ p_j^2 = 14`, `∏ p_j = 6`) and global non-convergence from
  `![1, 2, 3]`.
-/

public section

namespace CslibFrontierTests.GameTheory.Market.Existence

open Cslib.GameTheory.Market
open Finset Set

section GNDTests

theorem gnd_continuous_test :
    ∃ p ∈ priceSimplex (Fin 2), ∀ g, (![p 1 - p 0, p 0 - p 1] : Fin 2 → ℝ) g ≤ 0 := by
  let z : (Fin 2 → ℝ) → Fin 2 → ℝ := fun p => ![p 1 - p 0, p 0 - p 1]
  have hz_cont : ContinuousOn z (priceSimplex (Fin 2)) := by
    refine Continuous.continuousOn (continuous_pi fun g => ?_)
    fin_cases g
    · exact (continuous_apply 1).sub (continuous_apply 0)
    · exact (continuous_apply 0).sub (continuous_apply 1)
  have hz_walras : ∀ p ∈ priceSimplex (Fin 2), expenditure p (z p) ≤ 0 := by
    intro p _
    simp only [expenditure_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, z]
    nlinarith [sq_nonneg (p 0 - p 1)]
  exact exists_excessDemand_le_zero_of_continuousOn hz_cont hz_walras

end GNDTests

section CobbDouglasTest

/-- Asymmetric `2 × 2` Cobb–Douglas exchange economy matching `GrossSubstitutesTests.cobbDouglas2x2`
with endowments `![![2, 1], ![1, 2]]` and shares `![![1/2, 1/2], ![1/3, 2/3]]`. -/
noncomputable def cd2x2 : CobbDouglasExchangeMarket (Fin 2) (Fin 2) where
  endowment := ![![2, 1], ![1, 2]]
  weight := ![![1 / 2, 1 / 2], ![1 / 3, 2 / 3]]
  endowment_nonneg i g := by fin_cases i <;> fin_cases g <;> norm_num
  weight_nonneg i g := by fin_cases i <;> fin_cases g <;> norm_num
  sum_weight i := by
    fin_cases i <;>
      · simp only [Fin.sum_univ_two]
        norm_num

theorem cd2x2_exists_equilibrium_and_matches_cobbDouglasDemand :
    ∃ x : Fin 2 → Fin 2 → ℝ, ∃ p ∈ priceSimplex (Fin 2),
      cd2x2.toExchangeMarket.IsCompetitiveEquilibrium x p ∧
      p = ![7 / 17, 10 / 17] ∧
      (∀ i, x i = cobbDouglasDemand (cd2x2.weight i) p (cd2x2.toExchangeMarket.income p i)) ∧
      x 0 = ![12 / 7, 6 / 5] ∧ x 1 = ![9 / 7, 9 / 5] := by
  have hend_pos : ∀ i g : Fin 2, 0 < cd2x2.endowment i g := fun i g => by
    fin_cases i <;> fin_cases g <;> norm_num [cd2x2]
  have hw_pos : ∀ i g : Fin 2, 0 < cd2x2.weight i g := fun i g => by
    fin_cases i <;> fin_cases g <;> norm_num [cd2x2]
  obtain ⟨x, p, hp, heq⟩ := cd2x2.toExchangeMarket.exists_isCompetitiveEquilibrium
    (fun i g => by rw [cd2x2.toExchangeMarket_endowment]; exact hend_pos i g)
    (fun i => by
      rw [cd2x2.toExchangeMarket_utility]
      exact (Cslib.GameTheory.Market.continuous_cobbDouglasUtility
        (cd2x2.weight_nonneg i)).continuousOn)
    (fun i => by
      rw [cd2x2.toExchangeMarket_utility]
      exact HasConvexPreferences.of_concaveOn
        (Cslib.GameTheory.Market.concaveOn_cobbDouglasUtility
          (cd2x2.weight_nonneg i) (cd2x2.sum_weight i)))
    (fun i => by
      rw [cd2x2.toExchangeMarket_utility]
      exact Cslib.GameTheory.Market.isLocallyNonsatiated_cobbDouglasUtility
        (cd2x2.weight_nonneg i) ⟨0, hw_pos i 0⟩)
  have hp_pos : ∀ g : Fin 2, 0 < p g := cobbDouglas_eq_price_pos cd2x2 hend_pos hw_pos heq
  have hx_cd :
      ∀ i, x i = cobbDouglasDemand (cd2x2.weight i) p (cd2x2.toExchangeMarket.income p i) := by
    intro i
    have hmem : x i ∈ demandSet (cobbDouglasUtility (cd2x2.weight i)) p
        (cd2x2.toExchangeMarket.income p i) := by
      rw [← cd2x2.toExchangeMarket_utility]
      exact cd2x2.toExchangeMarket.mem_demandSet.mp (heq.2.1 i)
    rw [demandSet_cobbDouglasUtility_eq (hw_pos i) (cd2x2.sum_weight i) hp_pos
      (cd2x2.toExchangeMarket.income_nonneg hp.1 i)] at hmem
    exact mem_singleton_iff.mp hmem
  have hclear0 : x 0 0 + x 1 0 = 3 := by
    have hsum := heq.sum_eq_totalSupply_of_price_pos (hp_pos 0)
    rw [Fin.sum_univ_two, cd2x2.toExchangeMarket.totalSupply_eq_sum, Fin.sum_univ_two,
      cd2x2.toExchangeMarket_endowment] at hsum
    dsimp [cd2x2] at hsum
    norm_num at hsum
    exact hsum
  have hlin0 : 3 * (2 * p 0 + p 1) + 2 * (p 0 + 2 * p 1) = 18 * p 0 := by
    have h0 := congrFun (hx_cd 0) 0
    have h1 := congrFun (hx_cd 1) 0
    simp only [cobbDouglasDemand_apply, cd2x2.toExchangeMarket.income_eq,
      expenditure_eq_sum, Fin.sum_univ_two, cd2x2.toExchangeMarket_endowment] at h0 h1
    dsimp [cd2x2] at h0 h1
    norm_num at h0 h1
    have hp0_ne : p 0 ≠ 0 := (hp_pos 0).ne'
    have hsum_eq : (1 / 2 * (p 0 * 2 + p 1) / p 0) +
        (1 / 3 * (p 0 + p 1 * 2) / p 0) = 3 := by
      linarith
    field_simp [hp0_ne] at hsum_eq
    linarith
  have hp_eq : p = ![7 / 17, 10 / 17] := by
    have hsum_p := hp.2
    rw [Fin.sum_univ_two] at hsum_p
    ext g
    fin_cases g <;>
      · dsimp
        linarith
  have hx0_eq : x 0 = ![12 / 7, 6 / 5] := by
    ext g
    have h0 := congrFun (hx_cd 0) g
    simp only [cobbDouglasDemand_apply, cd2x2.toExchangeMarket.income_eq, expenditure_eq_sum,
      Fin.sum_univ_two, cd2x2.toExchangeMarket_endowment, hp_eq] at h0
    fin_cases g <;>
      · simp only [cd2x2, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h0 ⊢
        norm_num at h0
        exact h0
  have hx1_eq : x 1 = ![9 / 7, 9 / 5] := by
    ext g
    have h1 := congrFun (hx_cd 1) g
    simp only [cobbDouglasDemand_apply, cd2x2.toExchangeMarket.income_eq, expenditure_eq_sum,
      Fin.sum_univ_two, cd2x2.toExchangeMarket_endowment, hp_eq] at h1
    fin_cases g <;>
      · simp only [cd2x2, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h1 ⊢
        norm_num at h1
        exact h1
  exact ⟨x, p, hp, heq, hp_eq, hx_cd, hx0_eq, hx1_eq⟩

end CobbDouglasTest

section ZeroEndowmentCounterexample

/-- Exchange economy where good `1` has zero total endowment (`endowment = ![![1, 0], ![1, 0]]`),
trader `0` desires only good `0`, and trader `1` desires only good `1`. No competitive equilibrium
exists at any nonnegative price vector. -/
def zeroEndowmentMarket : ExchangeMarket (Fin 2) (Fin 2) where
  endowment := ![![1, 0], ![1, 0]]
  utility i x := if i = 0 then x 0 else x 1
  endowment_nonneg i g := by fin_cases i <;> fin_cases g <;> norm_num

theorem no_competitiveEquilibrium_zeroEndowmentMarket :
    ¬ ∃ x : Fin 2 → Fin 2 → ℝ, ∃ p : Fin 2 → ℝ,
      zeroEndowmentMarket.IsCompetitiveEquilibrium x p := by
  rintro ⟨x, p, hp, hdem, hclear, _⟩
  have hdem0 := Cslib.GameTheory.Market.mem_demandSet.mp
    (zeroEndowmentMarket.mem_demandSet.mp (hdem 0))
  have hdem1 := Cslib.GameTheory.Market.mem_demandSet.mp
    (zeroEndowmentMarket.mem_demandSet.mp (hdem 1))
  by_cases hp0 : p 0 = 0
  · let b' : Fin 2 → ℝ := fun g => if g = 0 then x 0 0 + 1 else x 0 1
    have hfeas : zeroEndowmentMarket.IsBudgetFeasible p 0 b' := by
      refine ⟨fun g => ?_, ?_⟩
      · fin_cases g
        · dsimp [b']
          linarith [hdem0.1.1 0]
        · exact hdem0.1.1 1
      · calc
          expenditure p b' = p 0 * (x 0 0 + 1) + p 1 * x 0 1 := by
              simp [expenditure_eq_sum, Fin.sum_univ_two, b']
          _ = p 0 * x 0 0 + p 1 * x 0 1 := by simp [hp0]
          _ = expenditure p (x 0) := by simp [expenditure_eq_sum, Fin.sum_univ_two]
          _ ≤ zeroEndowmentMarket.income p 0 := hdem0.1.2
    have hutil := hdem0.2 b' hfeas
    dsimp [zeroEndowmentMarket, b'] at hutil
    linarith
  · by_cases hp1 : p 1 = 0
    · let b' : Fin 2 → ℝ := fun g => if g = 1 then x 1 1 + 1 else x 1 0
      have hfeas : zeroEndowmentMarket.IsBudgetFeasible p 1 b' := by
        refine ⟨fun g => ?_, ?_⟩
        · fin_cases g
          · exact hdem1.1.1 0
          · dsimp [b']
            linarith [hdem1.1.1 1]
        · calc
            expenditure p b' = p 0 * x 1 0 + p 1 * (x 1 1 + 1) := by
                simp [expenditure_eq_sum, Fin.sum_univ_two, b']
            _ = p 0 * x 1 0 + p 1 * x 1 1 := by simp [hp1]
            _ = expenditure p (x 1) := by simp [expenditure_eq_sum, Fin.sum_univ_two]
            _ ≤ zeroEndowmentMarket.income p 1 := hdem1.1.2
      have hutil := hdem1.2 b' hfeas
      dsimp [zeroEndowmentMarket, b'] at hutil
      linarith
    · have hp0_pos : 0 < p 0 := lt_of_le_of_ne (hp 0) (Ne.symm hp0)
      have hp1_pos : 0 < p 1 := lt_of_le_of_ne (hp 1) (Ne.symm hp1)
      let b' : Fin 2 → ℝ := fun g => if g = 1 then p 0 / p 1 else 0
      have hinc1 : zeroEndowmentMarket.income p 1 = p 0 := by
        rw [zeroEndowmentMarket.income_eq, expenditure_eq_sum, Fin.sum_univ_two]
        simp [zeroEndowmentMarket]
      have hfeas : zeroEndowmentMarket.IsBudgetFeasible p 1 b' := by
        refine ⟨fun g => ?_, ?_⟩
        · fin_cases g
          · simp [b']
          · dsimp [b']
            positivity
        · rw [hinc1, expenditure_eq_sum, Fin.sum_univ_two]
          simp [b', mul_div_cancel₀ _ hp1_pos.ne']
      have hutil := hdem1.2 b' hfeas
      dsimp [zeroEndowmentMarket, b'] at hutil
      have hsupply1 : zeroEndowmentMarket.totalSupply 1 = 0 := by
        rw [zeroEndowmentMarket.totalSupply_eq_sum, Fin.sum_univ_two]
        norm_num [zeroEndowmentMarket]
      have hex1 := hclear 1
      rw [zeroEndowmentMarket.excessDemand_eq, Fin.sum_univ_two, hsupply1, sub_zero] at hex1
      have hpos : 0 < p 0 / p 1 := div_pos hp0_pos hp1_pos
      linarith [hdem0.1.1 1]

end ZeroEndowmentCounterexample

section TatonnementStabilityTests

open Filter
open scoped Topology

private lemma twoGood_walras (p : Fin 2 → ℝ) :
    expenditure p (![p 1 - p 0, p 0 - p 1] : Fin 2 → ℝ) ≤ 0 := by
  rw [expenditure_eq_sum, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (p 0 - p 1)]

private lemma twoGood_continuousOn :
    ContinuousOn (fun p : Fin 2 → ℝ => ![p 1 - p 0, p 0 - p 1]) (priceSimplex (Fin 2)) := by
  refine continuousOn_pi.2 fun g => ?_
  fin_cases g
  · exact ((continuous_apply 1).sub (continuous_apply 0)).continuousOn
  · exact ((continuous_apply 0).sub (continuous_apply 1)).continuousOn

/-- Fixed point, off-equilibrium price-raising step, relative price increase, and Brouwer
existence for `gndPriceMap` on `fun p => ![p 1 - p 0, p 0 - p 1]`. -/
private theorem twoGood_gndPriceMap_tests :
    let z : (Fin 2 → ℝ) → Fin 2 → ℝ := fun p => ![p 1 - p 0, p 0 - p 1]
    let pEq : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let pOff : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    pEq ∈ priceSimplex (Fin 2) ∧ Function.IsFixedPt (gndPriceMap z) pEq ∧
      IsWalrasianEquilibrium z pEq ∧
      ¬ Function.IsFixedPt (gndPriceMap z) pOff ∧
      gndPriceMap z pOff ∈ priceSimplex (Fin 2) ∧
      gndPriceMap z pOff 0 = 1 / 2 ∧ gndPriceMap z pOff 1 = 1 / 2 ∧
      pOff 0 / pOff 1 < gndPriceMap z pOff 0 / gndPriceMap z pOff 1 ∧
      ∃ pStar ∈ priceSimplex (Fin 2),
        Function.IsFixedPt (gndPriceMap z) pStar ∧ pStar 0 = 1 / 2 ∧ pStar 1 = 1 / 2 := by
  dsimp only
  let z : (Fin 2 → ℝ) → Fin 2 → ℝ := fun p => ![p 1 - p 0, p 0 - p 1]
  have hpEq_mem : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ priceSimplex (Fin 2) :=
    ⟨fun g => by fin_cases g <;> norm_num,
      by norm_num [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]⟩
  have hnonpos : ∀ g : Fin 2, z ![1 / 2, 1 / 2] g ≤ 0 := fun g => by
    fin_cases g <;> simp [z]
  have hfix : Function.IsFixedPt (gndPriceMap z) ![1 / 2, 1 / 2] :=
    (isFixedPt_gndPriceMap_iff (twoGood_walras _)).2 hnonpos
  have heq : IsWalrasianEquilibrium z ![1 / 2, 1 / 2] :=
    (isWalrasianEquilibrium_iff_isFixedPt_gndPriceMap
      (fun g => by fin_cases g <;> norm_num) (twoGood_walras _)).2 hfix
  have hpOff_mem : (![1 / 3, 2 / 3] : Fin 2 → ℝ) ∈ priceSimplex (Fin 2) :=
    ⟨fun g => by fin_cases g <;> norm_num,
      by norm_num [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]⟩
  have hnot : ¬ Function.IsFixedPt (gndPriceMap z) ![1 / 3, 2 / 3] := fun h => by
    have hle := (isFixedPt_gndPriceMap_iff (twoGood_walras _)).1 h 0
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    norm_num at hle
  have hsum_max : (∑ k : Fin 2, max (z ![1 / 3, 2 / 3] k) 0) = 1 / 3 := by
    rw [Fin.sum_univ_two]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hg0 : gndPriceMap z ![1 / 3, 2 / 3] 0 = 1 / 2 := by
    rw [gndPriceMap_apply, hsum_max]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hg1 : gndPriceMap z ![1 / 3, 2 / 3] 1 = 1 / 2 := by
    rw [gndPriceMap_apply, hsum_max]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hpOff1 : (0 : ℝ) < (![1 / 3, 2 / 3] : Fin 2 → ℝ) 1 := by
    simp only [Matrix.cons_val_one]
    norm_num
  have hz1 : z ![1 / 3, 2 / 3] 1 ≤ 0 := by
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hz0 : 0 < z ![1 / 3, 2 / 3] 0 := by
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hlt_ratio := lt_gndPriceMap_div (z := z) (p := ![1 / 3, 2 / 3]) hpOff1 hz1 hz0
  obtain ⟨pStar, hpStar, hfixStar⟩ := exists_isFixedPt_gndPriceMap twoGood_continuousOn
  have hleStar := (isFixedPt_gndPriceMap_iff (twoGood_walras pStar)).1 hfixStar
  have h0 : z pStar 0 ≤ 0 := hleStar 0
  have h1 : z pStar 1 ≤ 0 := hleStar 1
  simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hsumStar : pStar 0 + pStar 1 = 1 := by simpa only [Fin.sum_univ_two] using hpStar.2
  exact ⟨hpEq_mem, hfix, heq, hnot, gndPriceMap_mapsTo z hpOff_mem, hg0, hg1, hlt_ratio,
    pStar, hpStar, hfixStar, by linarith, by linarith⟩

private lemma cd2x2_pHat_eq : IsWalrasianEquilibrium cd2x2.excessDemandFn ![7, 10] := by
  refine ⟨fun g => by fin_cases g <;> dsimp only <;> norm_num, fun g => ?_⟩
  rw [cd2x2.excessDemandFn_eq, ExchangeMarket.totalSupply_eq_sum]
  fin_cases g <;> dsimp only <;> rw [Fin.sum_univ_two, Fin.sum_univ_two] <;>
    simp only [cd2x2, CobbDouglasExchangeMarket.toExchangeMarket_endowment,
      expenditure_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue] <;> norm_num

private lemma cd2x2_p0_excessDemand : cd2x2.excessDemandFn ![1, 1] = ![-1 / 2, 1 / 2] := by
  funext g
  rw [cd2x2.excessDemandFn_eq, ExchangeMarket.totalSupply_eq_sum]
  fin_cases g <;> dsimp only <;> rw [Fin.sum_univ_two, Fin.sum_univ_two] <;>
    simp only [cd2x2, CobbDouglasExchangeMarket.toExchangeMarket_endowment,
      expenditure_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue] <;> norm_num

/-- End-to-end Cobb–Douglas regression test on `cd2x2`: starting from `![1, 1]` under unit
adjustment speed, the unique trajectory conserves `‖p(t)‖² = 2`, has Arrow–Block–Hurwicz
Lyapunov derivative `-3 < 0` at `t = 0` relative to `![7, 10]`, and converges to a positive
multiple of `![7, 10]`. -/
private theorem cd2x2_tatonnement_lyapunov_and_convergence :
    ∃ p : ℝ → Fin 2 → ℝ, p 0 = ![1, 1] ∧
      IsContinuousTatonnementOn cd2x2.excessDemandFn (fun _ z => z) (Set.Ici 0) p ∧
      (∀ t ≥ 0, ∑ g : Fin 2, p t g ^ 2 = 2) ∧
      HasDerivAt (fun τ => ∑ g : Fin 2, (p τ g - (![7, 10] : Fin 2 → ℝ) g) ^ 2) (-3) 0 ∧
      ∃ r : ℝ, 0 < r ∧ Tendsto p atTop (𝓝 (r • (![7, 10] : Fin 2 → ℝ))) := by
  have hend : ∀ i g : Fin 2, 0 < cd2x2.endowment i g := fun i g => by
    fin_cases i <;> fin_cases g <;> norm_num [cd2x2]
  have hw : ∀ i g : Fin 2, 0 < cd2x2.weight i g := fun i g => by
    fin_cases i <;> fin_cases g <;> norm_num [cd2x2]
  have hp0 : (![1, 1] : Fin 2 → ℝ) ∈ posOrthant (Fin 2) := fun g => by
    fin_cases g <;> norm_num
  obtain ⟨pHat, _, huniq_eq, htraj⟩ := cd2x2.existsUnique_tatonnement_and_tendsto hend hw
  obtain ⟨p, hp_at0, hode1, hp_pos, _, c, hc, hlim⟩ :=
    htraj (α := fun _ => 1) (fun _ => one_pos) hp0
  have hode : IsContinuousTatonnementOn cd2x2.excessDemandFn (fun _ z => z) (Set.Ici 0) p :=
    fun t ht g => by simpa only [one_mul] using hode1 t ht g
  have hsum_sq : ∀ t ≥ 0, ∑ g : Fin 2, p t g ^ 2 = 2 := fun t ht => by
    have hcon := sum_sq_eq_of_isContinuousTatonnementOn
      cd2x2.satisfiesWalrasLaw_excessDemandFn hode hp_pos ht
    have h0 : ∑ g : Fin 2, p 0 g ^ 2 = 2 := by
      rw [hp_at0, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    exact hcon.trans h0
  have hderiv :
      HasDerivAt (fun τ => ∑ g : Fin 2, (p τ g - (![7, 10] : Fin 2 → ℝ) g) ^ 2) (-3) 0 := by
    have hd := hasDerivAt_sum_sq_sub_of_isContinuousTatonnementOn hode
      cd2x2.satisfiesWalrasLaw_excessDemandFn (mem_Ici.2 le_rfl) (hp_pos 0 le_rfl)
      (pHat := ![7, 10])
    have hval : -2 * expenditure (![7, 10] : Fin 2 → ℝ) (cd2x2.excessDemandFn (p 0)) = -3 := by
      rw [hp_at0, cd2x2_p0_excessDemand, expenditure_eq_sum, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rwa [hval] at hd
  obtain ⟨k, hk, hsmul⟩ := huniq_eq ![7, 10] cd2x2_pHat_eq
  refine ⟨p, hp_at0, hode, hsum_sq, hderiv, c * k⁻¹, mul_pos hc (inv_pos.2 hk), ?_⟩
  have hck : c * k⁻¹ * k = c := by rw [mul_assoc, inv_mul_cancel₀ hk.ne', mul_one]
  rw [hsmul, smul_smul, hck]
  exact hlim

private theorem cobbDouglas_nonneg_continuous_and_hp0_tendsto :
    Continuous (cobbDouglasUtility (![0, 1] : Fin 2 → ℝ)) ∧
      ConcaveOn ℝ {b : Fin 2 → ℝ | ∀ g, 0 ≤ b g} (cobbDouglasUtility (![0, 1] : Fin 2 → ℝ)) ∧
      IsLocallyNonsatiated (cobbDouglasUtility (![0, 1] : Fin 2 → ℝ)) ∧
      ∀ p : ℝ → Fin 2 → ℝ, p 0 = ![1, 1] →
        IsContinuousTatonnementOn cd2x2.excessDemandFn (fun _ z => (1 : ℝ) * z) (Set.Ici 0) p →
        ∃ c : ℝ, 0 < c ∧ Tendsto p atTop (𝓝 (c • (![7, 10] : Fin 2 → ℝ))) := by
  refine ⟨continuous_cobbDouglasUtility fun g => by fin_cases g <;> norm_num,
    concaveOn_cobbDouglasUtility (fun g => by fin_cases g <;> norm_num)
      (by rw [Fin.sum_univ_two]; norm_num),
    isLocallyNonsatiated_cobbDouglasUtility (fun g => by fin_cases g <;> norm_num) ⟨1, by norm_num⟩,
    fun p hp0 hode => ?_⟩
  have hend : ∀ i g : Fin 2, 0 < cd2x2.endowment i g := fun i g => by
    fin_cases i <;> fin_cases g <;> norm_num [cd2x2]
  have hw : ∀ i g : Fin 2, 0 < cd2x2.weight i g := fun i g => by
    fin_cases i <;> fin_cases g <;> norm_num [cd2x2]
  have hp0_orth : p 0 ∈ posOrthant (Fin 2) := fun g => by
    rw [hp0]
    fin_cases g <;> norm_num
  have hGS : IsGrossSubstitutes cd2x2.excessDemandFn :=
    cd2x2.isGrossSubstitutes_excessDemandFn fun g j _ => ⟨0, hw 0 g, hend 0 j⟩
  exact exists_tendsto_smul_of_isGrossSubstitutes cd2x2.locallyLipschitzOn_excessDemandFn
    cd2x2.isHomogeneousDegZero_excessDemandFn cd2x2.satisfiesWalrasLaw_excessDemandFn hGS
    cd2x2_pHat_eq (α := fun _ => 1) (fun _ => one_pos) hode hp0_orth

/-- Equilibrium ray check: `![2, 2, 2]` is a Walrasian equilibrium and a constant tâtonnement
solution in Scarf's economy. -/
private theorem scarf_equilibrium_ray :
    IsWalrasianEquilibrium scarfExcessDemand ![2, 2, 2] ∧
      IsContinuousTatonnementOn scarfExcessDemand (fun _ z => z) Set.univ
        (fun _ => ![2, 2, 2]) := by
  have heq : IsWalrasianEquilibrium scarfExcessDemand ![2, 2, 2] :=
    isWalrasianEquilibrium_scarfExcessDemand_iff.2
      ⟨fun j => by fin_cases j <;> norm_num, by simp, by simp⟩
  have hode1 := (isWalrasianEquilibrium_iff_const_isContinuousTatonnementOn
    satisfiesWalrasLaw_scarfExcessDemand (fun _ : Fin 3 => one_pos) heq.1).1 heq
  exact ⟨heq, fun t ht g => by simpa only [one_mul] using hode1 t ht g⟩

/-- At `p₀ = ![1, 2, 3]`, Scarf's `LeontiefExchangeMarket` produces the exact excess demand
`![1 / 12, -4 / 15, 3 / 20]` and satisfies both conservation laws and global non-convergence. -/
private theorem scarf_nonconvergence_from_123 :
    let p₀ : Fin 3 → ℝ := ![1, 2, 3]
    ¬ IsWalrasianEquilibrium scarfExcessDemand p₀ ∧
      (∀ x : Fin 3 → Fin 3 → ℝ,
        (∀ i, x i ∈ scarfMarket.toExchangeMarket.demandSet p₀ i) →
        scarfMarket.toExchangeMarket.excessDemand x = ![1 / 12, -4 / 15, 3 / 20]) ∧
      ∃ p : ℝ → Fin 3 → ℝ, p 0 = p₀ ∧
        IsContinuousTatonnementOn scarfExcessDemand (fun _ z => z) (Set.Ici 0) p ∧
        (∀ t ≥ 0, ∑ j : Fin 3, p t j ^ 2 = 14) ∧
        (∀ t ≥ 0, ∏ j : Fin 3, p t j = 6) ∧
        ∀ pStar, ¬ Tendsto p atTop (𝓝 pStar) := by
  dsimp only
  have hp₀ : (![1, 2, 3] : Fin 3 → ℝ) ∈ posOrthant (Fin 3) := fun j => by
    fin_cases j <;> norm_num
  have hnot_eq : ¬ IsWalrasianEquilibrium scarfExcessDemand ![1, 2, 3] := fun heq => by
    have h01 := (isWalrasianEquilibrium_scarfExcessDemand_iff.1 heq).2.1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    norm_num at h01
  have hv0 : (![1, 2, 3] : Fin 3 → ℝ) 0 = 1 := by simp
  have hv1 : (![1, 2, 3] : Fin 3 → ℝ) 1 = 2 := by simp
  have hv2 : (![1, 2, 3] : Fin 3 → ℝ) 2 = 3 := by simp
  have hdem_eq : ∀ x : Fin 3 → Fin 3 → ℝ,
      (∀ i, x i ∈ scarfMarket.toExchangeMarket.demandSet ![1, 2, 3] i) →
      scarfMarket.toExchangeMarket.excessDemand x = ![1 / 12, -4 / 15, 3 / 20] := by
    intro x hx
    rw [scarfMarket_excessDemand_eq hp₀ hx]
    funext j
    fin_cases j
    · change scarfExcessDemand ![1, 2, 3] 0 = (![1 / 12, -4 / 15, 3 / 20] : Fin 3 → ℝ) 0
      have ha : (0 : Fin 3) + 1 = 1 := by decide
      have hs : (0 : Fin 3) - 1 = 2 := by decide
      rw [scarfExcessDemand_apply, ha, hs, hv0, hv1, hv2]
      have hr : (![1 / 12, -4 / 15, 3 / 20] : Fin 3 → ℝ) 0 = 1 / 12 := by simp
      rw [hr]
      norm_num
    · change scarfExcessDemand ![1, 2, 3] 1 = (![1 / 12, -4 / 15, 3 / 20] : Fin 3 → ℝ) 1
      have ha : (1 : Fin 3) + 1 = 2 := by decide
      have hs : (1 : Fin 3) - 1 = 0 := by decide
      rw [scarfExcessDemand_apply, ha, hs, hv0, hv1, hv2]
      have hr : (![1 / 12, -4 / 15, 3 / 20] : Fin 3 → ℝ) 1 = -4 / 15 := by simp
      rw [hr]
      norm_num
    · change scarfExcessDemand ![1, 2, 3] 2 = (![1 / 12, -4 / 15, 3 / 20] : Fin 3 → ℝ) 2
      have ha : (2 : Fin 3) + 1 = 0 := by decide
      have hs : (2 : Fin 3) - 1 = 1 := by decide
      rw [scarfExcessDemand_apply, ha, hs, hv0, hv1, hv2]
      have hr : (![1 / 12, -4 / 15, 3 / 20] : Fin 3 → ℝ) 2 = 3 / 20 := by simp
      rw [hr]
      norm_num
  have hne : ¬ ((![1, 2, 3] : Fin 3 → ℝ) 0 = (![1, 2, 3] : Fin 3 → ℝ) 1 ∧
      (![1, 2, 3] : Fin 3 → ℝ) 1 = (![1, 2, 3] : Fin 3 → ℝ) 2) := by
    rw [hv0, hv1, hv2]
    norm_num
  obtain ⟨p, hp0, hode, _, hsum, hprod, hnot_lim⟩ :=
    exists_scarf_tatonnement_not_tendsto hp₀ hne
  have hsum14 : ∀ t ≥ 0, ∑ j : Fin 3, p t j ^ 2 = 14 := fun t ht => by
    have h := hsum t ht
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hv0, hv1, hv2] at h
    norm_num at h
    rwa [Fin.sum_univ_three]
  have hprod6 : ∀ t ≥ 0, ∏ j : Fin 3, p t j = 6 := fun t ht => by
    have h := hprod t ht
    rw [Fin.prod_univ_three, Fin.prod_univ_three, hv0, hv1, hv2] at h
    norm_num at h
    rwa [Fin.prod_univ_three]
  exact ⟨hnot_eq, hdem_eq, p, hp0, hode, hsum14, hprod6, hnot_lim⟩

end TatonnementStabilityTests

end CslibFrontierTests.GameTheory.Market.Existence
