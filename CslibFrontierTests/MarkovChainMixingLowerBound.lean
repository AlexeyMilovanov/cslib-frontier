/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Probability.MarkovChain.MixingLowerBound
import CslibFrontier.Probability.StatisticalDistance.DistinguishingStatistic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for Bottleneck-Ratio Mixing and Distinguishing-Statistic Total-Variation Bounds

Concrete witnesses and boundary checks for `CslibFrontier.Probability.MarkovChain.MixingLowerBound`
and `CslibFrontier.Probability.StatisticalDistance.DistinguishingStatistic`:

1. **Positive 2-state lazy chain (`p = 1 / 8`)**:
   symmetric 2-state chain on `Fin 2` moving to the opposite state with probability `1 / 8` and
   holding with probability `7 / 8`. Stationary law is uniform `(1 / 2, 1 / 2)`, conductance is
   `Φ_* = 1 / 8`, Theorem 7.4 (`one_div_four_mul_conductance_le_mixingTime`) universally certifies
   `2 = 1 / (4 Φ_*) ≤ t` whenever `mixingTime ≤ t`, and exact `mixingTime = 3` (since
   `d(2) = 9 / 32 > 1 / 4` and `d(3) = 27 / 128 ≤ 1 / 4`) witnesses non-vacuity.
2. **Disconnected `Φ_* = 0` chain boundary**:
   the identity chain `1 : MarkovChain (Fin 2)` with uniform stationary law `uniformOfFintype`
   has `Φ_* = 0` and nontrivial support, so `mixingTime_eq_top_of_conductance_eq_zero` certifies
   `t_mix(1 / 4) = ⊤`.
3. **Distinguishing-statistic tightness (`r = 2`)**:
   on `Fin 3`, comparing `(1 / 2, 1 / 2, 0)` and `(0, 1 / 2, 1 / 2)` via `f(i) = i` gives
   `σ = 1 / 2`, `r = 2`, and exact equality `dist μ ν = 1 / 2 = 1 - 4 / (4 + r²)` in Proposition
   7.12* (strictly sharper than Proposition 7.9's `1 - 8 / r² = -1`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.MarkovChainMixingLowerBound

open Finset Cslib Cslib.Probability Cslib.Probability.MarkovChain
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### 1. Positive 2-state chain with transition probability `p = 1 / 8` -/

private noncomputable def bias2Chain : MarkovChain (Fin 2) where
  step x := PMF.ofFintype (fun y => ENNReal.ofReal (if x = y then 7 / 8 else 1 / 8)) (by
    fin_cases x <;> rw [Fin.sum_univ_two] <;> norm_num [← ENNReal.ofReal_add])

private noncomputable def bias2Stat : PMF (Fin 2) :=
  PMF.uniformOfFintype (Fin 2)

private theorem bias2Stat_toReal (x : Fin 2) : (bias2Stat x).toReal = 1 / 2 := by
  simp [bias2Stat, PMF.uniformOfFintype_apply]

private theorem bias2Chain_step_toReal (x y : Fin 2) :
    (bias2Chain x y).toReal = if x = y then 7 / 8 else 1 / 8 := by
  simp only [bias2Chain, PMF.ofFintype_apply]
  split_ifs <;> norm_num

private theorem bias2Chain_isStationary : bias2Chain.IsStationary bias2Stat := by
  ext y
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ y) (PMF.apply_ne_top _ y)).1 ?_
  rw [PMF.bind_apply_toReal, Fin.sum_univ_two]
  fin_cases y <;>
    simp only [bias2Stat_toReal, bias2Chain_step_toReal, Fin.isValue] <;>
    norm_num

private theorem bias2Chain_conductance : bias2Chain.conductance bias2Stat = 1 / 8 := by
  have hsupp : bias2Stat.support.Nontrivial :=
    ⟨0, by simp [bias2Stat], 1, by simp [bias2Stat], by decide⟩
  have hflow0 : bias2Chain.edgeFlow bias2Stat {0} ({0} : Finset (Fin 2))ᶜ = 1 / 16 := by
    have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
    rw [edgeFlow_eq_sum, hc0, sum_singleton, sum_singleton, bias2Stat_toReal,
      bias2Chain_step_toReal]
    norm_num
  have hflow1 : bias2Chain.edgeFlow bias2Stat {1} ({1} : Finset (Fin 2))ᶜ = 1 / 16 := by
    have hc1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
    rw [edgeFlow_eq_sum, hc1, sum_singleton, sum_singleton, bias2Stat_toReal,
      bias2Chain_step_toReal]
    norm_num
  have hle : bias2Chain.conductance bias2Stat ≤ 1 / 8 := by
    have hm := bias2Chain.conductance_mul_le bias2Stat (A := {0}) (by
      simp [bias2Stat_toReal])
    rw [hflow0, sum_singleton, bias2Stat_toReal] at hm
    linarith
  have hge : 1 / 8 ≤ bias2Chain.conductance bias2Stat := by
    rw [bias2Chain.le_conductance_iff hsupp]
    intro A hpos hhalf
    have hA_ne : A.Nonempty := by
      by_contra hemp
      simp [not_nonempty_iff_eq_empty.mp hemp] at hpos
    have hsum : ∑ x ∈ A, (bias2Stat x).toReal = (A.card : ℝ) * (1 / 2) := by
      simp [bias2Stat_toReal]
    have hcard_le : A.card ≤ 1 := by
      rw [hsum] at hhalf
      have hreal : (A.card : ℝ) ≤ ((1 : ℕ) : ℝ) := by simp only [Nat.cast_one]; linarith
      exact Nat.cast_le.mp hreal
    have hA_card : A.card = 1 := le_antisymm hcard_le (Finset.Nonempty.card_pos hA_ne)
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA_card
    fin_cases a <;> dsimp
    · rw [hflow0, sum_singleton, bias2Stat_toReal]; norm_num
    · rw [hflow1, sum_singleton, bias2Stat_toReal]; norm_num
  exact le_antisymm hle hge

private theorem bias2Chain_pow_toReal (t : ℕ) (x y : Fin 2) :
    ((bias2Chain ^ t) x y).toReal =
      if x = y then 1 / 2 + (3 / 4 : ℝ) ^ t / 2 else 1 / 2 - (3 / 4 : ℝ) ^ t / 2 := by
  induction t generalizing x y with
  | zero =>
    rw [pow_zero, MarkovChain.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp; norm_num
    · have hne : y ≠ x := Ne.symm hxy
      simp [hxy, PMF.pure_apply_of_ne x y hne]
  | succ t ih =>
    rw [MarkovChain.pow_succ_apply, PMF.bind_apply_toReal, Fin.sum_univ_two]
    fin_cases x <;> fin_cases y <;> dsimp <;>
      simp only [ih, bias2Chain_step_toReal, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      ring

private theorem bias2Chain_distToStationary (t : ℕ) :
    bias2Chain.distToStationary bias2Stat t = (3 / 4 : ℝ) ^ t / 2 := by
  have hpoint (x : Fin 2) : dist ((bias2Chain ^ t) x) bias2Stat = (3 / 4 : ℝ) ^ t / 2 := by
    rw [PMF.dist_eq, Fin.sum_univ_two]
    have hnonneg : (0 : ℝ) ≤ (3 / 4) ^ t / 2 := by positivity
    fin_cases x <;> dsimp <;>
      simp only [bias2Chain_pow_toReal, bias2Stat_toReal, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      rw [show (1 / 2 + (3 / 4 : ℝ) ^ t / 2 - 1 / 2) = (3 / 4) ^ t / 2 by ring,
        show (1 / 2 - (3 / 4 : ℝ) ^ t / 2 - 1 / 2) = -((3 / 4) ^ t / 2) by ring,
        abs_neg, abs_of_nonneg hnonneg] <;>
      ring
  refine le_antisymm
    (bias2Chain.distToStationary_le bias2Stat (fun x => (hpoint x).le) (by positivity)) ?_
  simpa only [hpoint 0] using bias2Chain.dist_le_distToStationary bias2Stat t 0

example :
    (∀ t : ℕ, bias2Chain.mixingTime bias2Stat (1 / 4) ≤ t → (2 : ℝ) ≤ t) ∧
      bias2Chain.mixingTime bias2Stat (1 / 4) = 3 := by
  have hΦ : 0 < bias2Chain.conductance bias2Stat := by
    rw [bias2Chain_conductance]
    norm_num
  have hbound : ∀ t : ℕ, bias2Chain.mixingTime bias2Stat (1 / 4) ≤ t → (2 : ℝ) ≤ t := by
    intro t ht
    have h74 := bias2Chain_isStationary.one_div_four_mul_conductance_le_mixingTime hΦ ht
    rw [bias2Chain_conductance] at h74
    linarith
  have hmix_le : bias2Chain.mixingTime bias2Stat (1 / 4) ≤ 3 := by
    apply bias2Chain.mixingTime_le_of_distToStationary_le
    rw [bias2Chain_distToStationary]
    norm_num
  have h2_gt : (1 / 4 : ℝ) < bias2Chain.distToStationary bias2Stat 2 := by
    rw [bias2Chain_distToStationary]
    norm_num
  have hnot_le2 : ¬ bias2Chain.mixingTime bias2Stat (1 / 4) ≤ ((2 : ℕ) : ℕ∞) := by
    rw [bias2Chain_isStationary.mixingTime_le_iff]
    linarith
  have hmix_eq : bias2Chain.mixingTime bias2Stat (1 / 4) = 3 := by
    obtain ⟨t, ht⟩ :=
      ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top 3) hmix_le)
    have ht3 : t ≤ 3 := ENat.natCast_le_natCast.mp (ht ▸ hmix_le)
    have hgt2 : ¬ t ≤ 2 := fun h2 =>
      hnot_le2 (ht ▸ ENat.natCast_le_natCast.mpr h2)
    have ht_eq : t = 3 := by omega
    rw [← ht, ht_eq]
    rfl
  exact ⟨hbound, hmix_eq⟩

/-! ### 2. Disconnected `Φ_* = 0` boundary witness -/

example : (1 : MarkovChain (Fin 2)).mixingTime (PMF.uniformOfFintype (Fin 2)) (1 / 4) = ⊤ := by
  let P : MarkovChain (Fin 2) := 1
  let π : PMF (Fin 2) := PMF.uniformOfFintype (Fin 2)
  have hstat : P.IsStationary π := PMF.bind_pure π
  have hsupp : π.support.Nontrivial := ⟨0, by simp [π], 1, by simp [π], by decide⟩
  have hflow0 : P.edgeFlow π {0} ({0} : Finset (Fin 2))ᶜ = 0 := by
    have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
    rw [edgeFlow_eq_sum, hc0, sum_singleton, sum_singleton, one_apply,
      PMF.pure_apply_of_ne (0 : Fin 2) 1 (by decide), ENNReal.toReal_zero, mul_zero]
  have hle0 : P.conductance π ≤ 0 := by
    have hm := P.conductance_mul_le π (A := {0}) (by simp [π])
    rw [hflow0, sum_singleton] at hm
    have hpos : (0 : ℝ) < (π 0).toReal := by simp [π]
    nlinarith [P.conductance_nonneg π]
  exact hstat.mixingTime_eq_top_of_conductance_eq_zero hsupp
    (le_antisymm hle0 (P.conductance_nonneg π)) (by norm_num)

/-! ### 3. Tightness of Proposition 7.12* at `r = 2` -/

private noncomputable def distLeft3 : PMF (Fin 3) :=
  PMF.ofFintype (fun x => match x with | 0 => (1 / 2 : ℝ≥0∞) | 1 => 1 / 2 | 2 => 0) (by
    rw [Fin.sum_univ_three]
    simpa only [one_div, add_zero] using ENNReal.add_halves (1 : ℝ≥0∞))

private noncomputable def distRight3 : PMF (Fin 3) :=
  PMF.ofFintype (fun x => match x with | 0 => (0 : ℝ≥0∞) | 1 => 1 / 2 | 2 => 1 / 2) (by
    rw [Fin.sum_univ_three]
    simpa only [one_div, zero_add] using ENNReal.add_halves (1 : ℝ≥0∞))

example :
    (1 - 4 / (4 + (2 : ℝ) ^ 2) : ℝ) ≤ dist distLeft3 distRight3 ∧
      dist distLeft3 distRight3 = 1 / 2 := by
  let f : Fin 3 → ℝ := fun x => (x : ℝ)
  have hμ0 : (distLeft3 0).toReal = 1 / 2 := by simp [distLeft3]
  have hμ1 : (distLeft3 1).toReal = 1 / 2 := by simp [distLeft3]
  have hμ2 : (distLeft3 2).toReal = 0 := by simp [distLeft3]
  have hν0 : (distRight3 0).toReal = 0 := by simp [distRight3]
  have hν1 : (distRight3 1).toReal = 1 / 2 := by simp [distRight3]
  have hν2 : (distRight3 2).toReal = 1 / 2 := by simp [distRight3]
  have hmμ : ∑ a, (distLeft3 a).toReal * f a = 1 / 2 := by
    simp [Fin.sum_univ_three, f, hμ0, hμ1, hμ2]
  have hmν : ∑ a, (distRight3 a).toReal * f a = 3 / 2 := by
    simp [Fin.sum_univ_three, f, hν0, hν1, hν2]; norm_num
  have hvar : (∑ a, (distLeft3 a).toReal * (f a - ∑ b, (distLeft3 b).toReal * f b) ^ 2 +
      ∑ a, (distRight3 a).toReal * (f a - ∑ b, (distRight3 b).toReal * f b) ^ 2) / 2 ≤
      (1 / 2 : ℝ) ^ 2 := by
    rw [hmμ, hmν, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [f, hμ0, hμ1, hμ2, hν0, hν1, hν2]
    norm_num
  have hsep : (2 : ℝ) * (1 / 2) ≤
      |(∑ a, (distLeft3 a).toReal * f a) - ∑ a, (distRight3 a).toReal * f a| := by
    rw [hmμ, hmν]; norm_num
  have h712 := PMF.one_sub_four_div_four_add_sq_le_dist distLeft3 distRight3 f
    (σ := 1 / 2) (r := 2) (by norm_num) (by norm_num) hvar hsep
  have hdist : dist distLeft3 distRight3 = 1 / 2 := by
    rw [PMF.dist_eq, Fin.sum_univ_three, hμ0, hμ1, hμ2, hν0, hν1, hν2]
    norm_num
  exact ⟨h712, hdist⟩

end CslibFrontierTests.MarkovChainMixingLowerBound
