/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.LoadBalancing.BallsIntoBins
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.GameTheory.LoadBalancing.MixedPoA
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General `(n, m)` balls-into-bins expected maximum occupancy

This module formalizes the full two-sided general `(n, m)` balls-into-bins expected maximum
occupancy theorem ([Vocking2007], §20.4.1, Proposition 20.11, p. 530): when `n ≥ 1` balls are
placed independently and uniformly at random into `m ≥ 2` bins, the expected maximum occupancy is
`Θ(log m / log (1 + (m / n) * log m))` (and equals `n` when `m = 1`).

## Proof overview

We model `n` unit balls in `m` bins directly via `unitBallsGame n m` and `uniformBallsProfile n m`
(defined in and re-exported from `CslibFrontier.GameTheory.LoadBalancing.BallsIntoBins`), so
`expectedMaxOccupancy n m` coincides definitionally with
`(unitBallsGame n m).expectedMakespan (uniformBallsProfile n m)` and agrees with
`(unitIdenticalGame m).expectedMakespan (uniformMixedProfile m)` at `n = m`.

1. **Upper bound** (`expectedMaxOccupancy_le`): setting
   `T = 6 * log m / log (1 + (m / n) * log m)` and applying the weighted Chernoff tail
   `LoadBalancingGame.prob_subset_load_ge_le_one_div_pow` to each bin at thresholds `(r + 1) * T`
   gives `Pr[L_j ≥ (r + 1) * T] ≤ 1 / m ^ (2 * (r + 1))` via the universal inequality
   `√(1 + x) * log (1 + x) ≤ 2 * x < (6 / e) * x` for all `x > 0`. Union-bounding over `m ≥ 2`
   bins and summing the resulting `(1 / 2) ^ (r + 1)` geometric tail
   (`LoadBalancingGame.sum_mul_le_two_mul_of_coord_tail`) yields
   `expectedMaxOccupancy n m ≤ 2 * T = 12 * log m / log (1 + (m / n) * log m)` for every `n ≥ 1`
   and `m ≥ 2`.
2. **Lower bound** (`expectedMaxOccupancy_ge`): writing `x = (m / n) * log m` and
   `L = log m / log (1 + x)`:
   * for `x ≤ 256`, concavity of `log` on `[1, 257]` gives `(1 / 47) * L ≤ n / m ≤ E[max L_j]`;
   * for `L ≤ 16`, the trivial lower bound `1 ≤ E[max L_j]` gives `(1 / 16) * L ≤ E[max L_j]`;
   * for `x > 256` and `L > 16`, taking `d = ⌊L / 8⌋₊` gives `2 * n ≤ d * m`, `2 * d ≤ n`, and
     `m * Pr[L_j = d] ≥ 1`, so `ballsIntoBins_tail_ge_half_of_one_le` yields
     `E[max L_j] ≥ d / 2 ≥ (1 / 32) * L`.

## Main definitions

* `Cslib.GameTheory.LoadBalancingGame.unitBallsGame`: `n` unit-weight jobs on `m` identical
  machines.
* `Cslib.GameTheory.LoadBalancingGame.uniformBallsProfile`: the uniform mixed strategy `1 / m` for
  `n` jobs on `m` machines.
* `Cslib.GameTheory.LoadBalancingGame.expectedMaxOccupancy`: expected maximum bin occupancy when
  `n` balls are thrown independently and uniformly into `m` bins.

## Main results

* `Cslib.GameTheory.LoadBalancingGame.expectedMaxOccupancy_one`: exact occupancy `n` for `m = 1`.
* `Cslib.GameTheory.LoadBalancingGame.expectedMaxOccupancy_le` ([Vocking2007], §20.4.1,
  Proposition 20.11, p. 530): uniform upper bound `≤ 12 * log m / log (1 + (m / n) * log m)` for
  all `n ≥ 1` and `m ≥ 2`.
* `Cslib.GameTheory.LoadBalancingGame.expectedMaxOccupancy_ge` ([Vocking2007], §20.4.1,
  Proposition 20.11, p. 530): uniform lower bound `≥ (1 / 47) * log m / log (1 + (m / n) * log m)`
  for all `n ≥ 1` and `m ≥ 2`.

## References

* [Vocking2007], §20.4.1, Proposition 20.11, p. 530.
-/

public section

namespace Cslib.GameTheory.LoadBalancingGame

open Finset

/-- The expected maximum occupancy when `n` balls are placed independently and uniformly at random
into `m` bins ([Vocking2007], §20.4.1, Proposition 20.11, p. 530). -/
noncomputable def expectedMaxOccupancy (n m : ℕ) [NeZero m] : ℝ :=
  (unitBallsGame n m).expectedMakespan (uniformBallsProfile n m)

theorem expectedMaxOccupancy_def (n m : ℕ) [NeZero m] :
    expectedMaxOccupancy n m = (unitBallsGame n m).expectedMakespan (uniformBallsProfile n m) := by
  rw [expectedMaxOccupancy]

/-- Explicit balls-into-bins sum formula for `expectedMaxOccupancy n m`. -/
theorem expectedMaxOccupancy_eq_sum (n m : ℕ) [NeZero m] :
    expectedMaxOccupancy n m =
      ∑ A : Fin n → Fin m,
        (1 / (m : ℝ)) ^ n *
          (univ.sup' univ_nonempty fun j : Fin m =>
            (#(univ.filter fun i : Fin n => A i = j) : ℝ)) := by
  rw [expectedMaxOccupancy, expectedMakespan]
  refine sum_congr rfl fun A _ => ?_
  rw [productWeight_uniformBallsProfile]
  congr 1
  rw [makespan, UnrelatedLoadBalancingGame.makespan_def]
  congr 1
  funext j
  exact load_unitBallsGame_eq_card n m A j

/-- For `n = m`, `expectedMaxOccupancy m m` coincides with the uniform mixed equilibrium makespan
of `unitIdenticalGame m`. -/
theorem expectedMaxOccupancy_self (m : ℕ) [NeZero m] :
    expectedMaxOccupancy m m = (unitIdenticalGame m).expectedMakespan (uniformMixedProfile m) := by
  rfl

/-- Exact expected maximum occupancy for a single bin (`m = 1`): all `n` balls land in bin `0`. -/
theorem expectedMaxOccupancy_one (n : ℕ) : expectedMaxOccupancy n 1 = (n : ℝ) := by
  rw [expectedMaxOccupancy_eq_sum]
  have hterm : ∀ A : Fin n → Fin 1,
      (1 / (1 : ℝ)) ^ n *
          (univ.sup' univ_nonempty fun j : Fin 1 =>
            (#(univ.filter fun i : Fin n => A i = j) : ℝ)) = (n : ℝ) := fun A => by
    have hfilt (j : Fin 1) : (univ.filter fun i : Fin n => A i = j) = univ :=
      filter_eq_self.mpr fun i _ => Subsingleton.elim (A i) j
    have hsup : (univ.sup' univ_nonempty fun j : Fin 1 =>
        (#(univ.filter fun i : Fin n => A i = j) : ℝ)) = (n : ℝ) := by
      refine le_antisymm (sup'_le _ _ fun j _ => by rw [hfilt j, card_univ, Fintype.card_fin]) ?_
      calc (n : ℝ) = (#(univ.filter fun i : Fin n => A i = 0) : ℝ) := by
            rw [hfilt 0, card_univ, Fintype.card_fin]
        _ ≤ _ := le_sup' (fun j : Fin 1 => (#(univ.filter fun i : Fin n => A i = j) : ℝ))
            (mem_univ 0)
    rw [hsup]
    simp
  simp only [Nat.cast_one, hterm, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, one_pow,
    nsmul_eq_mul, one_mul]

/-- Pigeonhole lower bound: for any `n` balls and `m ≥ 1` bins, `n / m ≤ expectedMaxOccupancy n m`.
-/
theorem div_le_expectedMaxOccupancy (n m : ℕ) [NeZero m] :
    (n : ℝ) / (m : ℝ) ≤ expectedMaxOccupancy n m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  refine (unitBallsGame n m).le_expectedMakespan_of_forall
    (isMixedStrategy_uniformBallsProfile n m) fun A => ?_
  have hvol := (unitBallsGame n m).sum_weight_le_sum_speed_mul_makespan A
  simp only [unitBallsGame_weight, unitBallsGame_speed, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hvol
  exact (div_le_iff₀ hm_pos).mpr (by linarith)

/-- For `n ≥ 1` balls and `m ≥ 1` bins, every assignment has maximum occupancy at least `1`. -/
theorem one_le_expectedMaxOccupancy {n m : ℕ} [NeZero m] (hn : 1 ≤ n) :
    1 ≤ expectedMaxOccupancy n m :=
  (unitBallsGame n m).le_expectedMakespan_of_forall
    (isMixedStrategy_uniformBallsProfile n m) fun A => by
      simpa only [unitBallsGame_weight, unitBallsGame_speed, div_one] using
        (unitBallsGame n m).weight_div_speed_le_makespan A ⟨0, hn⟩

section UpperBound

/-- Key universal inequality behind the general balls-into-bins upper bound: for every `x > 0`,
`√(1 + x) * log (1 + x) ≤ 2 * x`, and hence
`(1 / 2) * log (1 + x) ≤ log ((6 / e) * x / log (1 + x))`. -/
private theorem half_log_one_add_le_log_ratio {x : ℝ} (hx : 0 < x) :
    Real.log (1 + x) / 2 ≤ Real.log ((6 / Real.exp 1) * x / Real.log (1 + x)) := by
  have h1x_pos : 0 < 1 + x := by linarith
  have hlog_pos : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  set u : ℝ := √(1 + x)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr h1x_pos
  have hu_sq : u * u = 1 + x := Real.mul_self_sqrt h1x_pos.le
  have hu_ge1 : 1 ≤ u := Real.one_le_sqrt.mpr (by linarith)
  -- `log (1 + x) = 2 * log u ≤ 2 * (u - 1)`, so `u * log (1 + x) ≤ 2 * (u^2 - 1) = 2 * x`.
  have hlog_u : Real.log (1 + x) = 2 * Real.log u := by real_log [u]
  have hlog_le : Real.log (1 + x) ≤ 2 * (u - 1) := by
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hu_mul_le : u * Real.log (1 + x) ≤ 2 * x := by
    have h1 : u * Real.log (1 + x) ≤ u * (2 * (u - 1)) :=
      mul_le_mul_of_nonneg_left hlog_le hu_pos.le
    have h2 : u * (2 * (u - 1)) ≤ 2 * (u * u - 1) := by nlinarith
    linarith
  have he_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have h2_le_6e : (2 : ℝ) ≤ 6 / Real.exp 1 := (le_div_iff₀ (Real.exp_pos 1)).mpr (by linarith)
  have hu_le_ratio : u ≤ (6 / Real.exp 1) * x / Real.log (1 + x) :=
    (le_div_iff₀ hlog_pos).mpr (hu_mul_le.trans (by nlinarith))
  real_log [u, hu_le_ratio]

/-- **General `(n, m)` balls-into-bins expected maximum occupancy upper bound** ([Vocking2007],
§20.4.1, Proposition 20.11, p. 530): for all `n ≥ 1` balls thrown independently and uniformly into
`m ≥ 2` bins,
`expectedMaxOccupancy n m ≤ 12 * (log m / log (1 + (m / n) * log m))`. -/
theorem expectedMaxOccupancy_le {n m : ℕ} [NeZero m] (hn : 1 ≤ n) (hm : 2 ≤ m) :
    expectedMaxOccupancy n m ≤
      12 * (Real.log (m : ℝ) / Real.log (1 + (m : ℝ) / (n : ℝ) * Real.log (m : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by cast_linarith only [hm])
  set μ : ℝ := (n : ℝ) / (m : ℝ)
  have hμ_pos : 0 < μ := div_pos hn_pos hm_pos
  set x : ℝ := (m : ℝ) / (n : ℝ) * Real.log (m : ℝ)
  have hx_pos : 0 < x := by positivity
  have hlogx_pos : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  set T : ℝ := 6 * (Real.log (m : ℝ) / Real.log (1 + x))
  have hT_pos : 0 < T := by positivity
  -- Verify `μ ≤ T`, since `log (1 + x) ≤ x = log m / μ` implies `μ ≤ log m / log (1 + x)`.
  have hlog_le_x : Real.log (1 + x) ≤ x := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]
  have hμ_le_T : μ ≤ T := by
    have hμ_le_L : μ ≤ Real.log (m : ℝ) / Real.log (1 + x) := by
      rw [le_div_iff₀ hlogx_pos]
      calc μ * Real.log (1 + x) ≤ μ * x := mul_le_mul_of_nonneg_left hlog_le_x hμ_pos.le
        _ = Real.log (m : ℝ) := by
            simp only [μ, x]
            field_simp [hm_pos.ne', hn_pos.ne']
    linarith
  -- Step 1: Single-bin Chernoff tail at `t_r = (r + 1) * T` is at most `1 / m ^ (2 * (r + 1))`.
  have htail_j : ∀ (r : ℕ) (j : Fin m),
      (∑ A : Fin n → Fin m,
          if ((r + 1 : ℕ) : ℝ) * T ≤ (unitBallsGame n m).load A j then
            productWeight (uniformBallsProfile n m) A else 0) ≤
        1 / (m : ℝ) ^ (2 * (r + 1)) := by
    intro r j
    set tr : ℝ := ((r + 1 : ℕ) : ℝ) * T
    have hr1_ge1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    have htr_ge_T : T ≤ tr := le_mul_of_one_le_left hT_pos.le hr1_ge1
    have htr_ge_μ : μ ≤ tr := hμ_le_T.trans htr_ge_T
    have hmean : ∑ i : Fin n, uniformBallsProfile n m i j *
        ((unitBallsGame n m).weight i / (unitBallsGame n m).speed j) ≤ μ := by
      simp only [uniformBallsProfile_apply, unitBallsGame_weight, unitBallsGame_speed, div_one,
        mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, μ]
      field_simp [hm_pos.ne']
      rfl
    -- Bound the Chernoff exponent from below by `(r + 1) * (2 * log m)`.
    have hT_div_eμ : T / (Real.exp 1 * μ) = (6 / Real.exp 1) * x / Real.log (1 + x) := by
      simp only [T, μ, x]
      field_simp [hm_pos.ne', hn_pos.ne', hlogx_pos.ne', (Real.exp_pos 1).ne']
    have hlog_tr_ge : Real.log (1 + x) / 2 ≤ Real.log (tr / μ) - 1 := by
      real_log [hT_div_eμ, htr_ge_T, half_log_one_add_le_log_ratio hx_pos]
    refine (unitBallsGame n m).prob_subset_load_ge_le_one_div_pow
      (isMixedStrategy_uniformBallsProfile n m) j univ (2 * (r + 1)) (z := 1) (μ := μ) (t := tr)
      zero_lt_one hμ_pos htr_ge_μ
      (fun _ _ _ => by simp only [unitBallsGame_weight, unitBallsGame_speed, div_one, le_rfl])
      hmean hm_pos ?_
    calc ((2 * (r + 1) : ℕ) : ℝ) * Real.log (m : ℝ)
        ≤ ((r + 1 : ℕ) : ℝ) * (3 * Real.log (m : ℝ)) := by cast_nlinarith
      _ = tr * (Real.log (1 + x) / 2) := by
          simp only [tr, T]
          field_simp [hlogx_pos.ne']
          ring
      _ ≤ tr * (Real.log (tr / μ) - 1) := mul_le_mul_of_nonneg_left hlog_tr_ge (by positivity)
      _ ≤ (tr * Real.log (tr / μ) - tr + μ) / 1 := by
          rw [div_one]
          linarith
  -- Steps 2–3: union bound over bins and layer cake give `expectedMaxOccupancy n m ≤ 2 * T`.
  calc expectedMaxOccupancy n m
      = ∑ A : Fin n → Fin m,
          productWeight (uniformBallsProfile n m) A * (unitBallsGame n m).makespan A := rfl
    _ ≤ 2 * T := by
        refine sum_mul_le_two_mul_of_coord_tail (f := (unitBallsGame n m).load)
          (fun A => by
            rw [productWeight_uniformBallsProfile]
            positivity)
          (sum_productWeight fun i => (isMixedStrategy_uniformBallsProfile n m i).sum_eq_one)
          (by simpa using hm) (fun A => ?_) hT_pos
          (by simpa only [Fintype.card_fin] using htail_j)
        obtain ⟨j, hj⟩ := (unitBallsGame n m).exists_load_eq_makespan A
        exact ⟨j, hj.ge⟩
    _ = 12 * (Real.log (m : ℝ) / Real.log (1 + x)) := by
        simp only [T]
        ring

end UpperBound

section LowerBound

/-- Concavity lower bound on `[0, 256]`: for `0 < x ≤ 256`, `(1 / 47) * x ≤ log (1 + x)`. -/
private theorem inv_47_mul_le_log_one_add {x : ℝ} (hx : 0 < x) (hx256 : x ≤ 256) :
    (1 / 47 : ℝ) * x ≤ Real.log (1 + x) := by
  have ht_nn : 0 ≤ x / 256 := by positivity
  have ht_le1 : x / 256 ≤ 1 := (div_le_one (by norm_num)).mpr hx256
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 257))
    (sub_nonneg.mpr ht_le1) ht_nn (sub_add_cancel 1 (x / 256))
  have hcomb : (1 - x / 256) * 1 + (x / 256) * 257 = 1 + x := by ring
  simp only [smul_eq_mul, hcomb, Real.log_one, mul_zero, zero_add] at hconc
  have hlog257 : (256 / 47 : ℝ) ≤ Real.log 257 := by
    real_log [show (256 : ℝ) ≤ 257 by norm_num, Real.log_two_gt_d9]
  calc (1 / 47 : ℝ) * x = (x / 256) * (256 / 47) := by ring
    _ ≤ (x / 256) * Real.log 257 := mul_le_mul_of_nonneg_left hlog257 ht_nn
    _ ≤ Real.log (1 + x) := hconc

/-- For `x > 256`, `32 * log (1 + x) ≤ x`. -/
private theorem mul_log_one_add_le_of_gt_256 {x : ℝ} (hx : 256 < x) :
    32 * Real.log (1 + x) ≤ x := by
  have hlog257_lt : Real.log (257 : ℝ) < 5.56 := by
    real_log [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 257 / 256), Real.log_two_lt_d9]
  have hsplit : Real.log (1 + x) = Real.log 257 + Real.log ((1 + x) / 257) := by real_log
  have hle : Real.log ((1 + x) / 257) ≤ (1 + x) / 257 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  linarith

/-- Lower bound on `m * Pr[binLoad A j = d]` in the nontrivial intermediate regime `x > 256`,
`L > 16`, with `d = ⌊L / 8⌋₊`. -/
private theorem one_le_expected_count_general {n m d : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    (hd_pos : 1 ≤ d) (h2d : 2 * d ≤ n) (hd_le_L : (d : ℝ) ≤ Real.log (m : ℝ) /
      (8 * Real.log (1 + (m : ℝ) / (n : ℝ) * Real.log (m : ℝ))))
    (hx256 : 256 < (m : ℝ) / (n : ℝ) * Real.log (m : ℝ)) :
    1 ≤ (m : ℝ) * (((n.choose d : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (n - d)) / (m : ℝ) ^ n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < m - 1)
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  set μ : ℝ := (n : ℝ) / (m : ℝ)
  have hμ_pos : 0 < μ := div_pos hn_pos hm_pos
  set x : ℝ := (m : ℝ) / (n : ℝ) * Real.log (m : ℝ)
  have hlogx_gt1 : 1 < Real.log (1 + x) := by
    real_log [show Real.exp 1 < 1 + x by linarith [Real.exp_one_lt_d9]]
  -- Rewrite the exact probability using `(n)_d / n^d`, `(μ / d)^d`, and `((m - 1) / m)^(n - d)`.
  have hdesc_ge : (1 / 2 : ℝ) ^ d ≤ (n.descFactorial d : ℝ) / (n : ℝ) ^ d :=
    half_pow_le_descFactorial_div_pow hn h2d
  have hfac_le : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
  have hlower :
      (m : ℝ) * ((μ / (2 * (d : ℝ))) ^ d * (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (n - d)) ≤
        (m : ℝ) * (((n.choose d : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (n - d)) / (m : ℝ) ^ n) := by
    rw [exactBinLoadProb_eq_descFactorial_mul (by omega) (by omega)]
    refine mul_le_mul_of_nonneg_left ?_ hm_pos.le
    have hmid : (μ / (2 * (d : ℝ))) ^ d ≤
        ((n.descFactorial d : ℝ) / (n : ℝ) ^ d) * (μ ^ d / (d.factorial : ℝ)) := by
      have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
      calc (μ / (2 * (d : ℝ))) ^ d
          = (1 / 2 : ℝ) ^ d * (μ ^ d / (d : ℝ) ^ d) := by
              rw [div_pow, mul_pow, one_div_pow]
              field_simp
        _ ≤ ((n.descFactorial d : ℝ) / (n : ℝ) ^ d) * (μ ^ d / (d.factorial : ℝ)) := by
            gcongr
    exact mul_le_mul_of_nonneg_right hmid (by positivity)
  -- Show `log ((m) * ((μ / (2 d))^d * ((m - 1) / m)^(n - d))) ≥ 0`.
  have hlog_ge0 :
      0 ≤ Real.log ((m : ℝ) * ((μ / (2 * (d : ℝ))) ^ d *
        (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (n - d))) := by
    rw [Real.log_mul hm_pos.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    -- Bound `(n - d) * log ((m - 1) / m) ≥ -2 * μ > -(1 / 128) * log m`.
    have hlog_m1 : -(2 / (m : ℝ)) ≤ Real.log (((m - 1 : ℕ) : ℝ) / (m : ℝ)) := by
      have hinv : Real.log ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ≤ (m : ℝ) / ((m - 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      have hinv_eq : Real.log (((m - 1 : ℕ) : ℝ) / (m : ℝ)) =
          -Real.log ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      have hsub : (m : ℝ) / ((m - 1 : ℕ) : ℝ) - 1 ≤ 2 / (m : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        have h1 : (m : ℝ) / ((m : ℝ) - 1) - 1 = 1 / ((m : ℝ) - 1) := by
          field_simp [(by linarith : (m : ℝ) - 1 ≠ 0)]
          ring
        rw [h1, div_le_div_iff₀ (by linarith) hm_pos]
        linarith
      linarith
    have hterm_bin : -(2 * μ) ≤ ((n - d : ℕ) : ℝ) * Real.log (((m - 1 : ℕ) : ℝ) / (m : ℝ)) := by
      have hnd_le : ((n - d : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n d
      have hlog_neg : Real.log (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ≤ 0 :=
        Real.log_nonpos (by positivity) ((div_le_one hm_pos).mpr (by exact_mod_cast Nat.sub_le m 1))
      calc -(2 * μ) = (n : ℝ) * (-(2 / (m : ℝ))) := by
            simp only [μ]
            field_simp [hm_pos.ne']
        _ ≤ (n : ℝ) * Real.log (((m - 1 : ℕ) : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_m1 hn_pos.le
        _ ≤ ((n - d : ℕ) : ℝ) * Real.log (((m - 1 : ℕ) : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonpos_right hnd_le hlog_neg
    have h2μ_lt : 2 * μ ≤ Real.log (m : ℝ) / 128 := by
      have hμx : μ * x = Real.log (m : ℝ) := by
        simp only [μ, x]
        field_simp [hm_pos.ne', hn_pos.ne']
      nlinarith
    -- Bound `d * log (μ / (2 d)) = -d * log (2 d / μ) ≥ -(1 / 8) * log m`.
    have h2d_div_le : 2 * (d : ℝ) / μ ≤ 1 + x := by
      have h1 : 2 * (d : ℝ) / μ ≤ x / (4 * Real.log (1 + x)) := by
        have hmul : Real.log (m : ℝ) / μ = x := by
          simp only [μ, x]
          field_simp [hm_pos.ne', hn_pos.ne']
        rw [div_le_iff₀ hμ_pos]
        calc 2 * (d : ℝ) ≤ 2 * (Real.log (m : ℝ) / (8 * Real.log (1 + x))) := by linarith
          _ = (Real.log (m : ℝ) / μ) / (4 * Real.log (1 + x)) * μ := by
              field_simp [hμ_pos.ne', hlogx_gt1.ne']
              ring
          _ = x / (4 * Real.log (1 + x)) * μ := by rw [hmul]
      have h2 : x / (4 * Real.log (1 + x)) ≤ x :=
        div_le_self (by linarith) (by linarith)
      linarith
    have hlog_ratio : -Real.log (1 + x) ≤ Real.log (μ / (2 * (d : ℝ))) := by real_log [h2d_div_le]
    have hterm_d : -(Real.log (m : ℝ) / 8) ≤ (d : ℝ) * Real.log (μ / (2 * (d : ℝ))) := by
      have hd_mul : (d : ℝ) * Real.log (1 + x) ≤ Real.log (m : ℝ) / 8 := by
        have h := (le_div_iff₀ (by positivity : 0 < 8 * Real.log (1 + x))).mp hd_le_L
        linarith
      calc -(Real.log (m : ℝ) / 8) ≤ -((d : ℝ) * Real.log (1 + x)) := by linarith
        _ = (d : ℝ) * (-Real.log (1 + x)) := by ring
        _ ≤ (d : ℝ) * Real.log (μ / (2 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hlog_ratio hd_pos_r.le
    linarith
  have h1_le : 1 ≤ (m : ℝ) * ((μ / (2 * (d : ℝ))) ^ d *
      (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (n - d)) := by real_log [hlog_ge0]
  exact h1_le.trans hlower

/-- **General `(n, m)` balls-into-bins expected maximum occupancy lower bound** ([Vocking2007],
§20.4.1, Proposition 20.11, p. 530): for all `n ≥ 1` balls thrown independently and uniformly into
`m ≥ 2` bins,
`(1 / 47) * (log m / log (1 + (m / n) * log m)) ≤ expectedMaxOccupancy n m`. -/
theorem expectedMaxOccupancy_ge {n m : ℕ} [NeZero m] (hn : 1 ≤ n) (hm : 2 ≤ m) :
    (1 / 47 : ℝ) * (Real.log (m : ℝ) / Real.log (1 + (m : ℝ) / (n : ℝ) * Real.log (m : ℝ))) ≤
      expectedMaxOccupancy n m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by cast_linarith only [hm])
  set x : ℝ := (m : ℝ) / (n : ℝ) * Real.log (m : ℝ)
  have hx_pos : 0 < x := by positivity
  have hlogx_pos : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  set L : ℝ := Real.log (m : ℝ) / Real.log (1 + x)
  have hL_pos : 0 < L := div_pos hlogm_pos hlogx_pos
  by_cases hx_le : x ≤ 256
  · -- Case 1: dense regime `x ≤ 256`, where pigeonhole `n / m ≤ E[max L_j]` suffices.
    have hlog_ge := inv_47_mul_le_log_one_add hx_pos hx_le
    have hL_le : (1 / 47 : ℝ) * L ≤ (n : ℝ) / (m : ℝ) := by
      have h1 : Real.log (m : ℝ) / Real.log (1 + x) ≤ Real.log (m : ℝ) / ((1 / 47 : ℝ) * x) :=
        div_le_div_of_nonneg_left hlogm_pos.le (by positivity) hlog_ge
      have h2 : (1 / 47 : ℝ) * (Real.log (m : ℝ) / ((1 / 47 : ℝ) * x)) = (n : ℝ) / (m : ℝ) := by
        simp only [x]
        field_simp [hm_pos.ne', hn_pos.ne', hlogm_pos.ne']
      calc (1 / 47 : ℝ) * L ≤ (1 / 47 : ℝ) * (Real.log (m : ℝ) / ((1 / 47 : ℝ) * x)) := by gcongr
        _ = (n : ℝ) / (m : ℝ) := h2
    exact hL_le.trans (div_le_expectedMaxOccupancy n m)
  · push Not at hx_le
    by_cases hL_le : L ≤ 16
    · -- Case 2: sparse / small-`m` regime `L ≤ 16`, where `1 ≤ E[max L_j]` suffices.
      exact (by linarith : (1 / 47 : ℝ) * L ≤ 1).trans (one_le_expectedMaxOccupancy hn)
    · -- Case 3: intermediate regime `x > 256` and `L > 16`; apply Paley–Zygmund at `d = ⌊L / 8⌋₊`.
      push Not at hL_le
      set d : ℕ := ⌊L / 8⌋₊
      have hd_le_L8 : (d : ℝ) ≤ L / 8 := Nat.floor_le (by positivity)
      have hd_gt : L / 8 - 1 < (d : ℝ) := by linarith [Nat.lt_floor_add_one (L / 8)]
      have hd_ge_L16 : L / 16 ≤ (d : ℝ) := by linarith
      have hd_ge2 : 2 ≤ d := (Nat.le_floor_iff (by positivity)).mpr (by linarith)
      have hlogx_gt1 : 1 < Real.log (1 + x) := by
        real_log [show Real.exp 1 < 1 + x by linarith [Real.exp_one_lt_d9]]
      -- Check `2 * n ≤ d * m` via `32 * log (1 + x) ≤ x`.
      have h2n_le_dm : 2 * n ≤ d * m := by
        have h32 := mul_log_one_add_le_of_gt_256 hx_le
        have hreal : (2 : ℝ) * (n : ℝ) ≤ (d : ℝ) * (m : ℝ) := by
          have hxm : (n : ℝ) * x = (m : ℝ) * Real.log (m : ℝ) := by
            simp only [x]
            field_simp [hn_pos.ne']
          have h16 : 32 * (n : ℝ) * Real.log (1 + x) ≤ (m : ℝ) * Real.log (m : ℝ) := by
            have := mul_le_mul_of_nonneg_left h32 hn_pos.le
            linarith
          have h2 : 2 * (n : ℝ) ≤ (L / 16) * (m : ℝ) := by
            rw [show (L / 16) * (m : ℝ) = ((m : ℝ) * Real.log (m : ℝ)) / (16 * Real.log (1 + x)) by
              simp only [L]
              ring, le_div_iff₀ (by positivity)]
            linarith
          nlinarith
        exact_mod_cast hreal
      -- Check `2 * d ≤ n` via `x < m` (since `log x < log (1 + x) < log m / 16 < log m`).
      have h2d_le_n : 2 * d ≤ n := by
        have hx_lt_m : x < (m : ℝ) := by
          real_log [show x < 1 + x by linarith,
            show 16 * Real.log (1 + x) < Real.log (m : ℝ) from (lt_div_iff₀ hlogx_pos).mp hL_le]
        have hreal : (2 : ℝ) * (d : ℝ) ≤ (n : ℝ) := by
          have h2d_x : (2 * (d : ℝ)) * x < (n : ℝ) * x := by
            have hd_lt_log : (d : ℝ) ≤ Real.log (m : ℝ) / 8 :=
              hd_le_L8.trans (by
                have : Real.log (m : ℝ) / Real.log (1 + x) ≤ Real.log (m : ℝ) :=
                  div_le_self hlogm_pos.le hlogx_gt1.le
                linarith)
            have hnx : (n : ℝ) * x = (m : ℝ) * Real.log (m : ℝ) := by
              simp only [x]
              field_simp [hn_pos.ne']
            nlinarith
          exact le_of_lt (lt_of_mul_lt_mul_right h2d_x hx_pos.le)
        exact_mod_cast hreal
      have hBp_ge1 := one_le_expected_count_general hn hm (by omega) h2d_le_n
        (by
          rw [show Real.log (m : ℝ) / (8 * Real.log (1 + x)) = L / 8 by
            simp only [L]
            ring]
          exact hd_le_L8)
        hx_le
      have htail := ballsIntoBins_tail_ge_half_of_one_le (n := n) (B := m) (d := d)
        hm h2n_le_dm h2d_le_n hBp_ge1
      have hd_half : (d : ℝ) * (1 / 2 : ℝ) ≤ expectedMaxOccupancy n m := by
        rw [expectedMaxOccupancy_def, expectedMakespan]
        simp_rw [productWeight_uniformBallsProfile]
        refine mul_le_sum_mul_of_tail_le (Nat.cast_nonneg d) (fun _ => by positivity)
          (fun A => (unitBallsGame n m).makespan_nonneg A) (fun A ⟨j, hj⟩ => ?_) htail
        calc (d : ℝ) ≤ (#(univ.filter fun i : Fin n => A i = j) : ℝ) := by exact_mod_cast hj
          _ = (unitBallsGame n m).load A j := (load_unitBallsGame_eq_card n m A j).symm
          _ ≤ (unitBallsGame n m).makespan A := (unitBallsGame n m).load_le_makespan A j
      linarith

end LowerBound

end Cslib.GameTheory.LoadBalancingGame
