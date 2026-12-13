/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.AndOrTree.Randomized

import CslibFrontier.Computability.QueryComplexity.AndOrTree.Reluctant
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Saks–Wigderson and Santha lower bounds for the NAND and AND–OR trees

This module proves the **Saks–Wigderson (1986)** tight zero-error randomized query complexity
lower bound and the **Santha (1995)** bounded-error Monte Carlo lower bound for the complete binary
`NAND` tree `nandTree d` (and consequently the `OR`–`AND` tree `orAndTree k` and `AND`–`OR` tree
`andOrTree k`), supplying the matching lower bound cited in
`CslibFrontier/Computability/QueryComplexity/AndOrTree/Randomized.lean`:

1. **Exact Saks–Wigderson recurrence (`NandTree.swCost₀`, `NandTree.swCost₁`):**
   Starting from `swCost₀ 0 = swCost₁ 0 = 1`, iterating the one-step weighted-cost contraction
   `(a, b) ↦ (2 * b, a + b / 2)` from `AndOrTree.Reluctant` produces `swCost₀ d` and `swCost₁ d`
   satisfying `directionalRate ^ d ≤ swCost₀ d` and
   `(directionalRate / 2) * directionalRate ^ d ≤ swCost₁ d` (`directionalRate_pow_le_swCost`),
   where `directionalRate = (1 + √33) / 4 ≈ 1.6861` is the positive root of `2 α² = α + 4`.
2. **Expected-query Monte Carlo lower bound (`NandTree.one_sub_two_mul_swCost_le_of_computes`):**
   Iterating `simRand` `d` times on any randomized decision tree `μ` computing `nandTree d` with
   error at most `ε` and worst-case expected cost at most `C` gives a depth-`0` randomized tree
   computing `nandTree 0` with error at most `ε` and weighted expected cost at most `C` for weights
   `(swCost₀ d, swCost₁ d)`. The depth-`0` base case yields `(1 - 2 * ε) * swCost₀ d ≤ C` and
   `(1 - 2 * ε) * swCost₁ d ≤ C` simultaneously for both `ε = 0` and `ε > 0`.
3. **Saks–Wigderson tight `R₀` lower bounds (`zeroErrorComplexity`):**
   At `ε = 0`, `directionalRate ^ d ≤ zeroErrorComplexity (nandTree d)`, matching Snir's upper
   bound `zeroErrorComplexity (nandTree d) ≤ (directionalRate - 1 / 2) * directionalRate ^ d`
   within the constant factor `directionalRate - 1 / 2 ≈ 1.1861`. By duality (`DecisionTree.dual`),
   the same bound transfers to `orAndTree k` and `andOrTree k`:
   `((4 : ℝ) ^ k) ^ Real.logb 2 directionalRate ≤ zeroErrorComplexity (andOrTree k)`.
4. **Santha bounded-error `R_ε` lower bounds (`randomizedComplexity`):**
   Since every randomized decision tree obeys `expectedCost ≤ depth`, every `ε`-error randomized
   decision tree for `nandTree d` (or `andOrTree k`) has depth at least
   `(1 - 2 * ε) * n ^ (log₂ directionalRate)`.

## Main definitions

* `Cslib.QueryComplexity.NandTree.swCost₀`, `Cslib.QueryComplexity.NandTree.swCost₁`: the coupled
  Saks–Wigderson cost recurrence (`a₀ = b₀ = 1`, `a_{d+1} = 2 b_d`, `b_{d+1} = a_d + b_d / 2`).

## Main results

* `Cslib.QueryComplexity.NandTree.directionalRate_pow_le_swCost`: `directionalRate ^ d ≤ swCost₀ d`
  and `(directionalRate / 2) * directionalRate ^ d ≤ swCost₁ d`.
* `Cslib.QueryComplexity.NandTree.one_sub_two_mul_swCost_le_of_computes`: expected-query
  Saks–Wigderson / Santha lower bound `(1 - 2 * ε) * swCost₀ d ≤ C` for any `ε`-error randomized
  decision tree computing `nandTree d`.
* `Cslib.QueryComplexity.swCost₀_le_zeroErrorComplexity_nandTree`,
  `Cslib.QueryComplexity.directionalRate_pow_le_zeroErrorComplexity_nandTree`,
  `Cslib.QueryComplexity.rpow_logb_directionalRate_le_zeroErrorComplexity_nandTree`:
  Saks–Wigderson tight `R₀` lower bounds for `nandTree d`.
* `Cslib.QueryComplexity.directionalRate_pow_le_zeroErrorComplexity_orAndTree`,
  `Cslib.QueryComplexity.directionalRate_pow_le_zeroErrorComplexity_andOrTree`,
  `Cslib.QueryComplexity.rpow_logb_directionalRate_le_zeroErrorComplexity_andOrTree`:
  Saks–Wigderson tight `R₀` lower bounds for `orAndTree k` and `andOrTree k`.
* `Cslib.QueryComplexity.one_sub_two_mul_swCost₀_le_randomizedComplexity_nandTree`,
  `Cslib.QueryComplexity.one_sub_two_mul_directionalRate_pow_le_randomizedComplexity_nandTree`,
  `Cslib.QueryComplexity.one_sub_two_mul_rpow_le_randomizedComplexity_nandTree`,
  `Cslib.QueryComplexity.one_sub_two_mul_rpow_le_randomizedComplexity_andOrTree`:
  Santha's `(1 - 2 * ε)` bounded-error Monte Carlo lower bounds.

## References

* [M. Saks and A. Wigderson, *Probabilistic Boolean Decision Trees and the Complexity of Evaluating
  Game Trees*][SaksWigderson1986]
* [M. Santha, *On the Monte Carlo Boolean Decision Tree Complexity of Read-Once
  Formulae*][Santha1995]
* [M. Snir, *Lower Bounds on Probabilistic Linear Decision Trees*][Snir1985]
-/

public section

namespace Cslib.QueryComplexity

open NandTree NNReal

/-! ### Part 1: The coupled Saks–Wigderson recurrence and `directionalRate ^ d` growth -/

namespace NandTree

/-- One linear step of the Saks–Wigderson weight update: `(a, b) ↦ (2 * b, a + b / 2)`. -/
private noncomputable def swStep (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 * p.2, p.1 + p.2 / 2)

/-- Coupled pair `(swCost₀ d, swCost₁ d)` obtained by iterating `swStep` `d` times from `(1, 1)`. -/
private noncomputable def swCostPair (d : ℕ) : ℝ × ℝ :=
  swStep^[d] (1, 1)

/-- The `false`-side Saks–Wigderson cost weight at depth `d`: `swCost₀ 0 = 1`,
`swCost₀ (d + 1) = 2 * swCost₁ d`. -/
noncomputable def swCost₀ (d : ℕ) : ℝ := (swCostPair d).1

/-- The `true`-side Saks–Wigderson cost weight at depth `d`: `swCost₁ 0 = 1`,
`swCost₁ (d + 1) = swCost₀ d + swCost₁ d / 2`. -/
noncomputable def swCost₁ (d : ℕ) : ℝ := (swCostPair d).2

@[simp] theorem swCost₀_zero : swCost₀ 0 = 1 := by rfl
@[simp] theorem swCost₁_zero : swCost₁ 0 = 1 := by rfl

@[simp] theorem swCost₀_succ (d : ℕ) : swCost₀ (d + 1) = 2 * swCost₁ d := by
  simp only [swCost₀, swCost₁, swCostPair, Function.iterate_succ_apply', swStep]

@[simp] theorem swCost₁_succ (d : ℕ) : swCost₁ (d + 1) = swCost₀ d + swCost₁ d / 2 := by
  simp only [swCost₀, swCost₁, swCostPair, Function.iterate_succ_apply', swStep]

/-- **Sharp exponential growth of the Saks–Wigderson recurrence**: at every depth `d`,
`directionalRate ^ d ≤ swCost₀ d` and `(directionalRate / 2) * directionalRate ^ d ≤ swCost₁ d`,
where `directionalRate = (1 + √33) / 4`. -/
theorem directionalRate_pow_le_swCost (d : ℕ) :
    directionalRate ^ d ≤ swCost₀ d ∧
    (directionalRate / 2) * directionalRate ^ d ≤ swCost₁ d := by
  have hα_lo := three_halves_lt_directionalRate
  have hα_hi := directionalRate_lt_seven_fourths
  have hα2 := two_mul_directionalRate_sq
  induction d with
  | zero =>
    simp only [pow_zero, mul_one, swCost₀_zero, swCost₁_zero]
    exact ⟨le_rfl, by linarith⟩
  | succ d ih =>
    rw [swCost₀_succ, swCost₁_succ, pow_succ]
    refine ⟨by linarith [ih.2], ?_⟩
    have hid : (directionalRate / 2) * (directionalRate ^ d * directionalRate) =
        directionalRate ^ d + (directionalRate / 2) * directionalRate ^ d / 2 := by
      linear_combination (directionalRate ^ d / 4) * hα2
    linarith [ih.1, ih.2]

/-! ### Part 2: Iterating `simRand` down to depth `0` -/

private theorem exists_iter_simRand {ε C : ℝ} :
    ∀ (d : ℕ) (p : ℝ × ℝ), 0 ≤ p.1 → 0 ≤ p.2 →
      ∀ {μ : RandomizedDecisionTree (Fin d → Bool) Bool},
        μ.Computes ε (nandTree d) →
        (∀ x, weightedExpectedCost p.1 p.2 μ x ≤ C) →
        ∃ ν : RandomizedDecisionTree (Fin 0 → Bool) Bool,
          ν.Computes ε (nandTree 0) ∧
          ∀ y, weightedExpectedCost (swStep^[d] p).1 (swStep^[d] p).2 ν y ≤ C
  | 0, p, _, _, μ, hμ, hC => ⟨μ, hμ, hC⟩
  | d + 1, p, hp1, hp2, μ, hμ, hC => by
    have hstep1 : 0 ≤ (swStep p).1 := by
      dsimp only [swStep]
      linarith
    have hstep2 : 0 ≤ (swStep p).2 := by
      dsimp only [swStep]
      linarith
    obtain ⟨ν, hν, hνC⟩ := exists_iter_simRand d (swStep p) hstep1 hstep2
      (computes_simRand hμ) (weightedExpectedCost_simRand_le_of_forall hp1 hp2 hC)
    refine ⟨ν, hν, fun y => ?_⟩
    simpa only [Function.iterate_succ_apply] using hνC y

/-- **Master Saks–Wigderson / Santha expected-query lower bound** [SaksWigderson1986, Santha1995]:
any randomized decision tree computing `nandTree d` with worst-case error at most `ε` and expected
query cost at most `C` on every input satisfies `(1 - 2 * ε) * swCost₀ d ≤ C` and
`(1 - 2 * ε) * swCost₁ d ≤ C`. -/
theorem one_sub_two_mul_swCost_le_of_computes {d : ℕ} {ε C : ℝ}
    {μ : RandomizedDecisionTree (Fin d → Bool) Bool}
    (hμ : μ.Computes ε (nandTree d)) (hC : ∀ x, μ.expectedCost x ≤ C) :
    (1 - 2 * ε) * swCost₀ d ≤ C ∧ (1 - 2 * ε) * swCost₁ d ≤ C := by
  have hinit : ∀ x, weightedExpectedCost 1 1 μ x ≤ C := fun x => by
    rw [weightedExpectedCost_one_one]
    exact hC x
  obtain ⟨ν, hν, hνC⟩ := exists_iter_simRand d (1, 1) zero_le_one zero_le_one hμ hinit
  have hnonneg : 0 ≤ swCost₀ d ∧ 0 ≤ swCost₁ d := by
    have h := directionalRate_pow_le_swCost d
    have hα_pos : (0 : ℝ) < directionalRate := by linarith [three_halves_lt_directionalRate]
    exact ⟨(pow_nonneg hα_pos.le d).trans h.1,
      (mul_nonneg (by positivity) (pow_nonneg hα_pos.le d)).trans h.2⟩
  have hbase := one_sub_two_mul_le_weightedExpectedCost_zero hnonneg.1 hnonneg.2 hν
  exact ⟨hbase.1.trans (hνC (fun _ => false)), hbase.2.trans (hνC (fun _ => true))⟩

end NandTree

/-! ### Part 3: Saks–Wigderson tight zero-error (`R₀`) lower bounds -/

private theorem four_pow_eq_two_pow (k : ℕ) : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
  rw [pow_mul]
  norm_num

/-- Dualizing every tree in a randomized decision tree for `andOrTree k` yields a randomized
decision tree for `nandTree (2 * k)` with the same worst-case error and expected cost on
complemented inputs. -/
private theorem dual_andOrTree_computes {k : ℕ} {ε : ℝ}
    {μ : RandomizedDecisionTree (Fin (2 * k) → Bool) Bool}
    (hμ : μ.Computes ε (andOrTree k)) :
    (μ.mapTree DecisionTree.dual).Computes ε (nandTree (2 * k)) ∧
    ∀ x, (μ.mapTree DecisionTree.dual).expectedCost x = μ.expectedCost (fun p => !x p) := by
  constructor
  · intro x
    have hneg : ∀ t : DecisionTree (Fin (2 * k) → Bool) Bool,
        t.eval (fun p => !x p) = andOrTree k (fun p => !x p) →
        t.dual.eval x = nandTree (2 * k) x := fun t ht => by
      rw [DecisionTree.eval_dual, ht, andOrTree_eq_not_orAndTree, orAndTree_eq_nandTree]
      simp [Bool.not_not]
    have hle : (μ.mapTree DecisionTree.dual).errorProb (nandTree (2 * k)) x ≤
        μ.errorProb (andOrTree k) (fun p => !x p) := by
      rw [RandomizedDecisionTree.errorProb_eq_sum, RandomizedDecisionTree.errorProb_eq_sum,
        RandomizedDecisionTree.mapTree, Convexity.StdSimplex.weights_map,
        Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by split_ifs <;> ring)]
      refine Finset.sum_le_sum fun t _ => ?_
      have hw := μ.weights_nonneg t
      dsimp only
      by_cases ht : t.eval (fun p => !x p) = andOrTree k (fun p => !x p)
      · simp [ht, hneg t ht]
      · split_ifs <;> linarith
    exact hle.trans (hμ (fun p => !x p))
  · intro x
    rw [RandomizedDecisionTree.mapTree, RandomizedDecisionTree.expectedCost_map,
      RandomizedDecisionTree.expectedCost_eq_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only
    rw [DecisionTree.cost_dual]

/-- **Saks–Wigderson (1986) exact recurrence lower bound** for the `NAND` tree
[SaksWigderson1986]: `swCost₀ d ≤ R₀(nandTree d)`. -/
theorem swCost₀_le_zeroErrorComplexity_nandTree (d : ℕ) :
    swCost₀ d ≤ zeroErrorComplexity (nandTree d) :=
  le_zeroErrorComplexity fun _ _ hμ hC => by
    have h := (one_sub_two_mul_swCost_le_of_computes hμ hC).1
    linarith

/-- **Saks–Wigderson (1986) tight rate lower bound** for the `NAND` tree
[SaksWigderson1986]: `directionalRate ^ d ≤ R₀(nandTree d)`, matching Snir's upper bound
`zeroErrorComplexity_nandTree_le_rate` within `directionalRate - 1 / 2 ≈ 1.1861`. -/
theorem directionalRate_pow_le_zeroErrorComplexity_nandTree (d : ℕ) :
    directionalRate ^ d ≤ zeroErrorComplexity (nandTree d) :=
  (directionalRate_pow_le_swCost d).1.trans (swCost₀_le_zeroErrorComplexity_nandTree d)

/-- **Saks–Wigderson (1986)** in leaf-count form on `n = 2 ^ d` leaves [SaksWigderson1986]:
`n ^ (log₂ α) ≤ R₀(nandTree d)`, where `α = (1 + √33) / 4`. -/
theorem rpow_logb_directionalRate_le_zeroErrorComplexity_nandTree (d : ℕ) :
    ((2 : ℝ) ^ d) ^ Real.logb 2 directionalRate ≤ zeroErrorComplexity (nandTree d) := by
  rw [Real.pow_rpow_logb (by norm_num) (by norm_num)
    (by linarith [three_halves_lt_directionalRate])]
  exact directionalRate_pow_le_zeroErrorComplexity_nandTree d

/-- **Saks–Wigderson (1986)** for the `OR`–`AND` tree of depth `2k` [SaksWigderson1986]:
`directionalRate ^ (2 * k) ≤ R₀(orAndTree k)`. -/
theorem directionalRate_pow_le_zeroErrorComplexity_orAndTree (k : ℕ) :
    directionalRate ^ (2 * k) ≤ zeroErrorComplexity (orAndTree k) := by
  rw [orAndTree_eq_nandTree]
  exact directionalRate_pow_le_zeroErrorComplexity_nandTree (2 * k)

/-- **Saks–Wigderson (1986)** for the `AND`–`OR` tree `T_{2,k}` [SaksWigderson1986]:
`directionalRate ^ (2 * k) ≤ R₀(andOrTree k)`. -/
theorem directionalRate_pow_le_zeroErrorComplexity_andOrTree (k : ℕ) :
    directionalRate ^ (2 * k) ≤ zeroErrorComplexity (andOrTree k) :=
  le_zeroErrorComplexity fun μ C hμ hC => by
    obtain ⟨hdual, hcost⟩ := dual_andOrTree_computes hμ
    have h := (one_sub_two_mul_swCost_le_of_computes hdual
      (fun x => (hcost x).le.trans (hC _))).1
    have hrate := (directionalRate_pow_le_swCost (2 * k)).1
    linarith

/-- **Saks–Wigderson (1986)** for `T_{2,k}` on `n = 4 ^ k` leaves [SaksWigderson1986]:
`n ^ (log₂ α) ≤ R₀(andOrTree k)`, matching `zeroErrorComplexity_andOrTree_le_rpow_rate` up to the
constant `α - 1 / 2 ≈ 1.1861`. -/
theorem rpow_logb_directionalRate_le_zeroErrorComplexity_andOrTree (k : ℕ) :
    ((4 : ℝ) ^ k) ^ Real.logb 2 directionalRate ≤ zeroErrorComplexity (andOrTree k) := by
  rw [four_pow_eq_two_pow,
    Real.pow_rpow_logb (by norm_num) (by norm_num) (by linarith [three_halves_lt_directionalRate])]
  exact directionalRate_pow_le_zeroErrorComplexity_andOrTree k

/-! ### Part 4: Santha (1995) bounded-error Monte Carlo (`R_ε`) lower bounds -/

/-- **Santha (1995) exact recurrence lower bound** [Santha1995] for bounded-error randomized
decision trees computing `nandTree d`: `(1 - 2 * ε) * swCost₀ d ≤ R_ε(nandTree d)`. -/
theorem one_sub_two_mul_swCost₀_le_randomizedComplexity_nandTree (ε : ℝ≥0) (d : ℕ) :
    (1 - 2 * (ε : ℝ)) * swCost₀ d ≤ (randomizedComplexity ε (nandTree d) : ℝ) := by
  obtain ⟨μ, hμ, hdepth⟩ := exists_computes_depth_eq_randomizedComplexity (ε := ε) (nandTree d)
  have hC : ∀ x, μ.expectedCost x ≤ (randomizedComplexity ε (nandTree d) : ℝ) := fun x =>
    μ.expectedCost_le_depth.trans (by exact_mod_cast hdepth.le)
  exact (one_sub_two_mul_swCost_le_of_computes hμ hC).1

/-- **Santha (1995)** [Santha1995] in rate form for `nandTree d`:
`(1 - 2 * ε) * directionalRate ^ d ≤ R_ε(nandTree d)`. -/
theorem one_sub_two_mul_directionalRate_pow_le_randomizedComplexity_nandTree (ε : ℝ≥0) (d : ℕ) :
    (1 - 2 * (ε : ℝ)) * directionalRate ^ d ≤ (randomizedComplexity ε (nandTree d) : ℝ) := by
  by_cases hε : (ε : ℝ) ≤ 1 / 2
  · exact (mul_le_mul_of_nonneg_left (directionalRate_pow_le_swCost d).1 (by linarith)).trans
      (one_sub_two_mul_swCost₀_le_randomizedComplexity_nandTree ε d)
  · have hα_pos : (0 : ℝ) < directionalRate := by linarith [three_halves_lt_directionalRate]
    have hneg : (1 - 2 * (ε : ℝ)) * directionalRate ^ d ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hα_pos.le d)
    exact hneg.trans (Nat.cast_nonneg _)

/-- **Santha (1995)** [Santha1995] in leaf-count form on `n = 2 ^ d` leaves:
`(1 - 2 * ε) * n ^ (log₂ α) ≤ R_ε(nandTree d)`. -/
theorem one_sub_two_mul_rpow_le_randomizedComplexity_nandTree (ε : ℝ≥0) (d : ℕ) :
    (1 - 2 * (ε : ℝ)) * ((2 : ℝ) ^ d) ^ Real.logb 2 directionalRate ≤
      (randomizedComplexity ε (nandTree d) : ℝ) := by
  rw [Real.pow_rpow_logb (by norm_num) (by norm_num)
    (by linarith [three_halves_lt_directionalRate])]
  exact one_sub_two_mul_directionalRate_pow_le_randomizedComplexity_nandTree ε d

/-- **Santha (1995)** [Santha1995] for the `AND`–`OR` tree `T_{2,k}` on `n = 4 ^ k` leaves:
`(1 - 2 * ε) * n ^ (log₂ α) ≤ R_ε(andOrTree k)`. -/
theorem one_sub_two_mul_rpow_le_randomizedComplexity_andOrTree (ε : ℝ≥0) (k : ℕ) :
    (1 - 2 * (ε : ℝ)) * ((4 : ℝ) ^ k) ^ Real.logb 2 directionalRate ≤
      (randomizedComplexity ε (andOrTree k) : ℝ) := by
  have hα : (0 : ℝ) < directionalRate := by linarith [three_halves_lt_directionalRate]
  rw [four_pow_eq_two_pow, Real.pow_rpow_logb (by norm_num) (by norm_num) hα]
  by_cases hε : (ε : ℝ) ≤ 1 / 2
  · obtain ⟨μ, hμ, hdepth⟩ := exists_computes_depth_eq_randomizedComplexity (ε := ε) (andOrTree k)
    obtain ⟨hdual, hcost⟩ := dual_andOrTree_computes hμ
    have hC : ∀ x, (μ.mapTree DecisionTree.dual).expectedCost x ≤
        (randomizedComplexity ε (andOrTree k) : ℝ) := fun x => by
      rw [hcost x]
      exact μ.expectedCost_le_depth.trans (by exact_mod_cast hdepth.le)
    have h := (one_sub_two_mul_swCost_le_of_computes hdual hC).1
    exact (mul_le_mul_of_nonneg_left
      (directionalRate_pow_le_swCost (2 * k)).1 (by linarith)).trans h
  · have hneg : (1 - 2 * (ε : ℝ)) * directionalRate ^ (2 * k) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hα.le (2 * k))
    exact hneg.trans (Nat.cast_nonneg _)

end Cslib.QueryComplexity
