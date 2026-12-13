/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.MultiplicativeWeights
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# The weighted majority algorithm

In *prediction from expert advice* [LittlestoneWarmuth1994], [AroraHazanKale2012, §1.1], each
round `t` the experts `ι` give binary advice `advice t i`, the learner predicts a bit, and then the
outcome `outcome t` is revealed. The *weighted majority* algorithm with parameter `η` keeps a
weight for each expert, starting at `1` and multiplied by `1 - η` whenever the expert errs
[AroraHazanKale2012, (1.1)]. It predicts the bit advised by the larger total weight. These are the
multiplicative weights for the losses `expertLoss`, `1` for a wrong expert and `0` otherwise, so
the weight of expert `i` in round `t` is `(1 - η) ^ mᵢ(t)`, where `mᵢ(t)` counts its mistakes
(`weight_mwFactor_expertLoss`).

For `0 < η ≤ 1 / 2`, the number of mistakes `M(T)` of weighted majority, with ties broken
arbitrarily, satisfies `M(T) ≤ 2 (1 + η) mᵢ(T) + 2 ln n / η` for every expert `i` (`wm_mistakes_le`,
[AroraHazanKale2012, Theorem 1.1]). Tie-breaking is a hypothesis on the predictions (the advice they
reject never outweighs the advice they follow), so the theorem covers every tie-breaking rule. The
rule `weightedMajority`, which breaks ties towards `true`, satisfies it
(`weightedMajority_mistakes_le`).

The proof reduces directly to `mw_regret_le_sq`: in every round where weighted majority errs, the
experts that agreed with the prediction were wrong and carry at least half of the weight, so the
expected `expertLoss` under `prob (mwFactor η)` is at least `1 / 2`. Since `expertLoss` takes values
in `{0, 1}`, its square equals itself, so multiplying `mw_regret_le_sq` by `2` gives the bound.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Experts.expertLoss`: the mistake indicator of an expert.
* `Cslib.MachineLearning.OnlineLearning.Experts.weightedMajority`: the weighted majority prediction.

## Main results

* `Cslib.MachineLearning.OnlineLearning.Experts.weight_mwFactor_expertLoss`: the weights are
  `(1 - η) ^ mᵢ(t)`.
* `Cslib.MachineLearning.OnlineLearning.Experts.wm_mistakes_le`: [AroraHazanKale2012, Theorem 1.1],
  for any tie-breaking.
* `Cslib.MachineLearning.OnlineLearning.Experts.weightedMajority_mistakes_le`: the same bound for
  `weightedMajority`.

## References

* [N. Littlestone, M. K. Warmuth, *The weighted majority algorithm*][LittlestoneWarmuth1994]
* [S. Arora, E. Hazan, S. Kale, *The Multiplicative Weights Update Method: a Meta-Algorithm and
  Applications*][AroraHazanKale2012]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.Experts

open Finset Real

variable {ι : Type*} [Fintype ι] {T : ℕ}

section

variable (advice : ℕ → ι → Bool) (outcome : ℕ → Bool)

/-- The loss of expert `i` in round `t`: `1` if its advice is wrong, `0` otherwise. -/
noncomputable def expertLoss (t : ℕ) (i : ι) : ℝ := if advice t i ≠ outcome t then 1 else 0

omit [Fintype ι] in
@[simp] theorem expertLoss_apply (t : ℕ) (i : ι) :
    expertLoss advice outcome t i = if advice t i ≠ outcome t then 1 else 0 := by
  rw [expertLoss]

/-- The weighted majority prediction in round `t`: the bit advised by the larger total weight,
with ties broken towards `true`. -/
noncomputable def weightedMajority (η : ℝ) (t : ℕ) : Bool :=
  decide (∑ i with advice t i = false, weight (mwFactor η) (expertLoss advice outcome) t i ≤
    ∑ i with advice t i = true, weight (mwFactor η) (expertLoss advice outcome) t i)

omit [Fintype ι] in
/-- The weight of expert `i` in round `t` is `(1 - η) ^ mᵢ(t)`, where `mᵢ(t)` is the number of its
mistakes before round `t` [AroraHazanKale2012, (1.1)]. -/
theorem weight_mwFactor_expertLoss (η : ℝ) (t : ℕ) (i : ι) :
    weight (mwFactor η) (expertLoss advice outcome) t i =
      (1 - η) ^ #{s ∈ range t | advice s i ≠ outcome s} := by
  have h : ∀ s, mwFactor η (expertLoss advice outcome s i) =
      if advice s i ≠ outcome s then 1 - η else 1 := fun s => by
    simp only [mwFactor_apply, expertLoss]
    split_ifs <;> ring
  simp only [weight, h, prod_ite, prod_const_one, mul_one, prod_const]

end

variable {advice : ℕ → ι → Bool} {outcome : ℕ → Bool}

omit [Fintype ι] in
private theorem expertLoss_mem_zero_one (t : ℕ) (i : ι) :
    expertLoss advice outcome t i = 0 ∨ expertLoss advice outcome t i = 1 := by
  rw [expertLoss_apply]
  split_ifs <;> simp

omit [Fintype ι] in
private theorem mwFactor_expertLoss_pos {η : ℝ} (hη' : η ≤ 1 / 2) (t : ℕ) (i : ι) :
    0 < mwFactor η (expertLoss advice outcome t i) := by
  rcases expertLoss_mem_zero_one (advice := advice) (outcome := outcome) t i with h | h <;>
    rw [mwFactor_apply, h] <;> linarith

/-- In any round where a weighted-majority prediction `pred t` errs, the experts agreeing with
`pred t` were wrong and carry at least half the total weight, so the expected `expertLoss` is at
least `1 / 2`. -/
private theorem half_le_expected_expertLoss_of_mistake [Nonempty ι] {η : ℝ} (hη' : η ≤ 1 / 2)
    {pred : ℕ → Bool} {t : ℕ}
    (hpred :
      ∑ i with advice t i ≠ pred t, weight (mwFactor η) (expertLoss advice outcome) t i ≤
        ∑ i with advice t i = pred t, weight (mwFactor η) (expertLoss advice outcome) t i)
    (hne : pred t ≠ outcome t) :
    1 / 2 ≤ ∑ j, prob (mwFactor η) (expertLoss advice outcome) t j *
      expertLoss advice outcome t j := by
  set ℓ := expertLoss advice outcome
  have hΦ := potential_pos (φ := mwFactor η) (ℓ := ℓ) (t := t) fun s _ j =>
    mwFactor_expertLoss_pos hη' s j
  have hsplit := sum_filter_add_sum_filter_not univ (fun j => advice t j = pred t)
    (weight (mwFactor η) ℓ t)
  have hfilt : ∑ j, prob (mwFactor η) ℓ t j * ℓ t j =
      (∑ j with advice t j = pred t, weight (mwFactor η) ℓ t j) / potential (mwFactor η) ℓ t := by
    rw [sum_filter, sum_div]
    refine sum_congr rfl fun j _ => ?_
    have hb : (advice t j ≠ outcome t) ↔ advice t j = pred t := by
      cases advice t j <;> cases hp : pred t <;> cases ho : outcome t <;>
        simp [hp, ho] at hne ⊢
    by_cases hadv : advice t j = pred t <;> simp [prob, ℓ, expertLoss_apply, hb, hadv, hne]
  rw [hfilt, le_div_iff₀ hΦ, potential]
  simp only [ne_eq] at hpred
  linarith

/-- **The weighted majority algorithm** [AroraHazanKale2012, Theorem 1.1]: let `0 < η ≤ 1 / 2`,
and let `pred` be weighted majority predictions with arbitrary tie-breaking, that is, in each round
`t < T` the weight of the experts advising against `pred t` is at most that of the experts advising
`pred t`. Then for every expert `i`, the number of mistakes is
`M(T) ≤ 2 (1 + η) mᵢ(T) + 2 ln n / η`. -/
theorem wm_mistakes_le {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (pred : ℕ → Bool)
    (hpred : ∀ t < T,
      ∑ i with advice t i ≠ pred t, weight (mwFactor η) (expertLoss advice outcome) t i ≤
        ∑ i with advice t i = pred t, weight (mwFactor η) (expertLoss advice outcome) t i)
    (i : ι) :
    (#{t ∈ range T | pred t ≠ outcome t} : ℝ) ≤
      2 * (1 + η) * #{t ∈ range T | advice t i ≠ outcome t} + 2 * log (Fintype.card ι) / η := by
  have : Nonempty ι := ⟨i⟩
  set ℓ := expertLoss advice outcome
  have h01 (t : ℕ) (j : ι) : ℓ t j = 0 ∨ ℓ t j = 1 :=
    expertLoss_mem_zero_one (advice := advice) (outcome := outcome) t j
  have hηℓ : ∀ s < T, ∀ j, η * ℓ s j ≤ 1 / 2 := fun s _ j => by
    rcases h01 s j with h | h <;> rw [h] <;> linarith
  have hmw := mw_regret_le_sq hη hηℓ i
  have hsq : ∑ t ∈ range T, ℓ t i ^ 2 = ∑ t ∈ range T, ℓ t i :=
    sum_congr rfl fun t _ => by
      rcases h01 t i with h | h <;> rw [h] <;> norm_num
  have hcount_i : ∑ t ∈ range T, ℓ t i = #{t ∈ range T | advice t i ≠ outcome t} := by
    simp only [ℓ, expertLoss_apply, sum_boole]
  have hlow : (1 / 2 : ℝ) * #{t ∈ range T | pred t ≠ outcome t} ≤
      ∑ t ∈ range T, ∑ j, prob (mwFactor η) ℓ t j * ℓ t j := by
    rw [← sum_boole, mul_sum]
    refine sum_le_sum fun t ht => ?_
    split_ifs with hne
    · simpa only [mul_one] using
        half_le_expected_expertLoss_of_mistake hη' (hpred t (mem_range.mp ht)) hne
    · rw [mul_zero]
      exact sum_nonneg fun j _ => mul_nonneg
        (prob_nonneg (fun s _ k => mwFactor_expertLoss_pos hη' s k) j)
        (by rcases h01 t j with h | h <;> simp [h])
  rw [hsq, hcount_i] at hmw
  linarith [show 2 * (log (Fintype.card ι) / η) = 2 * log (Fintype.card ι) / η by ring]

/-- `weightedMajority` follows the advice of the larger total weight. -/
theorem weightedMajority_spec (η : ℝ) (t : ℕ) :
    ∑ i with advice t i ≠ weightedMajority advice outcome η t,
        weight (mwFactor η) (expertLoss advice outcome) t i ≤
      ∑ i with advice t i = weightedMajority advice outcome η t,
        weight (mwFactor η) (expertLoss advice outcome) t i := by
  unfold weightedMajority
  by_cases h : ∑ i with advice t i = false, weight (mwFactor η) (expertLoss advice outcome) t i ≤
      ∑ i with advice t i = true, weight (mwFactor η) (expertLoss advice outcome) t i
  · rw [decide_eq_true h]
    simpa only [ne_eq, Bool.not_eq_true] using h
  · rw [decide_eq_false h]
    simpa only [ne_eq, Bool.not_eq_false] using (not_le.mp h).le

/-- **The weighted majority algorithm** [AroraHazanKale2012, Theorem 1.1], for the rule
`weightedMajority`: for `0 < η ≤ 1 / 2` and every expert `i`,
`M(T) ≤ 2 (1 + η) mᵢ(T) + 2 ln n / η`. -/
theorem weightedMajority_mistakes_le {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (i : ι) :
    (#{t ∈ range T | weightedMajority advice outcome η t ≠ outcome t} : ℝ) ≤
      2 * (1 + η) * #{t ∈ range T | advice t i ≠ outcome t} + 2 * log (Fintype.card ι) / η :=
  wm_mistakes_le hη hη' _ (fun t _ => weightedMajority_spec η t) i

end Cslib.MachineLearning.OnlineLearning.Experts
