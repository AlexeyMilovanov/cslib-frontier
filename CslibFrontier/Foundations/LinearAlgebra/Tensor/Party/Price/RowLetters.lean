/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Weighted
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.Softplus

/-!
# Row letters of the packed exterior tensor

In the proof of [OpenAI2026HamiltonianPermanent, Theorem 11.2] a row has `q` slots with biases
`θ_j`, grouped into `b` exterior copies. A *row letter* `v ∈ {0, 1}^{q × b}` records which slots are
occupied in which copy, and has the weight
`t(v) = ∑_{j, e} (θ_j v_{je} - max(θ_j, 0))` (`Cslib.PartyTensor.RowLetters.weight`, Equation
(11.6)): the favored bit of a slot costs nothing and the other bit costs `|θ_j|`.

## Main definitions

`weight` scores a row letter, `budget` sums the slot costs, and `retained` filters the alphabet
at a given threshold.

## Main results

* **The row budget** (Equation (11.7)). The transport term of a row factors over the bits:
  `r log ∑_v e^{t(v) / r} = b ∑_j r log (1 + e^{-|θ_j| / r})`
  (`Cslib.PartyTensor.RowLetters.mul_log_sum_exp_weight`), the function `F(r)` of the theorem
  (`Cslib.PartyTensor.RowLetters.budget`).
* **Compressing the alphabet.** The letters `V = {v : t(v) ≥ -a}` number at most `e^{a + F(1)}`
  (`Cslib.PartyTensor.RowLetters.card_retained_le`), the excluded letters have
  `∑_{t(v) < -a} e^{t(v)} ≤ e^{-a/2 + F(2)/2}`
  (`Cslib.PartyTensor.RowLetters.sum_exp_excluded_le`), and the retained alphabet satisfies
  Equation (11.4), `r log ∑_{v ∈ V} e^{t(v) / r} ≤ F(r)`, so its leg bound in the transport rule is
  at most `F(r)` for every `r ≥ 0` (`Cslib.PartyTensor.RowLetters.legBound_retained_le`).

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Theorem 11.2 and its
  proof][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.PartyTensor.RowLetters

variable {q b : ℕ} (θ : Fin q → ℝ)

/-- The weight `t(v) = ∑_{j, e} (θ_j v_{je} - max(θ_j, 0))` of a row letter. -/
@[expose] noncomputable def weight (v : Fin q → Fin b → Bool) : ℝ :=
  ∑ j, ∑ e, (θ j * (if v j e then 1 else 0) - max (θ j) 0)

/-- The row budget `F(r) = b ∑_j r log (1 + e^{-|θ_j| / r})`. -/
@[expose] noncomputable def budget (b : ℕ) (r : ℝ) : ℝ :=
  b * ∑ j, Real.transportCost r (-|θ j|)

theorem weight_le_zero (v : Fin q → Fin b → Bool) : weight θ v ≤ 0 := by
  refine sum_nonpos fun j _ => sum_nonpos fun e _ => ?_
  split_ifs <;> simp

/-- One bit: `∑_{v ∈ {0,1}} e^{(θ v - max(θ, 0)) / r} = 1 + e^{-|θ| / r}`. -/
private theorem sum_exp_bit (θ r : ℝ) :
    ∑ v : Bool, Real.exp ((θ * (if v then 1 else 0) - max θ 0) / r) =
      1 + Real.exp (-|θ| / r) := by
  rw [Fintype.sum_bool]
  simp only [ite_true, mul_one, Bool.false_eq_true, ite_false, mul_zero, zero_sub]
  rcases le_total 0 θ with h | h
  · rw [max_eq_left h, abs_of_nonneg h, sub_self, zero_div, Real.exp_zero, neg_div, add_comm]
  · rw [max_eq_right h, abs_of_nonpos h, sub_zero, neg_zero, zero_div, Real.exp_zero, neg_neg]
    ring

/-- **The partition function of the row letters factors over the bits.** -/
theorem sum_exp_weight (b : ℕ) (r : ℝ) :
    ∑ v : Fin q → Fin b → Bool, Real.exp (weight θ v / r) =
      ∏ j, (1 + Real.exp (-|θ j| / r)) ^ b := by
  set g : Fin q → Bool → ℝ := fun j v =>
    Real.exp ((θ j * (if v then 1 else 0) - max (θ j) 0) / r)
  have h (v : Fin q → Fin b → Bool) : Real.exp (weight θ v / r) = ∏ j, ∏ e, g j (v j e) := by
    have : weight θ v / r = ∑ j, ∑ e, (θ j * (if v j e then 1 else 0) - max (θ j) 0) / r := by
      simp only [weight, div_eq_mul_inv, Finset.sum_mul]
    rw [this, Real.exp_sum]
    exact prod_congr rfl fun j _ => Real.exp_sum _ _
  simp only [h]
  rw [← Fintype.prod_sum (fun j (w : Fin b → Bool) => ∏ e, g j (w e))]
  refine prod_congr rfl fun j _ => ?_
  rw [← Fintype.prod_sum (fun (_ : Fin b) v => g j v)]
  simp only [g, sum_exp_bit, prod_const, card_univ, Fintype.card_fin]

/-- **The row budget** [OpenAI2026HamiltonianPermanent, Equation (11.7)]:
`r log ∑_v e^{t(v) / r} = F(r)`. -/
theorem mul_log_sum_exp_weight (b : ℕ) (r : ℝ) :
    r * Real.log (∑ v : Fin q → Fin b → Bool, Real.exp (weight θ v / r)) = budget θ b r := by
  rw [sum_exp_weight, Real.log_prod fun j _ => by positivity, budget, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Real.log_pow, Real.transportCost, Real.softplus]
  ring

open scoped Classical in
/-- The retained letters `V = {v : t(v) ≥ -a}`. -/
@[expose] noncomputable def retained (b : ℕ) (a : ℝ) : Finset (Fin q → Fin b → Bool) :=
  univ.filter fun v => -a ≤ weight θ v

@[simp] theorem mem_retained {a : ℝ} {v : Fin q → Fin b → Bool} :
    v ∈ retained θ b a ↔ -a ≤ weight θ v := by
  classical
  simp [retained]

/-- The letter with every slot at its favored bit has weight zero, so it is retained. -/
theorem retained_nonempty (b : ℕ) {a : ℝ} (ha : 0 ≤ a) : (retained θ b a).Nonempty := by
  refine ⟨fun j _ => decide (0 ≤ θ j), (mem_retained θ).2 ?_⟩
  have : weight (b := b) θ (fun j _ => decide (0 ≤ θ j)) = 0 := by
    refine sum_eq_zero fun j _ => sum_eq_zero fun e _ => ?_
    by_cases h : 0 ≤ θ j
    · simp [h]
    · simp [h, max_eq_right (not_le.1 h).le]
  linarith

/-- **Few retained letters:** `|V| ≤ e^{a + F(1)}`. -/
theorem card_retained_le (b : ℕ) (a : ℝ) :
    ((retained θ b a).card : ℝ) ≤ Real.exp (a + budget θ b 1) := by
  have hF : Real.exp (budget θ b 1) = ∑ v : Fin q → Fin b → Bool, Real.exp (weight θ v) := by
    have := mul_log_sum_exp_weight θ b 1
    simp only [one_mul, div_one] at this
    rw [← this, Real.exp_log (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)]
  calc ((retained θ b a).card : ℝ) = ∑ _v ∈ retained θ b a, (1 : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ v ∈ retained θ b a, Real.exp (a + weight θ v) := sum_le_sum fun v hv => by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.2 (by linarith [(mem_retained θ).1 hv])
    _ = Real.exp a * ∑ v ∈ retained θ b a, Real.exp (weight θ v) := by
        rw [mul_sum]
        exact sum_congr rfl fun v _ => Real.exp_add _ _
    _ ≤ Real.exp a * ∑ v : Fin q → Fin b → Bool, Real.exp (weight θ v) :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun _ _ _ => (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (a + budget θ b 1) := by rw [Real.exp_add, hF]

/-- **The excluded letters are light:** `∑_{t(v) < -a} e^{t(v)} ≤ e^{-a/2 + F(2)/2}`. -/
theorem sum_exp_excluded_le (b : ℕ) (a : ℝ) :
    ∑ v ∈ univ \ retained θ b a, Real.exp (weight θ v) ≤
      Real.exp (-a / 2 + budget θ b 2 / 2) := by
  have hF : Real.exp (budget θ b 2 / 2) =
      ∑ v : Fin q → Fin b → Bool, Real.exp (weight θ v / 2) := by
    have := mul_log_sum_exp_weight θ b 2
    rw [← this, mul_div_cancel_left₀ _ two_ne_zero,
      Real.exp_log (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)]
  calc ∑ v ∈ univ \ retained θ b a, Real.exp (weight θ v)
      ≤ ∑ v ∈ univ \ retained θ b a, Real.exp (-a / 2) * Real.exp (weight θ v / 2) :=
        sum_le_sum fun v hv => by
          have h := (mem_sdiff.1 hv).2
          rw [mem_retained, not_le] at h
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
    _ ≤ ∑ v : Fin q → Fin b → Bool, Real.exp (-a / 2) * Real.exp (weight θ v / 2) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = Real.exp (-a / 2 + budget θ b 2 / 2) := by rw [← mul_sum, ← hF, Real.exp_add]

/-- **The partition bound of the retained alphabet** [OpenAI2026HamiltonianPermanent,
Equation (11.4)]: `r log ∑_{v ∈ V} e^{t(v) / r} ≤ F(r)` for `r > 0`. -/
theorem mul_log_sum_exp_retained_le (b : ℕ) (a : ℝ) (ha : 0 ≤ a) {r : ℝ} (hr : 0 < r) :
    r * Real.log (∑ v ∈ retained θ b a, Real.exp (weight θ v / r)) ≤ budget θ b r := by
  rw [← mul_log_sum_exp_weight θ b r]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) hr.le
  · exact sum_pos (fun _ _ => Real.exp_pos _) (retained_nonempty θ b ha)
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (Real.exp_pos _).le

/-- At any nonnegative distance the retained alphabet costs at most the row budget. -/
theorem legBound_retained_le (b : ℕ) (a : ℝ) (ha : 0 ≤ a) {r : ℝ} (hr : 0 ≤ r) :
    PricedSpace.legBound r (retained θ b a) (retained_nonempty θ b ha) (weight θ) ≤
      budget θ b r := by
  rcases hr.eq_or_lt with rfl | h
  · rw [PricedSpace.legBound, ite_eq_right (lt_irrefl _)]
    simp only [budget, Real.transportCost, zero_mul, sum_const_zero, mul_zero]
    exact sup'_le _ _ fun v _ => weight_le_zero θ v
  · rw [PricedSpace.legBound, ite_eq_left h]
    exact mul_log_sum_exp_retained_le θ b a ha h

end Cslib.PartyTensor.RowLetters
