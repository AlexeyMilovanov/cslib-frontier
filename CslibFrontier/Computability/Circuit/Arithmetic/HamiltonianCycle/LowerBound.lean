/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Transferring exact circuit lower bounds to Hamiltonian cycles

A projection from every sufficiently large Hamiltonian-cycle polynomial lets us
choose a source order for each target order. The exponent slack absorbs the
constant cost of substituting into the circuit.

## Main results

* `exists_exact_hc_bound_of_projected_family` transfers an eventual stretched-exponential
  node lower bound to exact circuits for the Hamiltonian-cycle polynomial.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 19][OpenAI2026HamiltonianPermanent] gives the motivating projection.
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial
open Filter Real

/-- Choose one growing source order for every cycle order. The slack in the
exponents pays for rounding up the source order and the cost of substitution. -/
private theorem exists_source_order {p : ℕ → ℕ} (hp : PolynomiallyBounded p)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
      ∀ᶠ m : ℕ in atTop, p (n m) ≤ m ∧
        5 * (2 : ℝ) ^ ((m : ℝ) ^ δ) < 2 ^ ((n m : ℝ) ^ ε) := by
  obtain ⟨d, hd⟩ := hp
  let r : ℝ := (↑(d + 1) : ℝ)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  let a := r / 2
  have ha : 0 < a := half_pos hr
  let n (m : ℕ) := ⌈(m : ℝ) ^ a⌉₊
  have hn : Tendsto n atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)
  have he : 0 < a * ε := mul_pos ha hε
  refine ⟨a * ε / 2, half_pos he, n, hn, ?_⟩
  filter_upwards [hn.eventually hd, hn.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually
      (eventually_mul_rpow_add_le_rpow (half_lt_self hr) hr 1 1),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_mul_rpow_add_le_rpow (half_lt_self he) he 1 3)]
    with m hpSize hn1 hround hcost
  rw [one_mul] at hround hcost
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨hpSize.trans ((Nat.pow_le_pow_right hn1 (Nat.le_succ d)).trans ?_), ?_⟩
  · have hnle : (n m : ℝ) ≤ (m : ℝ) ^ r := by
      exact (Nat.ceil_lt_add_one (Real.rpow_nonneg hm0 a)).le.trans hround
    exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg _) hnle (d + 1)).trans_eq
      (Real.rpow_inv_natCast_pow hm0 (Nat.succ_ne_zero d))
  · have hfive : (5 : ℝ) < 2 ^ (3 : ℝ) := by norm_num
    refine (mul_lt_mul_of_pos_right hfive (Real.rpow_pos_of_pos zero_lt_two _)).trans_le ?_
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_comm (3 : ℝ)]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    refine hcost.trans ?_
    rw [Real.rpow_mul hm0]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hm0 _) (Nat.le_ceil _) hε.le

/-- Assume `P n` is a projection of the Hamiltonian-cycle polynomial at every
order `m ≥ p n`, for a polynomially bounded threshold `p`. If exact circuits for
`P n` eventually need at least `2 ^ (n ^ ε)` nodes for some `ε > 0`, then exact
Hamiltonian-cycle circuits eventually need strictly more than `2 ^ (m ^ δ)` nodes
for some `δ > 0`. Both bounds concern `ComputedWithin`. -/
theorem exists_exact_hc_bound_of_projected_family {K : Type*} [CommSemiring K] {σ : ℕ → Type*}
    (P : ∀ n, MvPolynomial (σ n) K) {p : ℕ → ℕ} (hp : PolynomiallyBounded p)
    (project : ∀ n m, p n ≤ m → IsProjection (P n) ((hcFamily K).poly m))
    {ε : ℝ} (hε : 0 < ε)
    (hard : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, ComputedWithin (P n) s →
      (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ s : ℕ,
      ComputedWithin ((hcFamily K).poly m) s → (2 : ℝ) ^ ((m : ℝ) ^ δ) < s := by
  obtain ⟨δ, hδ, n, hn, orders⟩ := exists_source_order hp hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hn.eventually hard, orders] with m lower ho
  intro s hs
  have small := hs.of_isAffineProjection (project (n m) m ho.1).isAffineProjection
  have large := ho.2.trans_le (lower _ small)
  push_cast at large
  exact lt_of_mul_lt_mul_left large (by norm_num)

end Cslib.Circuits.Arithmetic
