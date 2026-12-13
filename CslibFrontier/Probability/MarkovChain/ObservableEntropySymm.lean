/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.ObservableEntropy

import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Conditional entropy under stationary demand

Averaging a stationary demand with its time reversal preserves all squared-distance
energies. Concavity retains at least half the original conditional label entropy.
This gives the stationary step towards Theorem 5.1 under an affine block entropy bound.

## Main results

* `conditionalEntropy_le_of_stationary_of_blockEntropy_le` removes reversibility of the
  demand kernel from the finite comparison.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Theorem 5.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.Probability.MarkovChain

open Cslib.Probability.PMF
variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CompleteCAT0Space (X i)]
  {V Lab : Type} [Fintype V] [Finite Lab]

theorem conditionalEntropy_labelStep (ρ : PMF V) (K : V → PMF V) (L : V → Lab) :
    conditionalEntropy (labelStep ρ K L) = ∑ x, (ρ x).toReal * entropy ((K x).map L) := by
  rw [← conditionalEntropy_bind_pair]
  congr 1
  rw [labelStep]
  congr 1
  funext x
  rw [PMF.map_comp]
  rfl

/-- Given a stationary walk with an affine entropy bound on blocks of n + 1 labels,
bound the conditional label entropy of a stationary demand step by energy comparison. -/
theorem conditionalEntropy_le_of_stationary_of_blockEntropy_le
    (hno : ¬RotationMap.HasPorts X) (ρ : PMF V)
    (P D : V → PMF V) (hPstat : ρ.bind P = ρ) (hDstat : ρ.bind D = ρ) {β : ℝ} (hβ : 1 ≤ β)
    (hcomp : ∀ k (g : V → X k),
      ∑ x, ∑ y, (ρ x).toReal * (D x y).toReal * dist (g x) (g y) ^ 2 ≤
        β * ∑ x, ∑ y, (ρ x).toReal * (P x y).toReal * dist (g x) (g y) ^ 2)
    (L : V → Lab) {a M₀ : ℝ} (hrate : ∀ n, blockEntropy ρ P L n ≤ a * n + M₀) :
    conditionalEntropy (labelStep ρ D L) ≤ 6 * 10 ^ 13 * β * (1 + a) := by
  classical
  let μ := (ρ.bind fun x => (D x).map (x, ·)).map Prod.swap
  let R := conditionalSnd μ
  let Ds (x : V) := (PMF.uniformOfFintype Bool).bind fun b => if b then D x else R x
  have hρ : μ.map Prod.fst = ρ := by
    unfold μ
    rw [PMF.map_comp]
    exact (map_snd_bind_pair ρ D).trans hDstat
  have hmul (x y : V) : (ρ x).toReal * (Ds x y).toReal =
      ((ρ x).toReal * (D x y).toReal + (ρ y).toReal * (D y x).toReal) / 2 := by
    have h := congrArg ENNReal.toReal (marginal_mul_conditionalSnd μ x y)
    have he : μ (x, y) = ρ y * D y x := by
      unfold μ
      rw [show (x, y) = Prod.swap (y, x) from rfl, map_apply_of_injective _ Prod.swap_injective,
        bind_map_prodMk_apply]
    rw [hρ, he, ENNReal.toReal_mul, ENNReal.toReal_mul] at h
    unfold Ds R
    rw [uniformOfFintype_bind_apply_toReal, Fintype.sum_bool, Fintype.card_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, Nat.cast_ofNat, ← mul_div_assoc, mul_add, h]
  have hDsym : ∀ x y, (ρ x).toReal * (Ds x y).toReal = (ρ y).toReal * (Ds y x).toReal :=
    fun x y => by rw [hmul, hmul]; ring
  have hcomp' : ∀ k (g : V → X k),
      ∑ x, ∑ y, (ρ x).toReal * (Ds x y).toReal * dist (g x) (g y) ^ 2 ≤
        β * ∑ x, ∑ y, (ρ x).toReal * (P x y).toReal * dist (g x) (g y) ^ 2 := by
    intro k g
    have h2 : ∑ x, ∑ y, (ρ y).toReal * (D y x).toReal / 2 * dist (g x) (g y) ^ 2 =
        ∑ x, ∑ y, (ρ x).toReal * (D x y).toReal / 2 * dist (g x) (g y) ^ 2 := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [dist_comm]
    have hsym : ∑ x, ∑ y, (ρ x).toReal * (Ds x y).toReal * dist (g x) (g y) ^ 2 =
        ∑ x, ∑ y, (ρ x).toReal * (D x y).toReal * dist (g x) (g y) ^ 2 := by
      simp only [hmul, add_div, add_mul, sum_add_distrib, h2]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [hsym]
    exact hcomp k g
  have hthm := conditionalEntropy_le_of_reversible_of_blockEntropy_le
    hno ρ P Ds hPstat hDsym hβ hcomp' L hrate
  -- Concavity: the symmetrized step keeps at least half the conditional entropy.
  have hhalf :
      conditionalEntropy (labelStep ρ D L) / 2 ≤ conditionalEntropy (labelStep ρ Ds L) := by
    rw [conditionalEntropy_labelStep, conditionalEntropy_labelStep, sum_div]
    refine sum_le_sum fun x _ => ?_
    unfold Ds
    rw [mul_div_assoc, PMF.map_bind]
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    have h := sum_mul_entropy_le_entropy_bind (PMF.uniformOfFintype Bool) fun b =>
      (if b then D x else R x).map L
    rw [Fintype.sum_bool] at h
    simp only [ite_true, Bool.false_eq_true, ite_false, uniformOfFintype_bool_apply_toReal] at h
    exact le_trans (by linarith [entropy_nonneg ((R x).map L)]) h
  linarith

end Cslib.Probability.MarkovChain
