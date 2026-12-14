/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MarkovChain.PortObstruction
import CslibFrontier.Probability.MarkovChain.ObservableEntropy
import CslibFrontier.Probability.MarkovChain.PairLaw
import CslibFrontier.Probability.PMF.Marginal

/-!
# Comparing the conditional entropies of two pair laws

The physical and demand steps share a starting distribution. The physical step
preserves that distribution, while the demand step satisfies detailed balance.
Compare their conditional entropies by testing squared distance on every placement
in a family without ports. The chain rule bounds the physical walk's entropy growth
per step by its conditional entropy.

## Main results

* `conditionalEntropy_le_of_pair_comparison` gives the unlabelled comparison for pair laws.

## References

* [OpenAI2026HamiltonianPermanent], proof of Lemma 7.3, application of Theorem 5.1 to
  the padded pair laws.
-/

public section

namespace Cslib.Probability.MarkovChain

open Cslib.Probability.PMF

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CompleteCAT0Space (X i)]
  {V : Type} [Fintype V]

omit [Fintype V] in
private theorem pair_mass (μ : PMF (V × V)) (x y : V) :
    (μ.map Prod.fst x).toReal * (conditionalSnd μ x y).toReal = (μ (x, y)).toReal := by
  rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd]

/-- A comparison of mean squared distances for every placement controls the entropy of
a reversible demand step given its start in terms of that of a stationary physical step. -/
theorem conditionalEntropy_le_of_pair_comparison (hno : ¬RotationMap.HasPorts X)
    (μ ν : PMF (V × V)) (hμ : μ.map Prod.snd = μ.map Prod.fst) (hν : ∀ x y, ν (x, y) = ν (y, x))
    (hm : ν.map Prod.fst = μ.map Prod.fst) {β : ℝ} (hβ : 1 ≤ β)
    (hcomp : ∀ i (g : V → X i),
      ∑ p, (ν p).toReal * dist (g p.1) (g p.2) ^ 2 ≤
        β * ∑ p, (μ p).toReal * dist (g p.1) (g p.2) ^ 2) :
    conditionalEntropy ν ≤ 3 * 10 ^ 13 * β * (1 + conditionalEntropy μ) := by
  have hstat : (μ.map Prod.fst).bind (conditionalSnd μ) = μ.map Prod.fst := by
    rw [← map_snd_bind_pair (μ.map Prod.fst) (conditionalSnd μ), bind_conditionalSnd, hμ]
  have hstep : labelStep (μ.map Prod.fst) (conditionalSnd ν) id = ν := by
    rw [← hm]
    exact bind_conditionalSnd ν
  rw [← hstep]
  apply conditionalEntropy_le_of_reversible_of_blockEntropy_le hno _ (conditionalSnd μ) _
    hstat _ hβ _ id (M₀ := Real.logb 2 (Fintype.card V))
  · intro n
    rw [conditionalEntropy_eq_sum, mul_comm, add_comm]
    exact blockEntropy_le _ _ hstat id n
  · intro x y
    rw [← hm, pair_mass, pair_mass, hν]
  · intro i g
    have hd (x y : V) :
        (μ.map Prod.fst x).toReal * (conditionalSnd ν x y).toReal = (ν (x, y)).toReal := by
      rw [← hm, pair_mass]
    simp only [hd, pair_mass]
    simpa only [Fintype.sum_prod_type] using hcomp i g

end Cslib.Probability.MarkovChain
