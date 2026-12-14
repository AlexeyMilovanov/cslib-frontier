/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.Entropy.Continuity
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Probability.Distributions.Uniform

/-!
# Padding a walk with diagonal steps

For Lemma 7.3 of [OpenAI2026HamiltonianPermanent], mix a pair law with the diagonal law
of another walk's first marginal. The two orders have the same first marginal, and
concavity preserves at least half of the original conditional entropy, even after a
common relabeling. For the original states, the coin costs at most one additional bit
and the diagonal step costs none.

## Main results

* `map_fst_pad_comm` and `pad_symm` describe the first marginal and symmetry.
* `conditionalEntropy_map_pad_ge` bounds the loss under padding for arbitrary observations.
* `conditionalEntropy_pad_le` bounds the entropy of a padded step from above.
* `sum_pad_mul` computes the mean of a score that vanishes on the diagonal.
-/

public section

namespace Cslib.Probability.MarkovChain.Padded

open Cslib.Probability.PMF

variable {W : Type*}

/-- Choose with equal probability between a step of `μ` and staying at the first vertex of `ν`. -/
@[expose] noncomputable def pad (μ ν : PMF (W × W)) : PMF (W × W) :=
  (PMF.uniformOfFintype Bool).bind fun b => cond b μ (ν.map fun p => (p.1, p.1))

/-- The two orders of padding have the same first marginal. -/
theorem map_fst_pad_comm (μ ν : PMF (W × W)) :
    (pad μ ν).map Prod.fst = (pad ν μ).map Prod.fst := by
  ext x
  simp only [pad, PMF.map_bind, uniformOfFintype_bool_bind_apply, Bool.cond_true,
    Bool.cond_false, PMF.map_comp, Function.comp_def]
  exact add_comm _ _

/-- Padding a symmetric law by diagonal steps preserves symmetry. -/
theorem pad_symm (μ ν : PMF (W × W)) (hμ : ∀ x y, μ (x, y) = μ (y, x)) (x y : W) :
    pad μ ν (x, y) = pad μ ν (y, x) := by
  classical
  simp only [pad, uniformOfFintype_bool_bind_apply, Bool.cond_true, Bool.cond_false, PMF.map_apply]
  simp [hμ x y, Prod.ext_iff, and_comm]

/-- Any fixed observation of the two states retains at least half its original
conditional entropy under padding. In particular, one can label only the destination. -/
theorem conditionalEntropy_map_pad_ge {A B : Type*} [Finite A] [Finite B]
    (μ ν : PMF (W × W)) (f : W × W → A × B) :
    conditionalEntropy (μ.map f) / 2 ≤ conditionalEntropy ((pad μ ν).map f) := by
  let δ := ν.map fun p => (p.1, p.1)
  have h := sum_mul_conditionalEntropy_le_conditionalEntropy_bind
    (PMF.uniformOfFintype Bool) (fun b => (cond b μ δ).map f)
  simp only [Fintype.sum_bool, PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Bool.cond_true, Bool.cond_false] at h
  rw [pad, PMF.map_bind]
  linarith [conditionalEntropy_nonneg (δ.map f)]

/-- At least half the step law's conditional entropy survives padding. -/
theorem conditionalEntropy_pad_ge [Finite W] (μ ν : PMF (W × W)) :
    conditionalEntropy μ / 2 ≤ conditionalEntropy (pad μ ν) := by
  simpa only [PMF.map_id] using conditionalEntropy_map_pad_ge μ ν id

/-- The padding coin contributes at most one bit and the diagonal step is deterministic
given the initial state. -/
theorem conditionalEntropy_pad_le [Finite W] (μ ν : PMF (W × W)) :
    conditionalEntropy (pad μ ν) ≤ conditionalEntropy μ / 2 + 1 := by
  let δ := ν.map fun p => (p.1, p.1)
  have hδ : conditionalEntropy δ = 0 := by
    have he : δ = (ν.map Prod.fst).map (fun w => (w, w)) := by rw [PMF.map_comp]; rfl
    rw [conditionalEntropy, he, entropy_map_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      PMF.map_comp]
    change _ - entropy ((ν.map Prod.fst).map id) = 0
    rw [PMF.map_id, sub_self]
  have h := conditionalEntropy_bind_le (PMF.uniformOfFintype Bool) (fun b => cond b μ δ)
  simpa [pad, PMF.uniformOfFintype_apply, hδ, div_eq_mul_inv, mul_comm] using h

/-- Padding halves the expected value of a score that vanishes on the diagonal. -/
theorem sum_pad_mul [Fintype W] (μ ν : PMF (W × W)) (t : W → W → ℝ) (ht : ∀ w, t w w = 0) :
    (∑ p, (pad μ ν p).toReal * t p.1 p.2) = (∑ p, (μ p).toReal * t p.1 p.2) / 2 := by
  rw [pad, sum_bind_mul, Fintype.sum_bool]
  simp only [Bool.cond_true, Bool.cond_false, sum_map_mul, ht]
  simp [PMF.uniformOfFintype_apply, div_eq_mul_inv, mul_comm]

end Cslib.Probability.MarkovChain.Padded
