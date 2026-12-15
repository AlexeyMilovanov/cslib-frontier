/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.BitString
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.PMF.BindFailure

/-!
# Bad-Event Conditioning for `CloseTo`

Companion lemmas to `CslibFrontier.Probability.StatisticalDistance.CloseTo` for bounding the
statistical distance between two `PMF.bind` experiments whose continuations agree within `δ`
outside a bad first-stage event.

## Main results

* `Cslib.Probability.CloseTo.bind_of_bad`: two continuations after the same first stage `μ` are
  `(μ.toOuterMeasure bad + δ)`-close when they are `δ`-close on supported outcomes outside `bad`.
* `Cslib.Probability.closeTo_bind_uniformList_singleton`: singleton-bad specialization on
  `BitString.uniformList K`.
-/

public section

namespace Cslib.Probability

open scoped ENNReal

/-- Two continuations after the same first stage `μ` are `(μ.toOuterMeasure bad + δ)`-close
when they are `δ`-close on every supported outcome outside `bad`. -/
theorem CloseTo.bind_of_bad {α β : Type*} (μ : PMF α) (bad : Set α)
    {f g : α → PMF β} {δ : ℝ≥0∞}
    (h : ∀ a ∈ μ.support, a ∉ bad → CloseTo (f a) (g a) δ) :
    CloseTo (μ.bind f) (μ.bind g) (μ.toOuterMeasure bad + δ) := fun event => by
  simpa only [add_assoc, add_comm δ (μ.toOuterMeasure bad)] using
    PMF.toOuterMeasure_bind_le_add_of_le μ f g event event bad δ fun a ha hnb => h a ha hnb event

/-- Singleton-bad continuation closeness over `BitString.uniformList K`. -/
theorem closeTo_bind_uniformList_singleton {β : Type*} {K : ℕ} (bad : List Bool)
    {f g : List Bool → PMF β} {δ ε : ℝ≥0∞}
    (hbud : (2 : ℝ≥0∞)⁻¹ ^ K + δ ≤ ε)
    (hgood : ∀ ls ∈ (BitString.uniformList K).support, ls ≠ bad → CloseTo (f ls) (g ls) δ) :
    CloseTo ((BitString.uniformList K).bind f) ((BitString.uniformList K).bind g) ε := by
  refine (CloseTo.bind_of_bad (BitString.uniformList K) {bad} hgood).mono ?_
  refine le_trans (add_le_add ?_ le_rfl) hbud
  rw [PMF.toOuterMeasure_apply_singleton, ← ENNReal.inv_pow]
  simpa only [one_div] using BitString.uniformList_apply_le K bad

end Cslib.Probability
