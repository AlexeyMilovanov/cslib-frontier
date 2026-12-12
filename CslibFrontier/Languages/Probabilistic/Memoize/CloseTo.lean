/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Control.Monad.Memoize
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-!
# Statistical distance congruence for `memoize`

Proves `Cslib.closeTo_memoize`: two samplers within statistical distance `ε` at a key `k`
induce memoized distributions within `ε`, preserving the association-list cache.

## Main results

* `Cslib.closeTo_memoize`: `CloseTo` congruence for pointwise-close sampler distributions.
-/

public section

namespace Cslib

open Probability
open scoped ENNReal

/-- `CloseTo` congruence through `Cslib.memoize` for pointwise-close sampler distributions. -/
theorem closeTo_memoize {Key Value : Type} [BEq Key]
    (d₁ d₂ : Key → PMF Value) (k : Key) (cache : List (Key × Value)) {ε : ℝ≥0∞}
    (h : CloseTo (d₁ k) (d₂ k) ε) :
    CloseTo (memoize d₁ k cache) (memoize d₂ k cache) ε := by
  cases hlk : cache.lookup k with
  | some v =>
    rw [memoize_of_some _ _ _ _ hlk, memoize_of_some _ _ _ _ hlk]
    exact (CloseTo.refl _).mono zero_le
  | none =>
    rw [memoize_of_none _ _ _ hlk, memoize_of_none _ _ _ hlk]
    exact h.map fun v => (v, (k, v) :: cache)

end Cslib
