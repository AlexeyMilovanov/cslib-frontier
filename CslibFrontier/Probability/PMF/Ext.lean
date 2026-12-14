/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF

/-!
# Extensionality for discrete distributions

Because a probability mass function sums to one (`PMF.tsum_coe`), two distributions on the same
type that agree everywhere outside a single point must agree at that point as well
(`Cslib.Probability.PMF.ext_of_forall_ne`).

## Main results

* `Cslib.Probability.PMF.ext_of_forall_ne`: two `PMF`s agreeing at every point other than `x` are
  equal.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-- Two discrete distributions that agree everywhere outside a single point `x` are equal. -/
theorem ext_of_forall_ne {α : Type*} {p q : PMF α} (x : α)
    (h : ∀ y, y ≠ x → p y = q y) : p = q := by
  classical
  ext y
  rcases eq_or_ne y x with rfl | hy
  · have hsum (r : PMF α) : r y + ∑' z, (if z = y then 0 else r z) = 1 := by
      rw [← tsum_eq_add_tsum_ite (f := fun z => r z) y, r.tsum_coe]
    have hrest : (∑' z, if z = y then 0 else p z) = ∑' z, if z = y then 0 else q z := by
      refine tsum_congr fun z => ?_
      split_ifs with hz
      · rfl
      · exact h z hz
    have hne : (∑' z, if z = y then 0 else p z) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (by rw [← hsum p]; exact le_add_self) ENNReal.one_lt_top)
    exact (ENNReal.add_left_inj hne).1 (by rw [hsum p, hrest, hsum q])
  · exact h y hy

end Cslib.Probability.PMF
