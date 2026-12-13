/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri, Sam Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Pointwise

/-!
# Scaling bounds on real infima

Provides `Cslib.le_sInf_mul`, a scaling lower bound for `sInf` on nonempty sets of real numbers.
-/

public section

namespace Cslib

/-- Scaling lower bound into `sInf`: if `S` is nonempty, `0 ≤ c`, and every `b ∈ S` obeys
`a ≤ b * c`, then `a ≤ sInf S * c`. -/
theorem le_sInf_mul {S : Set ℝ} (hS : S.Nonempty) {a c : ℝ} (hc : 0 ≤ c)
    (h : ∀ b ∈ S, a ≤ b * c) : a ≤ sInf S * c := by
  rw [mul_comm, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg hc S]
  refine le_csInf hS.smul_set ?_
  rintro _ ⟨b, hb, rfl⟩
  exact (h b hb).trans_eq (mul_comm b c)

end Cslib
