/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (comparison with OpenAI's matrix exponent library)

import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.NineQuarters
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
import OAI.LinearAlgebra.MatrixExponent.FieldFormula
import OAI.LinearAlgebra.MatrixExponent.RankCriterion

/-!
# The exact square matrix multiplication exponent

A strict exponent saving for division-free formal circuits gives a finite rank decomposition.
Expanding the restriction of the unit tensor yields exactly the coefficient equations in
OpenAI's rational circuit model. The output matrix of the restriction has the output position
as its first index, so its transpose gives the third family of coefficients.
-/

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

/-- Over every field, square matrix multiplication by division-free arithmetic circuits
computing formal polynomials has exponent `9/4`. The lower bound uses
[OpenAI2026MatrixExponentNineFourths], via `MatrixExponent.nine_fourths_le_omega`. -/
theorem omega_eq_nine_quarters (K : Type*) [Field K] : omega K = 9 / 4 := by
  refine le_antisymm (omega_le_nine_quarters K) (le_of_not_gt ?_)
  intro h
  obtain ⟨n, r, hn, ⟨a, b, c, he⟩, hs⟩ := (omega_lt_iff_exists_rank K).mp h
  apply (OAI.LinearAlgebra.MatrixExponent.nine_fourths_le_omega K).not_gt
  refine OAI.LinearAlgebra.MatrixExponent.omega_lt_of_rank hn ?_ hs
  refine ⟨fun i x => a i x, fun i y => b i y, fun i z => c z i, ?_⟩
  intro x y z
  exact (Tensor.restrict_unit a b c x y z).symm.trans (congrFun (congrFun (congrFun he x) y) z)

/-- Any division-free circuit computing the square matrix product as formal polynomials
needs at least half of `n ^ (9/4)` nonscalar multiplications. -/
theorem ComputesMatMul.nine_quarters_le_two_mul_nonscalarMulCost {K : Type*} [Field K] {n : ℕ}
    {C : Circuit (arithSignature K) (n * n + n * n) (n * n)} (hc : ComputesMatMul K C) :
    (n : ℝ) ^ (9 / 4 : ℝ) ≤ 2 * (C.nonscalarMulCost : ℝ) := by
  simpa only [omega_eq_nine_quarters] using hc.rpow_omega_le_two_mul_nonscalarMulCost

end Cslib.Circuits.Arithmetic.MatrixMultiplication
