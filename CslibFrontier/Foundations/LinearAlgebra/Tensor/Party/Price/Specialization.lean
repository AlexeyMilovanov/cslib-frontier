/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Closed
import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomial specialization of tensor prices

An upper bound on a polynomial family at infinitely many parameters holds whenever
the specialized tensor is nonzero, even if the parameter is zero. Substitution turns
each equation of the price sublevel set into a univariate polynomial, which vanishes
identically.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  price sublevels and specialization of exterior sectors][OpenAI2026HamiltonianPermanent]
  (see `prices.tex` lines 77–78 and `values.tex` lines 146–153).
-/

public section

namespace Cslib.PartyTensor.PricedSpace

variable {K : Type*} [Field K] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {X : Type*} [PseudoMetricSpace X] (P : PricedSpace K X)

/-- A uniform price bound on an infinite set of parameter values holds at every
nonzero specialization of the polynomial entries. -/
theorem price_le_of_polynomial_family (z : I → X) (T : PartyTensor K I)
    (f : (∀ i, T.Index i) → Polynomial K) {s : Set K} (hs : s.Infinite) {b : ℝ}
    (hb : ∀ a ∈ s, (∃ y, (f y).eval a ≠ 0) →
      P.price z (T.withEntry fun y => (f y).eval a) ≤ b)
    (a₀ : K) (h₀ : ∃ y, (f y).eval a₀ ≠ 0) :
    P.price z (T.withEntry fun y => (f y).eval a₀) ≤ b := by
  let v (a : K) (y : ∀ i, T.Index i) := (f y).eval a
  refine P.price_le_of_vanish z T (v '' s) ?_ ?_ h₀
  · rintro _ ⟨a, ha, rfl⟩ h
    exact hb a ha h
  · intro F hF
    let q := MvPolynomial.aeval f F
    have he (a : K) : q.eval a = MvPolynomial.eval (v a) F := by
      exact MvPolynomial.comp_aeval_apply f (Polynomial.aeval a) F
    have hq : q = 0 := q.eq_zero_of_infinite_isRoot <| hs.mono fun a ha =>
      (he a).trans (hF (v a) ⟨a, ha, rfl⟩)
    rw [← he a₀, hq, Polynomial.eval_zero]

/-- In an infinite field it suffices to check all nonzero parameters before setting the
parameter to zero. -/
theorem price_le_at_zero (z : I → X) (T : PartyTensor K I)
    (f : (∀ i, T.Index i) → Polynomial K) [Infinite K] {b : ℝ}
    (hb : ∀ a ≠ 0, (∃ y, (f y).eval a ≠ 0) →
      P.price z (T.withEntry fun y => (f y).eval a) ≤ b)
    (h₀ : ∃ y, (f y).eval 0 ≠ 0) : P.price z (T.withEntry fun y => (f y).eval 0) ≤ b :=
  P.price_le_of_polynomial_family z T f (Set.finite_singleton (0 : K)).infinite_compl hb 0 h₀

end Cslib.PartyTensor.PricedSpace
