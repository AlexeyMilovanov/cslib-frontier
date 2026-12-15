/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.SignedCountingPolynomial
import CslibFrontier.Computability.Circuit.Arithmetic.SignedHamiltonianFamily
import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle.FormulaGraph

/-!
# Padding the signed Hamiltonian-cycle reduction

Splitting a vertex pads the Section 19 projection to larger orders.

## Main results

* `exists_eventual_hc_projection` realizes the signed polynomial as a projection
  of every Hamiltonian-cycle polynomial at or above a polynomial threshold.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 19][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Turing.MultiTapeTM.Universal.Signed

open Cslib Cslib.Circuits.Arithmetic MvPolynomial

/-- At every order at or above a polynomial threshold, the signed polynomial is a projection
of the generic Hamiltonian-cycle polynomial. The threshold is independent of the ring. -/
theorem exists_eventual_hc_projection :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n m, p n ≤ m → ∀ (R : Type*) [CommRing R],
      IsProjection (MvPolynomial.map (Int.castRingHom R) (polynomial n)) ((hcFamily R).poly m) := by
  obtain ⟨p, hp, h⟩ := exists_polynomial_hamiltonian_projection
  refine ⟨p, hp, fun n m hm R _ => ?_⟩
  obtain ⟨k, hk, lab, hu, heq⟩ := h n
  obtain ⟨q, _, _⟩ := hu none
  rw [← heq R]
  refine IsSubstMatrix.isProjection_hamiltonianCycleSum_of_le ?_ q.1 (by simpa using hk.trans hm)
  intro i j
  simp only [Matrix.of_apply]
  rcases lab i j with (_ | v) | b
  · exact .neg_one
  · exact .X v
  · cases b <;> simp

end Turing.MultiTapeTM.Universal.Signed
