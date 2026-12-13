/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Signed
public import CslibFrontier.Foundations.Data.MvPolynomial.SetMultilinear
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The signed universal counting polynomial

Each pair of variables records one input bit. The coefficient of the monomial choosing
its bits is the signed count of the program encoded at the start of that input, run for
`n ^ 100` simulated steps. These coordinates commute with reduction to any field.

## Main definitions

* `Turing.MultiTapeTM.Universal.Signed.wordExponent` records the variable for each input bit.
* `Turing.MultiTapeTM.Universal.Signed.polynomial` weights the monomials by the signed count.

## Main results

* `coeff_polynomial` recovers the signed count at each word.
* `map_polynomial_eq_sum_word_products` expands the polynomial over any commutative ring.
* `isSetMultilinear_polynomial` and `isHomogeneous_polynomial` describe its support and degree.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 12,
  signed counting tensor][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Turing.MultiTapeTM.Universal.Signed

open MvPolynomial

variable {n : ℕ}

/-- The exponent vector of `∏ i, Z_(i,x_i)` in the sign-counting polynomial. -/
noncomputable def wordExponent (x : Fin n → Bool) : (Fin n × Bool) →₀ ℕ :=
  blockMonomial Prod.fst Finset.univ (BlockChoice.ofProd Finset.univ x)

/-- The exponent in a variable pair is one precisely at the chosen input. -/
theorem wordExponent_apply (word : Fin n → Bool) (i : Fin n) (b : Bool) :
    wordExponent word (i, b) = if word i = b then 1 else 0 := by
  classical
  rw [wordExponent, blockMonomial_apply_of_eq (x := BlockChoice.ofProd Finset.univ word)
    (i := ⟨i, Finset.mem_univ i⟩) (v := (i, b)) rfl]
  simp [BlockChoice.ofProd]

/-- A word contributes one factor per input position. -/
theorem degree_wordExponent (x : Fin n → Bool) : (wordExponent x).degree = n := by
  classical
  simp [wordExponent, blockMonomial, map_sum, Finsupp.degree_single]

/-- Distinct input words address distinct polynomial coefficients. -/
theorem wordExponent_injective : Function.Injective (wordExponent (n := n)) := by
  exact (blockMonomial_injective Prod.fst Finset.univ).comp BlockChoice.ofProd_injective

/-- The tensor polynomial with signs counted over the integers. -/
noncomputable def polynomial (n : ℕ) : MvPolynomial (Fin n × Bool) ℤ :=
  ∑ x : Fin n → Bool, monomial (wordExponent x) (universalCount (List.ofFn x))

/-- The word polynomial over any commutative ring uses the selected variable at each
position, weighted by the signed count of that word. -/
theorem map_polynomial_eq_sum_word_products (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial.map (Int.castRingHom R) (polynomial n) =
      ∑ x : Fin n → Bool, C (universalCount (List.ofFn x) : R) *
        ∏ i, (X (i, x i) : MvPolynomial (Fin n × Bool) R) := by
  classical
  rw [polynomial, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_monomial, wordExponent, prod_X_eq_monomial_blockMonomial_ofProd, C_mul_monomial,
    mul_one]
  rfl

/-- The input coefficient is exactly its signed universal count, including zero counts. -/
theorem coeff_polynomial (x : Fin n → Bool) :
    (polynomial n).coeff (wordExponent x) = universalCount (List.ofFn x) := by
  classical
  rw [polynomial, coeff_sum]
  simp [coeff_monomial, wordExponent_injective.eq_iff]

/-- The signed polynomial is set-multilinear in the pairs of bit variables. -/
theorem isSetMultilinear_polynomial (n : ℕ) :
    IsSetMultilinear Prod.fst Finset.univ (polynomial n) := by
  classical
  intro m hm
  obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp (support_sum (by simpa only [polynomial] using hm))
  have he := Finset.mem_singleton.mp (support_monomial_subset hx)
  exact ⟨BlockChoice.ofProd Finset.univ x, he.symm⟩

/-- Every nonzero monomial has total degree equal to the input length. -/
theorem isHomogeneous_polynomial (n : ℕ) : (polynomial n).IsHomogeneous n := by
  classical
  apply IsHomogeneous.sum
  intro x _
  apply isHomogeneous_monomial
  exact degree_wordExponent x

end Turing.MultiTapeTM.Universal.Signed
