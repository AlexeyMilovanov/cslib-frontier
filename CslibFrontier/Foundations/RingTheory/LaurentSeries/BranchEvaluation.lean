/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.LaurentSeries.CartierRow
public import Mathlib.Algebra.MonoidAlgebra.Lift

/-!
# Evaluating the mixed polynomial and Laurent coordinates of a branch

Only the distinguished variable `t` must be invertible. Ordinary variables `Xᵢ` may vanish.
The ambient Cartier support representation uses integer vectors for all coordinates.
On its polynomial part the evaluation below respects products.

## Main definitions

* `Cslib.CartierRow.Ordinary` restricts the support in the ordinary variables.
* `Cslib.CartierRow.BranchEvaluation.evaluate` substitutes the branch coordinates.

## Main results

* `Ordinary.extract` preserves nonnegativity in each ordinary variable.
* `BranchEvaluation.evaluate_mul` and `BranchEvaluation.evaluate_pow` give the product and
  power rules on this support.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 18, mixed Laurent ring (24 November 2026, cartier.tex,
  lines 197–201)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.CartierRow

open AddMonoidAlgebra
open scoped Pointwise

variable {k R ι : Type*} [Semiring k] [CommSemiring R]

/-- Substitution of ordinary coordinates together with the invertible parameter on a branch. -/
structure BranchEvaluation (k R ι : Type*) [Semiring k] [CommSemiring R] where
  /-- The coefficient homomorphism into the target semiring. -/
  constants : k →+* R
  /-- The ordinary coordinates; a coordinate can be zero. -/
  coordinates : ι → R
  /-- The distinguished Laurent parameter. -/
  parameter : Rˣ

/-- The ambient polynomial has no negative exponent in any ordinary coordinate. -/
@[expose] def Ordinary (P : AddMonoidAlgebra k (Option ι → ℤ)) : Prop :=
  ∀ m ∈ P.coeff.support, ∀ i, 0 ≤ m (some i)

/-- An ordinary exponent gives a polynomial monomial for any coefficient. -/
theorem ordinary_single (b : k) {f : Option ι → ℤ} (hf : ∀ i, 0 ≤ f (some i)) :
    Ordinary (single f b) := by
  classical
  intro m hm
  rw [coeff_single] at hm
  have := Finsupp.support_single_subset hm
  have : m = f := Finset.mem_singleton.mp this
  simpa [this] using hf

/-- The unit monomial has ordinary exponents. -/
theorem ordinary_one : Ordinary (1 : AddMonoidAlgebra k (Option ι → ℤ)) := by
  rw [AddMonoidAlgebra.one_def]
  exact ordinary_single 1 (by simp)

/-- Products of mixed polynomials preserve the nonnegative ordinary exponents. -/
theorem Ordinary.mul {P Q : AddMonoidAlgebra k (Option ι → ℤ)} (hP : Ordinary P)
    (hQ : Ordinary Q) : Ordinary (P * Q) := by
  classical
  intro m hm i
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset _ _ hm)
  exact add_nonneg (hP x hx i) (hQ y hy i)

/-- Powers of a mixed polynomial preserve the nonnegative ordinary exponents. -/
theorem Ordinary.pow {P : AddMonoidAlgebra k (Option ι → ℤ)} (hP : Ordinary P) (n : ℕ) :
    Ordinary (P ^ n) := by
  induction n with
  | zero => simpa using (ordinary_one (k := k) (ι := ι))
  | succ n ih => rw [pow_succ]; exact ih.mul hP

/-- Extracting a coefficient cannot introduce a negative ordinary exponent. -/
theorem Ordinary.extract {k : Type*} [Field k] {p : ℕ} [ExpChar k p] [PerfectRing k p]
    {P : AddMonoidAlgebra k (Option ι → ℤ)} (hP : Ordinary P) (u : ℕ) :
    Ordinary (CartierRow.extract p u P) := by
  intro n hn i
  have h := Finsupp.mem_support_iff.mp hn
  rw [coeff_extract] at h
  have hin : readExponent (p ^ u) n ∈ P.coeff.support :=
    Finsupp.mem_support_iff.mpr fun hc => h (by rw [hc, map_zero])
  have he := hP _ hin i
  change 0 ≤ ((p ^ u : ℕ) : ℤ) * (n (some i) + 1) - 1 at he
  by_contra! hh
  have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ ((p ^ u : ℕ) : ℤ) by positivity)
    (show n (some i) + 1 ≤ 0 by omega)
  omega

namespace BranchEvaluation

variable [Fintype ι] (e : BranchEvaluation k R ι)

/-- The monomial substitution on an ordinary exponent vector. The ambient representation is
extended additively using `toNat` on the ordinary coordinates. -/
@[expose] noncomputable def monomial (m : Option ι → ℤ) : R :=
  (e.parameter ^ m none : Rˣ) * ∏ i, e.coordinates i ^ (m (some i)).toNat

/-- The additive substitution map, with its multiplicative law on the mixed polynomial ring. -/
noncomputable def evaluate : AddMonoidAlgebra k (Option ι → ℤ) →+ R :=
  liftNC e.constants.toAddMonoidHom (fun x => e.monomial x.toAdd)

@[simp] theorem evaluate_single (m : Option ι → ℤ) (b : k) :
    e.evaluate (single m b) = e.constants b * e.monomial m := by
  rw [evaluate, liftNC_single]
  rfl

private theorem monomial_add (m n : Option ι → ℤ)
    (hm : ∀ i, 0 ≤ m (some i)) (hn : ∀ i, 0 ≤ n (some i)) :
    e.monomial (m + n) = e.monomial m * e.monomial n := by
  have hnat (i) : (m (some i) + n (some i)).toNat = (m (some i)).toNat + (n (some i)).toNat := by
    exact Int.toNat_add (hm i) (hn i)
  simp only [monomial, hnat, Pi.add_apply, zpow_add, Units.val_mul, pow_add,
    Finset.prod_mul_distrib]
  ring

/-- Evaluation respects products when the factors have only natural exponents in the
ordinary coordinates. This includes all branch coordinates, even those evaluating to zero. -/
theorem evaluate_mul (P Q : AddMonoidAlgebra k (Option ι → ℤ)) (hP : Ordinary P)
    (hQ : Ordinary Q) : e.evaluate (P * Q) = e.evaluate P * e.evaluate Q := by
  classical
  have hexp (V : AddMonoidAlgebra k (Option ι → ℤ)) :
      V = ∑ m ∈ V.coeff.support, single m (V.coeff m) := (sum_coeff_single V).symm
  conv_lhs => rw [hexp P, hexp Q]
  conv_rhs => rw [hexp P, hexp Q]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  simp only [single_mul_single, evaluate_single, map_mul, monomial_add e n m (hP n hn) (hQ m hm)]
  ring

/-- Substitution preserves the constant one. -/
@[simp] theorem evaluate_one : e.evaluate 1 = 1 := by
  simp [AddMonoidAlgebra.one_def, monomial]

/-- Substitution respects powers of ordinary mixed polynomials. -/
theorem evaluate_pow (F : AddMonoidAlgebra k (Option ι → ℤ))
    (hF : Ordinary F) (s : ℕ) : e.evaluate (F ^ s) = e.evaluate F ^ s := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ, pow_succ, e.evaluate_mul _ _ (hF.pow s) hF, ih]

end BranchEvaluation

end Cslib.CartierRow
