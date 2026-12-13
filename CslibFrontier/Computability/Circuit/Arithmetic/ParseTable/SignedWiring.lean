/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.SignedCountingPolynomial
public import Mathlib.RingTheory.LaurentSeries

/-!
# Wiring the signed word coordinates of the parse table

A link assignment supplies a binary word to each processor. The input variables are
numbered in consecutive pairs. The product of the corresponding signed universal counts
contributes one term to the contraction. Substituting the parse table gives a polynomial
in its parameters.

## Main definitions

`wordVariable` numbers the bit variables and `parseExponent` encodes a word as a monomial.
`wiringPolynomial` sums products of the resulting coordinates. `signedContraction` replaces
each coordinate by the signed count for that word.

## Main results

* `coeff_rename_signedPolynomial` reads the universal count using the parse-table numbering.
* `totalDegree_wiringPolynomial_le` bounds the degree by the number of processors times
  the record count per processor.
* `boundary_wiringPolynomial` specializes the contraction at a Laurent-series boundary.
  It requires the boundary equations only for the words used by the wiring.

These are algebraic steps in the signed processor argument of #8623.
-/

public section

open MvPolynomial Finset

namespace Cslib.Circuits.Arithmetic.ParseTable

open Turing.MultiTapeTM.Universal.Signed

variable {A P : Type*} [Fintype A] [Fintype P] {n : ℕ}

/-- Flatten the input's bit pairs to the variable numbering of the parse table. -/
def wordVariable (n : ℕ) : Fin n × Bool ≃ Fin (n * 2) :=
  ((Equiv.refl (Fin n)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv

/-- The actual exponent queried at a processor supplied with the word `x`. -/
noncomputable def parseExponent (x : Fin n → Bool) : Fin (n * 2) →₀ ℕ :=
  (wordExponent x).mapDomain (wordVariable n)

/-- The physical order of the two input variables at a word position. -/
theorem wordVariable_val (i : Fin n) (b : Bool) :
    (wordVariable n (i, b)).val = 2 * i.val + b.toNat := by
  cases b <;> simp [wordVariable, finProdFinEquiv, finTwoEquiv, Nat.mul_comm, Nat.add_comm]

/-- In the chosen monomial each pair contributes one occurrence of only the selected input. -/
theorem parseExponent_apply (word : Fin n → Bool) (i : Fin n) (b : Bool) :
    parseExponent word (wordVariable n (i, b)) = if word i = b then 1 else 0 := by
  rw [parseExponent, Finsupp.mapDomain_apply_of_injective (wordVariable n).injective]
  exact wordExponent_apply word i b

/-- Every processor word addresses a coefficient of degree equal to the input length. -/
theorem degree_parseExponent (x : Fin n → Bool) : (parseExponent x).degree = n := by
  rw [parseExponent, Finsupp.degree_mapDomain, degree_wordExponent]

/-- The renumbered target polynomial has the native signed count at the parse-table query. -/
theorem coeff_rename_signedPolynomial (x : Fin n → Bool) :
    (rename (wordVariable n) (polynomial n)).coeff (parseExponent x) =
      universalCount (List.ofFn x) := by
  rw [parseExponent, coeff_rename_mapDomain _ (wordVariable n).injective, coeff_polynomial]

/-- Parameter polynomial for the diagram of word processors. -/
@[expose] noncomputable def wiringPolynomial (s : ℕ) (word : A → P → Fin n → Bool) :
    MvPolynomial (Param (n * 2) s n) ℤ :=
  ∑ a, ∏ i, coord (n * 2) s n (parseExponent (word a i))

/-- Contract the signed universal counts along the wiring. -/
@[expose] def signedContraction (word : A → P → Fin n → Bool) : ℤ :=
  ∑ a, ∏ i, universalCount (List.ofFn (word a i))

/-- The degree bound `L = R(2n-1)` for `R` processors. -/
theorem totalDegree_wiringPolynomial_le (s : ℕ) (word : A → P → Fin n → Bool) :
    (wiringPolynomial s word).totalDegree ≤ Fintype.card P * (2 * n - 1) := by
  apply totalDegree_finsetSum_le
  intro a _
  refine (totalDegree_finsetProd ..).trans ?_
  refine (sum_le_sum (g := fun _ => 2 * n - 1) fun i _ => ?_).trans (by simp)
  rcases n with _ | n
  · simp [coord, table]
  · exact totalDegree_coord_le (Nat.succ_pos n) (parseExponent (word a i))

open HahnSeries
open scoped LaurentSeries

/-- The pairs of local functions and their boundary values form a subsemiring. -/
private noncomputable def boundaryPairs (κ : Type*) [CommRing κ] : Subsemiring (κ⸨X⸩ × κ) where
  carrier := {v | (1 : WithTop ℤ) ≤ (v.1 - HahnSeries.C v.2).orderTop}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {v w} hv hw := by
    change 1 ≤ (v.1 + w.1 - HahnSeries.C (v.2 + w.2)).orderTop
    rw [map_add, add_sub_add_comm]
    exact (le_min hv hw).trans min_orderTop_le_orderTop_add
  mul_mem' {v w} hv hw := by
    have hC (r : κ) : 0 ≤ (HahnSeries.C r : κ⸨X⸩).orderTop := orderTop_single_le
    have hw₀ : 0 ≤ w.1.orderTop := by
      have hreg : 0 ≤ (w.1 - HahnSeries.C w.2).orderTop :=
        (by decide : (0 : WithTop ℤ) ≤ 1).trans hw
      have := (le_min hreg (hC w.2)).trans min_orderTop_le_orderTop_add
      simpa only [sub_add_cancel] using this
    change 1 ≤ (v.1 * w.1 - HahnSeries.C (v.2 * w.2)).orderTop
    rw [map_mul, show v.1 * w.1 - HahnSeries.C v.2 * HahnSeries.C w.2 =
      (v.1 - HahnSeries.C v.2) * w.1 + HahnSeries.C v.2 * (w.1 - HahnSeries.C w.2) by ring]
    apply le_trans _ min_orderTop_le_orderTop_add
    exact le_min ((le_add_of_le_of_nonneg hv hw₀).trans orderTop_add_le_mul)
      ((le_add_of_nonneg_of_le (hC _) hw).trans orderTop_add_le_mul)

/-- A boundary value for each word coefficient yields the boundary value of the entire
wiring, allowing poles in individual parameter monomials. -/
theorem boundary_wiringPolynomial {κ : Type*} [CommRing κ] (s : ℕ) (word : A → P → Fin n → Bool)
    (φ : MvPolynomial (Param (n * 2) s n) ℤ →+* κ⸨X⸩)
    (hx : ∀ a i, (1 : WithTop ℤ) ≤ (φ (coord (n * 2) s n (parseExponent (word a i))) -
      HahnSeries.C (universalCount (List.ofFn (word a i)) : κ)).orderTop) :
    (1 : WithTop ℤ) ≤
      (φ (wiringPolynomial s word) - HahnSeries.C (signedContraction word : κ)).orderTop := by
  let z : κ⸨X⸩ × κ := ∑ a, ∏ i, (φ (coord (n * 2) s n (parseExponent (word a i))),
    (universalCount (List.ofFn (word a i)) : κ))
  have h : z ∈ boundaryPairs κ :=
    (boundaryPairs κ).sum_mem fun a _ => (boundaryPairs κ).prod_mem fun i _ => hx a i
  change 1 ≤ ((RingHom.fst κ⸨X⸩ κ z) - HahnSeries.C (RingHom.snd κ⸨X⸩ κ z)).orderTop at h
  simpa only [z, map_sum, map_prod, RingHom.coe_fst, RingHom.coe_snd, wiringPolynomial,
    signedContraction, Int.cast_sum, Int.cast_prod] using h

end Cslib.Circuits.Arithmetic.ParseTable
