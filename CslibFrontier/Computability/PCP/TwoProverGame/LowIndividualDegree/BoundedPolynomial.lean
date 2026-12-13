/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel

/-!
# Polynomials of bounded individual degree

Bounding the degree in every coordinate gives a finite type of polynomial answers
over a finite field. A polynomial is determined by its coefficients at the
finitely many exponent tuples within those bounds.

## Main definitions

* `Cslib.PCP.LowIndividualDegree.BoundedPolynomial`: the type of polynomial answers
  with the supplied individual-degree bound.

## Main results

* `Cslib.PCP.LowIndividualDegree.expect_evaluation_collision_le`: two distinct
  bounded polynomials agree on at most an `m * d / |F|` fraction of points.
-/

public section

namespace Cslib.PCP.LowIndividualDegree

open Finset MvPolynomial
open scoped BigOperators

/-- A polynomial whose degree in every coordinate is at most `d`. -/
abbrev BoundedPolynomial (F : Type*) [CommSemiring F] (m d : ℕ) :=
  {p : MvPolynomial (Fin m) F // ∀ i, p.degreeOf i ≤ d}

section Finite

variable {F : Type*} {m d : ℕ} [CommSemiring F]

private noncomputable def boundedCoeffEncode (m d : ℕ) (p : BoundedPolynomial F m d)
    (a : Fin m → Fin (d + 1)) : F :=
  p.val.coeff (Finsupp.equivFunOnFinite.symm (fun i => (a i).val))

private theorem boundedCoeffEncode_injective :
    Function.Injective (boundedCoeffEncode (F := F) m d) := by
  classical
  intro p q h
  refine Subtype.ext (MvPolynomial.ext _ _ fun e => ?_)
  by_cases he : ∀ i, e i ≤ d
  · let a (i : Fin m) : Fin (d + 1) := ⟨e i, Nat.lt_succ_of_le (he i)⟩
    have ha : Finsupp.equivFunOnFinite.symm (fun i => (a i).val) = e :=
      Finsupp.equivFunOnFinite_symm_coe e
    simpa only [boundedCoeffEncode, ha] using congrFun h a
  · have zeroCoeff (r : BoundedPolynomial F m d) : r.val.coeff e = 0 := by
      rw [← notMem_support_iff]
      exact fun hs => he fun i => (le_degreeOf_of_mem_support i hs).trans (r.prop i)
    rw [zeroCoeff p, zeroCoeff q]

instance [Finite F] : Finite (BoundedPolynomial F m d) :=
  Finite.of_injective _ boundedCoeffEncode_injective

noncomputable instance [Finite F] : Fintype (BoundedPolynomial F m d) :=
  Fintype.ofFinite _

end Finite

section Collision

variable {F : Type*} {m d : ℕ} [Field F] [Fintype F] [DecidableEq F]

/-- The fraction of points where distinct bounded polynomials agree is at
most their total degree bound divided by the field size. -/
theorem expect_evaluation_collision_le (g h : BoundedPolynomial F m d) (hne : g ≠ h) :
    (𝔼 u : Fin m → F, if eval u h.val = eval u g.val then (1 : ℝ) else 0) ≤
      (m : ℝ) * d / Fintype.card F := by
  have hcard := card_filter_eval_eq_mul_card_le (fun h' => hne.symm (Subtype.ext h')) h.prop g.prop
  rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine (div_le_div_iff₀ (pow_pos (by exact_mod_cast Fintype.card_pos) _)
    (by exact_mod_cast Fintype.card_pos)).mpr ?_
  exact_mod_cast hcard

end Collision

end Cslib.PCP.LowIndividualDegree
