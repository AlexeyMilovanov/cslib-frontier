/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Squarefree moments of a finite weighted family

A signed family of points may have zero mixed moments when each coordinate occurs at
most once. How many coordinates can still have a nonzero one-dimensional marginal?

## Main results

* `card_add_two_le_of_squarefree_moments` bounds this number by the number of points
  minus two. The argument works over any field, including finite fields.

The key is to impose the moment equations one coordinate at a time. A redundant step
would allow multiplication by *any* polynomial in that coordinate, including the
indicator of each fiber on the finite set of values.

## References

For the related invariant-subspace argument over the reals, see
[Gordon and Schulman][GordonSchulman2021], §2, Theorem 8. Here we apply the
argument to the kernel of the moment equations with a prescribed witness.
-/

public section

namespace Cslib

open Module

variable {K I J : Type*} [Field K] [Fintype I]

private def momentKernel (x : I → J → K) (s : Finset J) : Submodule K (I → K) where
  carrier := {p | ∀ t ⊆ s, ∑ i, p i * ∏ j ∈ t, x i j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq t ht
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hp t ht, hq t ht, add_zero]
  smul_mem' := by
    intro a p hp t ht
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hp t ht, mul_zero]

private theorem fiber_zero [DecidableEq K] {V : Submodule K (I → K)} {p f : I → K} (hp : p ∈ V)
    (stable : ∀ q ∈ V, (fun i => q i * f i) ∈ V)
    (total : ∀ q ∈ V, ∑ i, q i = 0) (c : K) :
    (∑ i, if f i = c then p i else 0) = 0 := by
  classical
  have poly (s : Finset K) : (fun i => p i * ∏ a ∈ s, (f i - a)) ∈ V := by
    induction s using Finset.induction_on with
    | empty => simpa using hp
    | @insert a s ha ih =>
      convert V.sub_mem (stable _ ih) (V.smul_mem a ih) using 1
      funext i
      simp only [Finset.prod_insert ha, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_comm (f i - a), ← mul_assoc, mul_sub, mul_comm _ a]
  let s := (Finset.univ.image f).erase c
  have hn : ∏ a ∈ s, (c - a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a ha =>
    sub_ne_zero.mpr (Finset.mem_erase.mp ha).1.symm
  apply (mul_eq_zero.mp ?_).resolve_right hn
  refine Eq.trans ?_ (total _ (poly s))
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : f i = c
  · simp [hi]
  have hi' : f i ∈ s := Finset.mem_erase.mpr ⟨hi, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  rw [ite_eq_right hi, zero_mul, Finset.prod_eq_zero hi' (sub_self _), mul_zero]

/-- A bound on the number of nonzero coordinate marginals of a nonzero
weighted family annihilating all squarefree monomials on `s`, including the constant.
The index type may list the same point more than once. -/
theorem card_add_two_le_of_squarefree_moments [DecidableEq K]
    (x : I → J → K) (p : I → K) (s : Finset J)
    (hp : p ≠ 0) (hzero : ∀ t ⊆ s, ∑ i, p i * ∏ j ∈ t, x i j = 0)
    (hsep : ∀ j ∈ s, ∃ c, (∑ i, if x i j = c then p i else 0) ≠ 0) :
    s.card + 2 ≤ Fintype.card I := by
  classical
  have total (t : Finset J) (q : I → K) (hq : q ∈ momentKernel x t) : ∑ i, q i = 0 := by
    simpa using hq ∅ (Finset.empty_subset t)
  have strict (t : Finset J) (j : J) (hj : j ∈ s) (ht : t ⊆ s) (hjt : j ∉ t) :
      momentKernel x (insert j t) < momentKernel x t := by
    refine lt_of_le_not_ge (fun _ hq u hu => hq u (hu.trans (Finset.subset_insert _ _))) ?_
    intro h
    obtain ⟨c, hc⟩ := hsep j hj
    have hmem : p ∈ momentKernel x t := fun u hu => hzero u (hu.trans ht)
    refine hc (fiber_zero (f := fun i => x i j) hmem ?_ (total t) c)
    intro q hq u hu
    have he := h hq (insert j u) (Finset.insert_subset_insert j hu)
    simpa only [Finset.prod_insert (mt (@hu j) hjt), mul_assoc] using he
  have aux (t : Finset J) (ht : t ⊆ s) :
      t.card + finrank K (momentKernel x t) ≤ finrank K (momentKernel x ∅) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hj ih =>
      obtain ⟨hjs, hts⟩ := Finset.insert_subset_iff.mp ht
      have hd := Submodule.finrank_lt_finrank_of_lt (strict t j hjs hts hj)
      have hi := ih hts
      rw [Finset.card_insert_of_notMem hj]
      omega
  have hne : (⊥ : Submodule K (I → K)) < momentKernel x s :=
    lt_of_le_not_ge bot_le fun h => hp (h (show p ∈ momentKernel x s from hzero))
  have htop : momentKernel x ∅ < ⊤ := by
    obtain ⟨i, _⟩ := Function.ne_iff.mp hp
    refine lt_of_le_not_ge le_top fun h => ?_
    have he := total ∅ (fun k => if k = i then 1 else 0) (h Submodule.mem_top)
    simp at he
  have hlo := Submodule.finrank_lt_finrank_of_lt hne
  have hhi := Submodule.finrank_lt_finrank_of_lt htop
  rw [finrank_top, finrank_pi] at hhi
  have h := aux s (Finset.Subset.refl _)
  omega

end Cslib

