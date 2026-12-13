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
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Squarefree moments of a finite weighted family

A signed family of points may have zero mixed moments when each coordinate occurs at
most once. How many coordinates can still have a nonzero one-dimensional marginal?

## Main results

* `card_add_two_le_of_squarefree_moments` bounds this number by the number of points
  minus two. The argument works over any field, including finite fields.
* `card_add_finrank_add_one_le_of_squarefree_moments` strengthens the bound when a subspace of
  independent witnesses annihilates the moments.
* `card_add_three_le_of_two_squarefree_moments` is the two-witness specialization.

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

/-- A subspace of independent witnesses strengthens the squarefree-moment bound by its
dimension. Every witness in `W` annihilates all squarefree monomials on `s`, and each coordinate
must separate at least one witness by a fiber sum. Then the coordinate count, the witness-space
dimension, and the constant-moment constraint fit inside the ambient family. -/
theorem card_add_finrank_add_one_le_of_squarefree_moments [DecidableEq K]
    [Nonempty I] (x : I → J → K) (W : Submodule K (I → K)) (s : Finset J)
    (hzero : ∀ p ∈ W, ∀ t ⊆ s, ∑ i, p i * ∏ j ∈ t, x i j = 0)
    (hsep : ∀ j ∈ s, ∃ p ∈ W, ∃ c, (∑ i, if x i j = c then p i else 0) ≠ 0) :
    s.card + finrank K W + 1 ≤ Fintype.card I := by
  classical
  have total (t : Finset J) (q : I → K) (hq : q ∈ momentKernel x t) : ∑ i, q i = 0 := by
    simpa using hq ∅ (Finset.empty_subset t)
  have strict (t : Finset J) (j : J) (hj : j ∈ s) (ht : t ⊆ s) (hjt : j ∉ t) :
      momentKernel x (insert j t) < momentKernel x t := by
    refine lt_of_le_not_ge (fun _ hq u hu => hq u (hu.trans (Finset.subset_insert _ _))) ?_
    intro h
    obtain ⟨p, hpW, c, hc⟩ := hsep j hj
    have hmem : p ∈ momentKernel x t := fun u hu => hzero p hpW u (hu.trans ht)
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
  have hWs : W ≤ momentKernel x s := fun p hp t ht => hzero p hp t ht
  have hWfin := Submodule.finrank_mono hWs
  have htop : momentKernel x ∅ < ⊤ := by
    obtain ⟨i⟩ := ‹Nonempty I›
    refine lt_of_le_not_ge le_top fun h => ?_
    have he := total ∅ (fun k => if k = i then 1 else 0) (h Submodule.mem_top)
    simp at he
  have hhi := Submodule.finrank_lt_finrank_of_lt htop
  rw [finrank_top, finrank_pi] at hhi
  have h := aux s (Finset.Subset.refl _)
  omega

/-- A bound on the number of nonzero coordinate marginals of a nonzero
weighted family annihilating all squarefree monomials on `s`, including the constant.
The index type may list the same point more than once. -/
theorem card_add_two_le_of_squarefree_moments [DecidableEq K]
    (x : I → J → K) (p : I → K) (s : Finset J)
    (hp : p ≠ 0) (hzero : ∀ t ⊆ s, ∑ i, p i * ∏ j ∈ t, x i j = 0)
    (hsep : ∀ j ∈ s, ∃ c, (∑ i, if x i j = c then p i else 0) ≠ 0) :
    s.card + 2 ≤ Fintype.card I := by
  classical
  obtain ⟨i, _⟩ := Function.ne_iff.mp hp
  let _ : Nonempty I := ⟨i⟩
  let W := Submodule.span K {p}
  have hpW : p ∈ W := Submodule.subset_span (Set.mem_singleton p)
  have hbound := card_add_finrank_add_one_le_of_squarefree_moments x W s (by
    intro q hq t ht
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hq
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hzero t ht, mul_zero])
    (fun j hj => by
      obtain ⟨c, hc⟩ := hsep j hj
      exact ⟨p, hpW, c, hc⟩)
  rw [finrank_span_singleton hp] at hbound
  simpa [Nat.add_assoc] using hbound

/-- Two linearly independent weighted families that annihilate the same squarefree monomials
leave room for one fewer coordinate than a single witness. At each coordinate, either family may
supply the separating fiber. -/
theorem card_add_three_le_of_two_squarefree_moments [DecidableEq K]
    (x : I → J → K) (p q : I → K) (s : Finset J)
    (hpq : LinearIndependent K ![p, q])
    (hp : ∀ t ⊆ s, ∑ i, p i * ∏ j ∈ t, x i j = 0)
    (hq : ∀ t ⊆ s, ∑ i, q i * ∏ j ∈ t, x i j = 0)
    (hsep : ∀ j ∈ s,
      (∃ c, (∑ i, if x i j = c then p i else 0) ≠ 0) ∨
        ∃ c, (∑ i, if x i j = c then q i else 0) ≠ 0) :
    s.card + 3 ≤ Fintype.card I := by
  let _ : Nonempty I := ⟨(Function.ne_iff.mp (hpq.ne_zero 0)).choose⟩
  let v : Fin 2 → I → K := ![p, q]
  let W := Submodule.span K (Set.range v)
  have hpW : p ∈ W := Submodule.subset_span ⟨0, rfl⟩
  have hqW : q ∈ W := Submodule.subset_span ⟨1, rfl⟩
  have hWker : W ≤ momentKernel x s := by
    rw [Submodule.span_le]
    rintro w ⟨i, rfl⟩
    fin_cases i
    · exact fun t ht => hp t ht
    · exact fun t ht => hq t ht
  have hWsep : ∀ j ∈ s, ∃ w ∈ W, ∃ c, (∑ i, if x i j = c then w i else 0) ≠ 0 := by
    intro j hj
    rcases hsep j hj with h | h
    · obtain ⟨c, hc⟩ := h
      exact ⟨p, hpW, c, hc⟩
    · obtain ⟨c, hc⟩ := h
      exact ⟨q, hqW, c, hc⟩
  have hbound := card_add_finrank_add_one_le_of_squarefree_moments x W s
    (fun w hw t ht => hWker hw t ht) hWsep
  have hfin : finrank K W = 2 := by
    simpa [W, v] using finrank_span_eq_card hpq
  omega

end Cslib

