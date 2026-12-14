/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Synthesis
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.AffineFiber
import Mathlib.Algebra.Field.ZMod

/-!
# Parity of a product of quadratic checks

Take the parity over a space of dimension `k + d` of a product of `ℓ` affine forms
and `k` terms of the form `C + A * B`, where all three forms are affine.
Expanding the latter factors gives one term for each subset `J` of affine choices.
After summing over the hidden variables, the term vanishes or is a product
of exactly `k + ℓ - d - #J` affine forms.

`complexity_parity_le` pays for the small subsets separately. It synthesizes the
*sum* over the remaining subsets once, by the degree bound. The additional affine
forms allow simultaneous side conditions, including a selected bit of a witness.
-/

public section

namespace Cslib.Circuits.Boolean.WitnessProjection

open BitString Finset

local notation "F" => ZMod 2

variable {n k ℓ d : ℕ} {Y : Type*} [AddCommGroup Y] [Module F Y] [Fintype Y]


variable (L : Fin ℓ → ((Fin n → F) × Y →ᵃ[F] F)) (C A B : Fin k → ((Fin n → F) × Y →ᵃ[F] F))

private def term (J : Finset (Fin k)) (x : Fin n → Bool) : F :=
  let w : Fin n → F := fun j => bitVal F (x j)
  ∑ y : Y, (∏ i, L i (w, y)) * ((∏ i ∈ J, C i (w, y)) *
    ∏ i ∈ Jᶜ, A i (w, y) * B i (w, y))

private theorem term_elim (hd : Module.finrank F Y = k + d) (J : Finset (Fin k)) :
    term L C A B J = 0 ∨
      ∃ (p : ℕ) (a : Fin p → ((Fin n → F) →ᵃ[F] F)), p + d + #J = k + ℓ ∧
        term L C A B J = fun x => ∏ i, a i (fun j => bitVal F (x j)) := by
  let E := Fin ℓ ⊕ ↥J ⊕ ↥(Jᶜ) ⊕ ↥(Jᶜ)
  let forms : E → ((Fin n → F) × Y →ᵃ[F] F) := Sum.elim L (Sum.elim (fun i => C i.val)
    (Sum.elim (fun i => A i.val) (fun i => B i.val)))
  have hterm (x : Fin n → Bool) : term L C A B J x =
      ∑ y : Y, ∏ i, forms i ((fun j => bitVal F (x j)), y) := by
    simp only [term, E, forms, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
      prod_mul_distrib]
    apply sum_congr rfl
    intro y _
    let v := ((fun j => bitVal F (x j)), y)
    rw [prod_coe_sort J (fun i => C i v), prod_coe_sort Jᶜ (fun i => A i v),
      prod_coe_sort Jᶜ (fun i => B i v)]
  rcases sum_prod_affine forms with hz | ⟨p, a, hp, ha⟩
  · left
    exact funext fun x => (hterm x).trans (congrFun hz _)
  · right
    refine ⟨p, a, ?_, funext fun x => (hterm x).trans (ha _)⟩
    have hj : #J ≤ k := by simpa using card_le_univ J
    simp only [hd, E, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, card_compl] at hp
    omega

private theorem complexity_term_le (hd : Module.finrank F Y = k + d) (J : Finset (Fin k)) :
    complexity interpretation (single fun x => decide (term L C A B J x = 1)) ≤
      (k + ℓ) * ((n + 1) * 7 + 1) + 1 := by
  rcases term_elim L C A B hd J with hz | ⟨p, a, hp, he⟩
  · rw [hz]
    exact (Synthesis.const _).complexity_le.trans (Nat.le_add_left _ _)
  · rw [he]
    exact (complexity_prod_affine_le a).trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ (show p ≤ k + ℓ by omega)) le_rfl)

private theorem tail_mem_lowDegree (hd : Module.finrank F Y = k + d) (j : ℕ) :
    (∑ J : Finset (Fin k) with ¬ #J ≤ j, term L C A B J) ∈
      lowDegree F (Fin n) (k + ℓ - 1 - d - j) := by
  apply sum_mem_lowDegree
  intro J hJ
  have := (mem_filter.mp hJ).2
  rcases term_elim L C A B hd J with hz | ⟨p, a, hp, he⟩
  · rw [hz]
    exact Submodule.zero_mem _
  · rw [he]
    exact lowDegree_mono (show p ≤ k + ℓ - 1 - d - j by omega) (prod_affine_mem_lowDegree a)

/-- Synthesis cost for a parity test. The two counts are for explicit terms and for
monomials in the one polynomial representing all the remaining terms, respectively. -/
@[expose] def parityCost (n k ℓ d j : ℕ) : ℕ :=
  #{J : Finset (Fin k) | #J ≤ j} * ((k + ℓ) * ((n + 1) * 7 + 1) + 5) +
    #{S : Finset (Fin n) | #S ≤ k + ℓ - 1 - d - j} * (n + 6) + 5

/-- Parity elimination with arbitrary affine side conditions and a free cutoff `j`.
Only the affine and quadratic shape of the checks matters. No dependency order is needed. -/
theorem complexity_parity_le (hd : Module.finrank F Y = k + d) (j : ℕ) :
    complexity interpretation (single fun x : Fin n → Bool =>
      let w := fun i => bitVal F (x i)
      decide ((∑ y : Y, (∏ i, L i (w, y)) *
        ∏ i, (C i (w, y) + A i (w, y) * B i (w, y))) = 1)) ≤
      parityCost n k ℓ d j := by
  let small : Finset (Finset (Fin k)) := {J : Finset (Fin k) | #J ≤ j}
  let large : Finset (Finset (Fin k)) := {J : Finset (Fin k) | ¬ #J ≤ j}
  let f := term L C A B
  have hexp (x : Fin n → Bool) :
      let w := fun i => bitVal F (x i)
      (∑ y : Y, (∏ i, L i (w, y)) * ∏ i, (C i (w, y) + A i (w, y) * B i (w, y))) =
        (∑ J ∈ small, f J x) + (∑ J ∈ large, f J) x := by
    simp only [small, large, Finset.sum_apply, sum_filter_add_sum_filter_not, f, term,
      Fintype.prod_add, mul_sum]
    rw [sum_comm]
  simp only [hexp]
  refine (complexity_add_le (fun x => ∑ J ∈ small, f J x) (∑ J ∈ large, f J)).trans ?_
  have hs := complexity_sum_le small f (fun J _ => complexity_term_le L C A B hd J)
  have hl := complexity_lowDegree_le (tail_mem_lowDegree L C A B hd j)
  refine (Nat.add_le_add (Nat.add_le_add hs hl) le_rfl).trans ?_
  unfold parityCost
  rw [Nat.add_assoc _ 1 4, Nat.add_right_comm _ 1, Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add le_rfl
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (min_le_left _ _) _))) le_rfl

/-- Bound an individual mask test uniformly once the subset budget is fixed. -/
theorem parityCost_le {j d t b : ℕ} (ht : t ≤ d)
    (hb : #{J : Finset (Fin k) | #J ≤ j} +
      #{S : Finset (Fin n) | #S ≤ k - t - j} ≤ b) :
    parityCost n k 1 d j ≤ b * ((k + 1) * ((n + 1) * 7 + 1) + 5 + (n + 6)) + 5 := by
  unfold parityCost
  rw [Nat.mul_add b]
  refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ ?_)
    (Nat.mul_le_mul_right _ ?_)) le_rfl
  · exact (Nat.le_add_right _ _).trans hb
  · refine le_trans ?_ ((Nat.le_add_left _ _).trans hb)
    apply card_le_card
    intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS ⊢
    omega

end Cslib.Circuits.Boolean.WitnessProjection
