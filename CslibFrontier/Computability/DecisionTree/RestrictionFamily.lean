/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Combinatorics.BernoulliSubset
import CslibFrontier.Computability.DecisionTree.RandomRestriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous restriction of a family of tests

For each test and small rejecting input, suppose that an accepting extension is unlikely
except on a small fraction of arrays. Charge those arrays separately, then apply the two
stages of thinning on the remaining arrays. The final estimate sums over all arrays, so
the incoming event `G` may depend on the array.
-/

public section

namespace Cslib.DecisionTree

open Finset Combinatorics.BernoulliSubset

variable {ι J X : Type*} [DecidableEq ι] [Fintype X]

/-- Cover a finite sum by a uniform bound plus the cardinalities of exceptional sets. -/
private theorem sum_le_of_exceptional_sets (I : Finset J) (B : J → Finset X)
    (f : X → ℝ) {b ε : ℝ} (hb : 0 ≤ b) (h1 : ∀ x, f x ≤ 1)
    (hB : ∀ j ∈ I, (#(B j) : ℝ) ≤ ε)
    (h : ∀ x, (∀ j ∈ I, x ∉ B j) → f x ≤ b) :
    ∑ x, f x ≤ Fintype.card X * b + #I * ε := by
  classical
  calc
    _ ≤ ∑ x, (b + if x ∈ I.biUnion B then 1 else 0) := by
      refine sum_le_sum fun x _ => ?_
      split_ifs with hx
      · exact (h1 x).trans (le_add_of_nonneg_left hb)
      · rw [add_zero]
        exact h x fun j hj hxj => hx (mem_biUnion.mpr ⟨j, hj, hxj⟩)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_boole]
      apply add_le_add_right
      have hsum := sum_le_card_nsmul I (fun i => (#(B i) : ℝ)) ε hB
      rw [← Nat.cast_sum, nsmul_eq_mul] at hsum
      simpa only [filter_mem_eq_inter, univ_inter] using
        (Nat.cast_le.mpr card_biUnion_le).trans hsum

/-- Two-stage thinning for a family of tests on a uniform array. The parameter `ε`
bounds the fraction of arrays satisfying `G` that both reject at a fixed small base
set and have extension probability at least one half. Fractions use the entire array
space as denominator. The conclusion counts failures of the implication from `G` to
simultaneous depth at most `m`, summing over the same space. -/
theorem sum_bernProb_exists_no_tree_le (I : Finset J) (F : J → X → Finset ι → Bool)
    (R : Finset ι) (G : X → Prop) (m H c : ℕ) (hR : #R ≤ 2 ^ m) (hH : 0 < H)
    (hcert : ∀ i ∈ I, ∀ x, G x → ∀ Y ⊆ R, F i x Y = true →
      ∃ C : Finset ι, #C ≤ c ∧ ∀ Z ⊆ R, (∀ j ∈ C, j ∈ Z ↔ j ∈ Y) → F i x Z = true)
    {p ε : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2)
    (hext : ∀ i ∈ I, ∀ T ⊆ R, #T ≤ m → ∀ B : Finset X,
      (∀ x ∈ B, G x ∧ F i x T = false ∧
        1 / 2 ≤ bernProb R p (fun S => ∃ D ⊆ S \ T, F i x (T ∪ D) = true)) →
      (#B : ℝ) ≤ Fintype.card X * ε) :
    (∑ x, bernProb R (p * p) (fun S => G x ∧ ∃ i ∈ I, ¬ ∃ t : DecisionTree ι Bool,
      t.depth ≤ m ∧ t.Computes (fun y => F i x (S.filter fun j => y j)))) ≤
      Fintype.card X * (#I : ℝ) * ((m + 1 : ℝ) * 2 ^ (m ^ 2) * (ε + (1 / 2) ^ H) +
        (2 * (H * c : ℝ) * p) ^ m) := by
  classical
  let fail (i : J) (x : X) (S : Finset ι) :=
    G x ∧ ¬ ∃ t : DecisionTree ι Bool,
      t.depth ≤ m ∧ t.Computes (fun y => F i x (S.filter fun j => y j))
  let K := R.powerset.filter fun T => #T ≤ m
  have hp0' := mul_nonneg hp0 hp0
  have hp1' : p * p ≤ 1 := by nlinarith
  have bound (i : J) (hi : i ∈ I) :
      ∑ x, bernProb R (p * p) (fail i x) ≤ Fintype.card X *
        ((m + 1 : ℝ) * 2 ^ (m ^ 2) * (ε + (1 / 2) ^ H) + (2 * (H * c : ℝ) * p) ^ m) := by
    let B (T : Finset ι) := univ.filter fun x => G x ∧ F i x T = false ∧
      1 / 2 ≤ bernProb R p (fun S => ∃ D ⊆ S \ T, F i x (T ∪ D) = true)
    let b := (m + 1 : ℝ) * 2 ^ (m ^ 2) * (1 / 2) ^ H + (2 * (H * c : ℝ) * p) ^ m
    have hb : 0 ≤ b := by unfold b; positivity
    refine (sum_le_of_exceptional_sets K B _ hb (fun _ => bernProb_le_one _ hp0' hp1' _)
      (ε := Fintype.card X * ε) ?_ ?_).trans ?_
    · intro T hT
      obtain ⟨hTR, hm⟩ := mem_filter.mp hT
      exact hext i hi T (mem_powerset.mp hTR) hm _ fun _ h => (mem_filter.mp h).2
    · intro x hx
      by_cases hg : G x
      · refine (bernProb_mono hp0' hp1' (fun _ _ h => h.2)).trans
          (bernProb_no_tree_le_of_extension_prob_le_half _ R m H c hR hH
            (hcert i hi x hg) hp0 hp ?_)
        intro T hT hm hf
        exact le_of_not_ge fun hl => hx T (mem_filter.mpr ⟨mem_powerset.mpr hT, hm⟩)
          (mem_filter.mpr ⟨mem_univ _, hg, hf, hl⟩)
      · simpa [fail, hg] using hb
    · have hK : (#K : ℝ) ≤ (m + 1 : ℝ) * 2 ^ (m ^ 2) := by
        exact_mod_cast small_sets_bound hR
      refine (add_le_add_right (mul_le_mul_of_nonneg_right hK
        (by simpa using hext i hi ∅ (empty_subset R) (Nat.zero_le m) ∅ (by simp))) _).trans_eq ?_
      unfold b
      ring
  calc
    _ ≤ ∑ x, ∑ i ∈ I, bernProb R (p * p) (fail i x) := by
      refine sum_le_sum fun x _ => le_trans ?_
        (bernProb_exists_le I R hp0' hp1' (fun i => fail i x))
      refine bernProb_mono hp0' hp1' ?_
      rintro S _ ⟨hg, i, hi, h⟩
      exact ⟨i, hi, hg, h⟩
    _ ≤ _ := by
      rw [sum_comm]
      refine (sum_le_card_nsmul _ _ _ bound).trans_eq ?_
      rw [nsmul_eq_mul, ← mul_assoc, mul_comm (#I : ℝ)]

end Cslib.DecisionTree
