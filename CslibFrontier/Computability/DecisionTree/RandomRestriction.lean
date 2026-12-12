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
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Combinatorics.DisjointOccurrence
import CslibFrontier.Computability.DecisionTree.SparseRestriction
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two stages of random restriction for a Boolean test

The first sample rules out many disjoint accepting extensions to each small rejecting set.
The second sample suppresses long paths in the resulting decision tree.

## Main results

* `Cslib.DecisionTree.bernProb_no_tree_le_of_extension_prob_le_half` bounds the probability
  that the restricted function has no decision tree of depth at most `m`.
-/

public section

namespace Cslib.DecisionTree

open Finset Combinatorics.BernoulliSubset
open scoped Function

variable {ι : Type*}

/-- Count subsets of size at most `m` in a set of size at most `2 ^ m`. -/
theorem small_sets_bound {R : Finset ι} {m : ℕ} (hR : #R ≤ 2 ^ m) :
    #{T ∈ R.powerset | #T ≤ m} ≤ (m + 1) * 2 ^ (m ^ 2) := by
  rw [card_filter_powerset_card_le_eq_sum_choose]
  refine (sum_le_card_nsmul _ _ (2 ^ (m ^ 2)) ?_).trans_eq ?_
  · intro j hj
    rw [sq, pow_mul]
    exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hR j).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.le_of_lt_succ (mem_range.mp hj))))
  · rw [card_range, smul_eq_mul]

/-- In nested sampling, a conditional estimate outside an exceptional set costs at most
the probability of the exception in the outer sample. -/
private theorem two_samples_le (R : Finset ι) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E B : Finset ι → Prop) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ S ⊆ R, ¬ B S → bernProb S p E ≤ b) :
    bernProb R (p * p) E ≤ bernProb R p B + b := by
  classical
  calc
    _ = bernExpect R p (fun S => bernProb S p E) := (bernExpect_comp _ _ _ _).symm
    _ ≤ bernExpect R p (fun S => (if B S then 1 else 0) + b) := by
      refine bernExpect_le_bernExpect hp0 hp1 fun S hS => ?_
      split_ifs with hB
      · exact (bernProb_le_one S hp0 hp1 E).trans (le_add_of_nonneg_right hb)
      · rw [zero_add]
        exact h S hS hB
    _ = _ := by rw [bernExpect_add, bernExpect_const, bernProb]

/-- If each accepting input has a certificate of size at most `c` and each small rejecting
input has probability at most one half of admitting an accepting extension in a `p`-sample,
a `p * p`-sample admits a shallow tree outside the stated error bound. -/
theorem bernProb_no_tree_le_of_extension_prob_le_half [DecidableEq ι]
    (F : Finset ι → Bool) (R : Finset ι) (m H c : ℕ) (hR : #R ≤ 2 ^ m) (hH : 0 < H)
    (hcert : ∀ Y ⊆ R, F Y = true → ∃ C : Finset ι, #C ≤ c ∧
      ∀ Z ⊆ R, (∀ i ∈ C, i ∈ Z ↔ i ∈ Y) → F Z = true)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2)
    (hext : ∀ T ⊆ R, #T ≤ m → F T = false →
      bernProb R p (fun S => ∃ D ⊆ S \ T, F (T ∪ D) = true) ≤ 1 / 2) :
    bernProb R (p * p) (fun S => ¬ ∃ t : DecisionTree ι Bool,
      t.depth ≤ m ∧ t.Computes (fun x => F (S.filter fun i => x i))) ≤
        (m + 1 : ℝ) * 2 ^ (m ^ 2) * (1 / 2) ^ H + (2 * (H * c : ℝ) * p) ^ m := by
  have hp1 : p ≤ 1 := by linarith
  let I := R.powerset.filter fun T => #T ≤ m
  let B (T S : Finset ι) := F T = false ∧ ∃ D : Fin H → Finset ι,
    (∀ i, D i ⊆ S \ T ∧ F (T ∪ D i) = true) ∧ Pairwise (Disjoint on D)
  have hB (T : Finset ι) (hT : T ∈ I) : bernProb R p (B T) ≤ (1 / 2) ^ H := by
    obtain ⟨hTR, hm⟩ := mem_filter.mp hT
    by_cases hf : F T = false
    · refine (bernProb_mono hp0 hp1 (fun _ _ h => h.2)).trans ?_
      refine (bernProb_exists_pairwiseDisjoint_sdiff_le R T hp0 hp
        (fun D => F (T ∪ D) = true) H).trans ?_
      exact pow_le_pow_left₀ (bernProb_nonneg R hp0 hp1 _)
        (hext T (mem_powerset.mp hTR) hm hf) H
    · simp [B, hf]
  have hbad : bernProb R p (fun S => ∃ T ∈ I, B T S) ≤
      (m + 1 : ℝ) * 2 ^ (m ^ 2) * (1 / 2) ^ H := by
    refine (bernProb_exists_le I R hp0 hp1 B).trans ((sum_le_card_nsmul I _ _ hB).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast small_sets_bound hR) (by positivity)
  refine le_trans ?_ (add_le_add_left hbad _)
  refine two_samples_le R hp0 hp1 _ _ (by positivity) ?_
  intro S hS hgood
  refine bernProb_no_tree_le_of_no_disjoint_extensions F S m H c hH ?_ ?_ hp0 hp1
  · intro Y hY hf
    obtain ⟨C, hC, hfix⟩ := hcert Y (hY.trans hS) hf
    exact ⟨C, hC, fun Z hZ => hfix Z (hZ.trans hS)⟩
  · intro T hT hm hf hpack
    exact hgood ⟨T, mem_filter.mpr ⟨mem_powerset.mpr (hT.trans hS), hm⟩, hf, hpack⟩

end Cslib.DecisionTree
