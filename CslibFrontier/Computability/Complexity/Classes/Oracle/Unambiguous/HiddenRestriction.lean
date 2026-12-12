/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.BernoulliSubset
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.TermCertificates
import CslibFrontier.Computability.DecisionTree.RestrictionFamily
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.RestrictionScale
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.StableExtensions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Restriction of tests with array-dependent enablement

An address may be disabled, in which case every query to it is negative. Changing its hidden
value must preserve the enablement of every address in that world. The tests have expansions
into signed terms after fixing each small base set of erasures. At a rejecting base, every
active term of the expansion must have a matching negative pair.

The restriction estimate is uniform over the array and the independent thinning of the rows.
It bounds the probability that the enablement trees exist but some restricted test has no
shallow tree. It requires the expansion and enablement properties as inputs.
-/

public section

namespace Cslib.Complexity.HiddenValues

open Finset Combinatorics.BernoulliSubset

variable {A : Type*} [DecidableEq A] {V : A → Type*} {ι J : Type*}

private theorem holds_update_disabled (t : Term V) (X : ∀ a, V a) (e : A → Bool)
    (a : A) (v : V a) (ha : e a = false) :
    t.Holds (Function.update X a v) e ↔ t.Holds X e := by
  have hagree (p : Σ i, V i) :
      (e p.1 = true ∧ Function.update X a v p.1 = p.2) ↔
      (e p.1 = true ∧ X p.1 = p.2) := by
    by_cases h : p.1 = a
    · simp [h, ha]
    · rw [Function.update_of_ne h]
  simp only [Term.Holds, hagree]

variable [Fintype A] [∀ a, Fintype (V a)] [∀ a, Nonempty (V a)]

/-- Simultaneous restriction at scale `m ≥ 4` under the expansion and enablement hypotheses.
Given a uniform array and independent row retention at rate `m⁻⁶⁰`, the probability of `G`
and a failure of depth `m` is below `2⁻ᵐ`. The bound is multiplied through by the array count.
The reciprocal budget `2 m⁻¹⁰` allows `m⁻¹⁰` each for rows and passwords. -/
theorem sum_bernProb_no_tree_lt
    (I : Finset J) (R : Finset ι) (G : (∀ a, V a) → Prop)
    (enable : (∀ a, V a) → Finset ι → A → Bool)
    (test : J → (∀ a, V a) → Finset ι → Bool) (F : J → Finset ι → Finset (Term V))
    {m : ℕ} (hm : 4 ≤ m) (hR : #R ≤ 2 ^ m) (hI : #I ≤ 2 ^ (2 * m))
    (hsmall : ∑ a, (Fintype.card (V a) : ℝ)⁻¹ ≤ 2 * ((m : ℝ) ^ 10)⁻¹)
    (hw : ∀ i ∈ I, ∀ T ⊆ R, #T ≤ m → ∀ t ∈ F i T, #t.pos + #t.neg ≤ m ^ 2)
    (hc : ∀ i ∈ I, ∀ T ⊆ R, #T ≤ m → ∀ t ∈ F i T, Disjoint t.pos t.neg)
    (hTest : ∀ i ∈ I, ∀ T ⊆ R, #T ≤ m → ∀ X Y, T ⊆ Y → Y ⊆ R →
      (test i X Y = true ↔ ∃ t ∈ F i T, t.Holds X (enable X Y)))
    (hReject : ∀ i ∈ I, ∀ T ⊆ R, #T ≤ m → ∀ X, test i X T = false →
      ∀ t ∈ F i T, t.Active X → (t.hits X).Nonempty)
    (hfix : ∀ X Y, Y ⊆ R → ∀ a v, enable X Y a = false →
      enable (Function.update X a v) Y = enable X Y)
    (hG : ∀ X, G X → ∀ i ∈ I, ∀ T ⊆ R, #T ≤ m → ∀ t ∈ F i T, ∀ a ∈ t.addresses,
      ∃ q : DecisionTree ι Bool, q.depth ≤ m ∧
        q.Computes (fun x => enable X (R.filter fun j => x j) a)) :
    (∑ X, bernProb R ((m : ℝ) ^ 60)⁻¹ (fun S => G X ∧ ∃ i ∈ I,
      ¬ ∃ t : DecisionTree ι Bool, t.depth ≤ m ∧
        t.Computes (fun y => test i X (S.filter fun j => y j)))) <
      Fintype.card (∀ a, V a) * (1 / 2 : ℝ) ^ m := by
  classical
  have hm2 : 2 ≤ m := by omega
  have hm0 : 0 < m := by omega
  let p := ((m : ℝ) ^ 30)⁻¹
  have hp0 : 0 ≤ p := by unfold p; positivity
  have hp : p ≤ 1 / 2 := retention_le_half hm2
  have hbase (i : J) (hi : i ∈ I) (X Y) (hY : Y ⊆ R) :=
    hTest i hi ∅ (empty_subset _) (Nat.zero_le _) X Y (empty_subset _) hY
  have hcard (a : A) : 1 ≤ 2 * ((m : ℝ) ^ 10)⁻¹ * (Fintype.card (V a) : ℝ) := by
    apply (inv_le_iff_one_le_mul₀ (by positivity)).mp
    exact (single_le_sum (f := fun b => (Fintype.card (V b) : ℝ)⁻¹)
      (fun _ _ => by positivity) (mem_univ a)).trans hsmall
  have hscale : ((m : ℝ) ^ 60)⁻¹ = p * p := retention_eq_mul m
  rw [hscale]
  refine lt_of_le_of_lt (DecisionTree.sum_bernProb_exists_no_tree_le I test R G m (m ^ 3)
    (m ^ 2 * m) hR (by positivity) ?_ hp0 hp (ε := 4 * (1 / 2) ^ (m ^ 3)) ?_) ?_
  · intro i hi X hg
    exact exists_certificate_of_enablement_trees (F i ∅) X R (enable X) (test i X)
      (hw i hi ∅ (empty_subset _) (Nat.zero_le _)) (hbase i hi X)
      (hG X hg i hi ∅ (empty_subset _) (Nat.zero_le _))
  · intro i hi T hT hTm B hB
    refine card_large_extension_le (F i T) R T hT enable (test i) (m ^ 2) m (m ^ 3)
      (by positivity) (hw i hi T hT hTm) (hc i hi T hT hTm) (hTest i hi T hT hTm)
      (hReject i hi T hT hTm) ?_ ?_ hcard ?_ hp0 (by linarith) ?_ B ?_
    · intro X Y hY a v ha
      have he := hfix X Y hY a v ha
      refine ⟨he, Bool.eq_iff_iff.mpr ?_⟩
      rw [hbase i hi _ _ hY, hbase i hi X _ hY, he]
      simp only [holds_update_disabled _ X _ a v ha]
    · simpa only [Nat.cast_pow] using counting_budget_le hm hsmall
    · simpa only [Nat.cast_pow] using invisible_probability_le hm
    · simpa only [Nat.cast_pow, p] using trial_interference_le hm2
    · intro X hX
      exact ⟨hG X (hB X hX).1 i hi T hT hTm, (hB X hX).2⟩
  · rw [mul_assoc]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    have hc' : m ^ 2 * m ≤ m ^ 3 := by rw [← pow_succ]
    simpa only [Nat.cast_pow, p] using restriction_failure_lt hm hI hc'
      (ε := 4 * (1 / 2 : ℝ) ^ (m ^ 3)) le_rfl

end Cslib.Complexity.HiddenValues
