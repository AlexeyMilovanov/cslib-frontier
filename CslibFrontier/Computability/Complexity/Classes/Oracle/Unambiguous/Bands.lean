/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Window
public import CslibFrontier.Computability.DecisionTree.Basic
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.RankCounts
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.MachineRestriction
import CslibFrontier.Foundations.Combinatorics.GroupSurvival
import Mathlib.Tactic.Linarith

/-!
# Restricting the password oracle one rank interval at a time

Initially every affordable address is a row. One application of the machine restriction
lemma squares the horizon of the affordable addresses. After reaching the clock bound
a final application removes the innermost quantifier of the candidate. Sampling is
independent of the hidden values throughout, even on failure.
-/

public section

namespace Cslib.Complexity.PasswordOracle

open Finset HiddenValues Combinatorics.BernoulliSubset

variable {ι J K : Type} {W : ι → Type} {n m : ℕ}

private def Shallow (R : Finset ι) (m : ℕ) (g : Finset ι → Bool) : Prop :=
  ∃ q : DecisionTree ι Bool, q.depth ≤ m ∧ q.Computes (fun x => g (R.filter fun i => x i))

private def Ready (b : ℕ → Block) (f : (Σ i, W i) → List Bool) (pol : Bool)
    (u : ℕ) (X : Choices W n m) (R : Finset ι) : Prop :=
  ∀ a, affordable u a → Shallow R m fun Y => enabled b f pol X Y a

variable (b : ℕ → Block) (f : (Σ i, W i) → List Bool) (pol : Bool)

private theorem row_tree (X : Choices W n m) (R : Finset ι) (i : ι) (hm : 1 ≤ m) :
    Shallow R m fun Y => enabled b f pol X Y (.inl i) := by
  classical
  refine ⟨.node i (.leaf true) (.leaf (decide (i ∉ R))), hm, fun x => ?_⟩
  cases h : x i <;> simp [DecisionTree.eval, h, enabled]

variable [Fintype ι] [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]

open Classical in
/-- A family with clock `m` loses its innermost existential quantifier after `d+1`
restrictions if `m ≤ n^(2^d)`. Each prescribed group retains half its expected size. -/
theorem exists_stage_reduction [DecidableEq ι] (hf : Function.Injective f)
    (I : Finset J) (test : J → Choices W n m → Finset ι → Bool)
    (hpath : ∀ i ∈ I, HasPath (fun X Y => oracle (stage b f pol X Y)) (test i) m)
    (hn : 4 ≤ n) (hnm : n ≤ m) (hmax : m ≤ 2 ^ n) {d : ℕ} (hd : m ≤ n ^ (2 ^ d))
    (hR : Fintype.card ι ≤ 2 ^ m) (hI : #I ≤ 2 ^ (2 * m))
    (hrow : (∑ i, (Fintype.card (W i) : ℝ)⁻¹) ≤ ((m : ℝ) ^ 10)⁻¹)
    (L : Finset K) (group : K → Finset ι) (hne : ∀ j ∈ L, (group j).Nonempty)
    (hmargin : ((d : ℝ) + 1) * (1 / 2) ^ m +
      (∑ j ∈ L, 4 / ((((m : ℝ) ^ 60)⁻¹) ^ (d + 1) * #(group j))) < 1) :
    ∃ (X : Choices W n m) (S : Finset ι),
      (∀ j ∈ L, (((m : ℝ) ^ 60)⁻¹) ^ (d + 1) * #(group j) / 2 ≤ (#(S ∩ group j) : ℝ)) ∧
      ∀ i ∈ I, ∃ t : DecisionTree ι Bool, t.depth ≤ m ∧
        t.Computes (fun y => test i X (S.filter fun a => y a)) := by
  let p := ((m : ℝ) ^ 60)⁻¹
  have hm := hn.trans hnm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hp0 : 0 < p := by unfold p; positivity
  have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm')
  let u := fun j : ℕ => min m (n ^ (2 ^ j))
  let G (j : ℕ) (X : Choices W n m) (R : Finset ι) :=
    if j ≤ d then Ready b f pol (u j) X R else ∀ i ∈ I, Shallow R m (test i X)
  have hinit (X) : G 0 X univ := by
    simp only [G, ite_eq_left (Nat.zero_le _), u, pow_zero, pow_one, min_eq_right hnm]
    rintro (i | a) ha
    · exact row_tree _ _ _ _ _ _ (by omega)
    change 3 * rank a.val.1 a.val.2 ^ 2 ≤ n at ha
    have := a.property.1
    nlinarith
  have hstep (j : ℕ) (hj : j < d + 1) (R : Finset ι) (_ : R ⊆ univ) :
      ∑ X, bernProb R p (fun S => G j X R ∧ ¬ G (j+1) X S) ≤
        Fintype.card (Choices W n m) * (1 / 2 : ℝ) ^ m := by
    have hu : u j ≤ m := min_le_left _ _
    have hG (X) (hx : G j X R) : Ready b f pol (u j) X R := by
      simpa only [G, ite_eq_left (show j ≤ d by omega)] using hx
    have hbound := R.card_le_univ.trans hR
    have hr := ranked_stage (n := n) b f pol hf hu
    have hsmall := value_reciprocal_sum_le W hn hnm hmax hrow
    by_cases h : j < d
    · let A := univ.filter fun a : Instance n m => 3 * rank a.val.1 a.val.2 ^ 2 ≤ u (j+1)
      have hA : #A ≤ 2 ^ (2*m) :=
        A.card_le_univ.trans ((card_instance_le n m).trans
          (Nat.pow_le_pow_right (by omega) (by omega)))
      have hcost (a) (ha : a ∈ A) : rank a.val.1 a.val.2 ≤ u j := by
        have hle := (mem_filter.mp ha).2
        have hpow : n ^ (2 ^ (j+1)) = (n ^ (2 ^ j)) ^ 2 := by rw [pow_succ 2, pow_mul]
        apply le_min a.property.2
        have h' := hle.trans (min_le_right _ _)
        rw [hpow] at h'
        by_contra! hlt
        have := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
        omega
      have hb := sum_bernProb_ranked_no_tree_lt A R (G j · R) _ _ _
        (fun a X Y => enabled b f pol X Y (.inr a)) hm hu hbound hA hsmall hr
        (fun a ha => hasPath_enabled b f pol a (hcost a ha))
        (fun X Y _ => enabled_update b f pol X Y) hG
      refine le_trans (sum_le_sum fun X _ => bernProb_mono hp0.le hp1 ?_) hb.le
      rintro S _ ⟨hx, hbad⟩
      refine ⟨hx, ?_⟩
      by_contra! hgood
      apply hbad
      simp only [G, ite_eq_left (show j + 1 ≤ d by omega)]
      rintro (i | a) ha
      · exact row_tree _ _ _ _ _ _ (by omega)
      exact hgood a (mem_filter.mpr ⟨mem_univ _, ha⟩)
    have heq : u j = m := by rw [show j = d by omega]; exact min_eq_left hd
    rw [heq] at hr hG
    have hb := sum_bernProb_ranked_no_tree_lt I R (G j · R) _ _ _ test hm le_rfl hbound hI
      hsmall hr hpath (fun X Y _ => enabled_update b f pol X Y) hG
    refine le_trans (sum_le_sum fun X _ => bernProb_mono hp0.le hp1 ?_) hb.le
    rintro S _ ⟨hx, hbad⟩
    refine ⟨hx, ?_⟩
    simpa only [G, ite_eq_right (show ¬ j + 1 ≤ d by omega), not_forall, exists_prop, Shallow]
      using hbad
  obtain ⟨X, S, _, hg, hs⟩ := exists_good_of_group_bounds univ G (d + 1) hp0 hp1 hinit hstep
    L group (fun i hi => ⟨subset_univ _, hne i hi⟩)
    (by simpa only [Nat.cast_add, Nat.cast_one] using hmargin)
  exact ⟨X, S, hs, by simpa only [G, ite_eq_right (Nat.not_succ_le_self d), Shallow] using hg⟩

end Cslib.Complexity.PasswordOracle
