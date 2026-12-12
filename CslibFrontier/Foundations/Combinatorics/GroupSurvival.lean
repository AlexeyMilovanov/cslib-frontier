/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.BernoulliSubset
import CslibFrontier.Foundations.Combinatorics.IteratedThinning

/-!
# Group sizes after Bernoulli thinning

The lower tail estimate for the size of one Bernoulli sample applies to its intersection
with any fixed group of coordinates. A union bound over groups combines with the total
stage error to guarantee a successful sample with enough survivors in every group.
The groups may overlap.

## Main results

* `Cslib.Combinatorics.BernoulliSubset.bernProb_card_inter_lt_half` bounds the probability
  that one group retains fewer than half its expected number of coordinates.
* `Cslib.Combinatorics.BernoulliSubset.bernProb_exists_card_inter_lt_half` gives the
  corresponding bound for any finite family of groups.
* `Cslib.Combinatorics.BernoulliSubset.exists_good_of_group_bounds` combines the group
  bounds and an iterated estimate for a predicate depending on an array.
-/

public section

namespace Cslib.Combinatorics.BernoulliSubset

open Finset

variable {ι J X : Type*} [DecidableEq ι] {R W : Finset ι} {p : ℝ}

private theorem bernProb_inter (hW : W ⊆ R) (p : ℝ) (P : Finset ι → Prop) :
    bernProb R p (fun S => P (S ∩ W)) = bernProb W p P := by
  classical
  exact bernExpect_of_subset hW p (fun S => if P S then (1 : ℝ) else 0)

/-- A fixed nonempty group retains fewer than half its expected number of coordinates
with probability at most four divided by that expectation. -/
theorem bernProb_card_inter_lt_half (hW : W ⊆ R) (hne : W.Nonempty)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    bernProb R p (fun S => (#(S ∩ W) : ℝ) < p * #W / 2) ≤ 4 / (p * #W) := by
  rw [mul_comm p, bernProb_inter hW p (fun S => (#S : ℝ) < #W * p / 2)]
  exact bernProb_card_lt_half W hp0 hp1 (card_pos.mpr hne)

/-- Union bound on the event that at least one group falls below half its expected size. -/
theorem bernProb_exists_card_inter_lt_half (I : Finset J) (W : J → Finset ι)
    (hW : ∀ i ∈ I, W i ⊆ R ∧ (W i).Nonempty) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    bernProb R p (fun S => ∃ i ∈ I, (#(S ∩ W i) : ℝ) < p * #(W i) / 2) ≤
      ∑ i ∈ I, 4 / (p * #(W i)) :=
  (bernProb_exists_le I R hp0.le hp1 (fun i S => (#(S ∩ W i) : ℝ) < p * #(W i) / 2)).trans
    (sum_le_sum fun i hi => bernProb_card_inter_lt_half (hW i hi).1 (hW i hi).2 hp0 hp1)

/-- If stage errors and group failure bounds sum to less than one, some array and final
sample satisfy the last predicate with at least half the expected survivors in each group. -/
theorem exists_good_of_group_bounds [Fintype X] [Nonempty X]
    (R : Finset ι) (G : ℕ → X → Finset ι → Prop) (k : ℕ)
    {ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hinit : ∀ x, G 0 x R)
    (hstep : ∀ j < k, ∀ S ⊆ R,
      (∑ x, bernProb S p (fun T => G j x S ∧ ¬ G (j + 1) x T)) ≤ Fintype.card X * ε)
    (I : Finset J) (W : J → Finset ι) (hW : ∀ i ∈ I, W i ⊆ R ∧ (W i).Nonempty)
    (hmargin : k * ε + (∑ i ∈ I, 4 / (p ^ k * #(W i))) < 1) :
    ∃ x, ∃ T ⊆ R, G k x T ∧ ∀ i ∈ I, p ^ k * #(W i) / 2 ≤ (#(T ∩ W i) : ℝ) := by
  let bad (S : Finset ι) := ∃ i ∈ I, (#(S ∩ W i) : ℝ) < p ^ k * #(W i) / 2
  have hb : bernProb R (p ^ k) bad ≤ ∑ i ∈ I, 4 / (p ^ k * #(W i)) :=
    bernProb_exists_card_inter_lt_half I W hW (pow_pos hp0 _) (pow_le_one₀ hp0.le hp1)
  have hm : (k : ℝ) * ε < bernProb R (p ^ k) (fun S => ¬ bad S) := by
    rw [bernProb_compl]
    exact lt_sub_iff_add_lt.mpr ((add_le_add_right hb _).trans_lt hmargin)
  obtain ⟨x, T, hT, hg, hs⟩ :=
    exists_good_of_bernProb_lt R G k hp0.le hp1 hinit hstep _ hm
  exact ⟨x, T, hT, hg, fun i hi => le_of_not_gt fun h => hs ⟨i, hi, h⟩⟩

end Cslib.Combinatorics.BernoulliSubset
