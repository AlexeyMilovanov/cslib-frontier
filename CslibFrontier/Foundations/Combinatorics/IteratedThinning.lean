/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.BernoulliSubset

/-!
# Iterated Bernoulli thinning

At each stage a fresh sample retains each remaining coordinate independently with
probability `p`. The stage predicate may depend both on the current sample and on a fixed
array `x` from a finite type. Each one-step estimate sums over all arrays for a fixed
input set. Averaging this estimate over the preceding sample preserves the original
array law, even when earlier successes give information about the array.

## Main results

* `Cslib.Combinatorics.BernoulliSubset.sum_bernProb_failure_le` adds the stage error
  bounds for the final sample with retention probability `p ^ k`.
* `Cslib.Combinatorics.BernoulliSubset.exists_good_of_bernProb_lt` finds a successful
  array and sample satisfying a survival event of probability above the total error.
-/

public section

namespace Cslib.Combinatorics.BernoulliSubset

open Finset

variable {ι X : Type*} [Fintype X]

private theorem bernExpect_at_one (R : Finset ι) (f : Finset ι → ℝ) :
    bernExpect R 1 f = f R := by
  classical
  induction R using Finset.induction generalizing f with
  | empty => simp
  | insert x R hx ih => simp [bernExpect_insert hx, ih]

variable (R : Finset ι) (G : ℕ → X → Finset ι → Prop) (k : ℕ)
    {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hinit : ∀ x, G 0 x R)
    (hstep : ∀ j < k, ∀ S ⊆ R,
      (∑ x, bernProb S p (fun T => G j x S ∧ ¬ G (j + 1) x T)) ≤ Fintype.card X * ε)

include hp0 hp1 hinit hstep

/-- After `k` stages the failure mass summed over the entire array space is at most
`k` times the one-step error budget. The transition bound is needed only for failures
immediately following a successful stage. -/
theorem sum_bernProb_failure_le :
    (∑ x, bernProb R (p ^ k) (fun T => ¬ G k x T)) ≤ k * (Fintype.card X : ℝ) * ε := by
  classical
  induction k with
  | zero =>
    simp [bernProb, bernExpect_at_one, hinit]
  | succ k ih =>
    let loss (x : X) (S : Finset ι) := bernProb S p (fun T => G k x S ∧ ¬ G (k + 1) x T)
    have h0 := pow_nonneg hp0 k
    have h1 := pow_le_one₀ hp0 hp1 (n := k)
    have bound (x : X) : bernProb R (p ^ (k + 1)) (fun T => ¬ G (k + 1) x T) ≤
        bernProb R (p ^ k) (fun S => ¬ G k x S) + bernExpect R (p ^ k) (loss x) := by
      calc
        _ = bernExpect R (p ^ k) (fun S => bernProb S p (fun T => ¬ G (k + 1) x T)) := by
          rw [pow_succ]
          exact (bernExpect_comp _ _ _ _).symm
        _ ≤ _ := by
          conv_rhs =>
            lhs
            unfold bernProb
          rw [← bernExpect_add]
          refine bernExpect_le_bernExpect h0 h1 fun S _ => ?_
          by_cases h : G k x S
          · simp [loss, h]
          · simpa [loss, h] using bernProb_le_one S hp0 hp1 (fun T => ¬ G (k + 1) x T)
    have hprior := ih fun j hj => hstep j (Nat.lt_succ_of_lt hj)
    have hfresh : bernExpect R (p ^ k) (fun S => ∑ x, loss x S) ≤ Fintype.card X * ε :=
      (bernExpect_le_bernExpect h0 h1 (hstep k k.lt_succ_self)).trans_eq (bernExpect_const _ _ _)
    refine (sum_le_sum (s := univ) (fun x _ => bound x)).trans ?_
    rw [sum_add_distrib, ← bernExpect_sum, Nat.cast_succ, add_mul, one_mul, add_mul]
    exact add_le_add hprior hfresh

/-- A survival event more likely than the cumulative error occurs for some final sample
on which the stage predicate holds for at least one array. -/
theorem exists_good_of_bernProb_lt [Nonempty X] (survives : Finset ι → Prop)
    (hmargin : (k : ℝ) * ε < bernProb R (p ^ k) survives) :
    ∃ x, ∃ T ⊆ R, G k x T ∧ survives T := by
  by_contra hn
  have hbad (x : X) : bernProb R (p ^ k) survives ≤
      bernProb R (p ^ k) (fun T => ¬ G k x T) :=
    bernProb_mono (pow_nonneg hp0 _) (pow_le_one₀ hp0 hp1) fun T hT hs hg =>
      hn ⟨x, T, hT, hg, hs⟩
  have h := (sum_le_sum (s := univ) (fun x _ => hbad x)).trans
    (sum_bernProb_failure_le R G k hp0 hp1 hinit hstep)
  rw [sum_const, nsmul_eq_mul, card_univ, mul_comm (k : ℝ), mul_assoc] at h
  exact hmargin.not_ge (le_of_mul_le_mul_left h (Nat.cast_pos.mpr Fintype.card_pos))

end Cslib.Combinatorics.BernoulliSubset
