/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.LogisticMeasure

/-!
# Averaging strict indicators over midpoint biases

The fraction of equally spaced midpoints below a scalar approximates the fraction of the
whole interval below it, including ties at a midpoint and values outside the interval.
The mean-square error for a standard logistic variable is used in the pairing estimate
of [OpenAI2026HamiltonianPermanent, Section 10.3].

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 10.3, derivation of Equation (10.3)][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset MeasureTheory

namespace Cslib.Logistic

/-- The rounded position from counting the midpoints of `n` successive cells of width `d`
strictly below `x`, starting at `a`. -/
@[expose] noncomputable def midpointRound (a d : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  a + ∑ i ∈ range n, if a + (i + 1 / 2 : ℝ) * d < x then d else 0

private theorem midpointRound_full {a d x : ℝ} (hd : 0 ≤ d) {n : ℕ}
    (hx : a + (n - 1 / 2 : ℝ) * d < x) : midpointRound a d n x = a + n * d := by
  have heq (i : ℕ) (hi : i ∈ range n) : a + (i + 1 / 2 : ℝ) * d < x := by
    have h : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast mem_range.mp hi
    push_cast at h
    have h' : (i + 1 / 2 : ℝ) ≤ n - 1 / 2 := by linarith
    exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_right h' hd) _) hx
  unfold midpointRound
  rw [sum_congr rfl (fun i hi => ite_eq_left (heq i hi))]
  simp

/-- Midpoint rounding has error at most half a mesh width throughout the clipped interval. -/
theorem abs_midpointRound_sub_clamp_le {a d : ℝ} (hd : 0 ≤ d) (n : ℕ) (x : ℝ) :
    |midpointRound a d n x - max a (min x (a + n * d))| ≤ d / 2 := by
  induction n with
  | zero => simpa [midpointRound] using (show 0 ≤ d / 2 by positivity)
  | succ n ih =>
    by_cases hx : a + (n + 1 / 2 : ℝ) * d < x
    · have h := midpointRound_full (n := n + 1) hd (x := x) (a := a) (by push_cast; linarith)
      rw [h, Nat.cast_succ]
      have hax : a ≤ x := by nlinarith [mul_nonneg (Nat.cast_nonneg n) hd]
      have htop : a ≤ a + (n + 1 : ℝ) * d := le_add_of_nonneg_right (by positivity)
      rw [max_eq_right (le_min hax htop)]
      rcases le_total x (a + (n + 1 : ℝ) * d) with hl | hl
      · rw [min_eq_left hl, abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right hl, sub_self, abs_zero]
        positivity
    · have same : midpointRound a d (n + 1) x = midpointRound a d n x := by
        simp only [midpointRound, sum_range_succ, ite_eq_right hx, add_zero]
      rw [same, Nat.cast_succ]
      by_cases htop : a + n * d < x
      · rw [midpointRound_full hd (by nlinarith : a + (n - 1 / 2 : ℝ) * d < x)]
        have hax : a ≤ x := by nlinarith [mul_nonneg (Nat.cast_nonneg n) hd]
        have hupper : x ≤ a + (n + 1 : ℝ) * d := by linarith [le_of_not_gt hx]
        rw [min_eq_left hupper, max_eq_right hax, abs_of_nonpos (by linarith)]
        linarith [le_of_not_gt hx]
      · have hupper : x ≤ a + (n + 1 : ℝ) * d := by linarith [le_of_not_gt htop]
        simpa only [min_eq_left (le_of_not_gt htop), min_eq_left hupper] using ih

/-- For a centered threshold and a symmetric bias window, the unbounded scalar adds only its
excess beyond half the window to the pointwise rounding error. -/
theorem abs_midpointRound_sub_le {M s : ℝ} (hs : |s| ≤ M / 2) {q : ℕ}
    (hq : 0 < q) (x : ℝ) :
    |midpointRound (s - M) (2 * M / q) q x - x| ≤ M / q + max 0 (|x| - M / 2) := by
  have hM : 0 ≤ M := by linarith [abs_nonneg s]
  have hQ : (q : ℝ) ≠ 0 := by positivity
  have h := abs_midpointRound_sub_clamp_le (a := s - M) (by positivity : 0 ≤ 2 * M / q) q x
  have he : s - M + q * (2 * M / q) = s + M := by field_simp; ring
  rw [he, show 2 * M / q / 2 = M / q by ring] at h
  refine (abs_sub_le _ (max (s - M) (min x (s + M))) _).trans (add_le_add h ?_)
  rcases abs_le.mp hs with ⟨hs₁, hs₂⟩
  by_cases hlo : x ≤ s - M
  · rw [max_eq_left ((min_le_left _ _).trans hlo), abs_of_nonneg (by linarith)]
    exact le_max_of_le_right (by linarith [neg_abs_le x])
  by_cases hhi : s + M ≤ x
  · rw [min_eq_right hhi, max_eq_right (by linarith), abs_of_nonpos (by linarith)]
    exact le_max_of_le_right (by linarith [le_abs_self x])
  · simp [min_eq_left (le_of_not_ge hhi), max_eq_right (le_of_not_ge hlo)]

private theorem memLp_midpointRound (a d : ℝ) (q : ℕ) :
    MemLp (midpointRound a d q) 2 measure := by
  apply (memLp_const a).add
  apply memLp_finsetSum
  intro i _
  have h := (memLp_const (μ := measure) (p := 2) d).indicator
    (measurableSet_Ioi (a := a + (i + 1 / 2 : ℝ) * d)).nullMeasurableSet
  refine h.ae_eq (.of_forall fun x => ?_)
  simp [Set.indicator]

/-- The squared rounding error under a standard logistic law. -/
theorem integral_sq_round_error {M s : ℝ} (hs : |s| ≤ M / 2) {q : ℕ}
    (hq : 0 < q) :
    ∫ x, (midpointRound (s - M) (2 * M / q) q x - x) ^ 2 ∂measure ≤
      2 * (M / q) ^ 2 + 8 * Real.exp (-(M / 2)) := by
  let u := fun x : ℝ => max 0 (|x| - M / 2)
  have hut := lintegral_sq_excess_le (M / 2)
  have hui : Integrable (fun x => u x ^ 2) measure :=
    (lintegral_ofReal_ne_top_iff_integrable (by dsimp [u]; fun_prop)
      (.of_forall fun _ => sq_nonneg _)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hut)
  have hu : ∫ x, u x ^ 2 ∂measure ≤ 4 * Real.exp (-(M / 2)) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hui (.of_forall fun _ => sq_nonneg _)]
    exact hut
  have he := ((memLp_midpointRound (s - M) (2 * M / q) q).sub memLp_id).integrable_sq
  calc
    _ ≤ ∫ x, 2 * (M / q) ^ 2 + 2 * u x ^ 2 ∂measure := by
      apply integral_mono he ((integrable_const _).add (hui.const_mul 2))
      intro x
      have hb := abs_midpointRound_sub_le hs hq x
      change _ ≤ _ + u x at hb
      have hsq := mul_self_le_mul_self (abs_nonneg _) hb
      change (midpointRound (s - M) (2 * M / q) q x - x) ^ 2 ≤ 2 * (M / q) ^ 2 + 2 * u x ^ 2
      nlinarith [sq_abs (midpointRound (s - M) (2 * M / q) q x - x), sq_nonneg (M / q - u x)]
    _ ≤ _ := by
      rw [integral_add (integrable_const _) (hui.const_mul 2),
        integral_const_mul 2 (fun x => u x ^ 2), integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      linarith

/-- At the manuscript's window size, the exponentially small term in the centered pairing
bound is at most `N⁻¹⁰`. -/
theorem truncation_error_le_inv_pow {N : ℕ} (hN : 2 ≤ N) {M : ℝ}
    (hM : 100 * Real.log N ≤ M) : 2 * Real.exp (-(M / 4)) / M ≤ 1 / (N : ℝ) ^ 10 := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by linarith
  have hl : 1 / 2 ≤ Real.log N := by
    have h := (Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)).trans
      (Real.log_le_log (by norm_num) hn)
    norm_num at h
    exact h
  have hm : 2 ≤ M := by linarith
  have he : Real.exp (-(M / 4)) ≤ 1 / (N : ℝ) ^ 10 := by
    rw [← Real.exp_log hp, ← Real.exp_natCast_mul, one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  calc
    _ ≤ Real.exp (-(M / 4)) := (div_le_iff₀ (by linarith)).mpr (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hm) (Real.exp_pos (-(M / 4))).le])
    _ ≤ _ := he

end Cslib.Logistic
