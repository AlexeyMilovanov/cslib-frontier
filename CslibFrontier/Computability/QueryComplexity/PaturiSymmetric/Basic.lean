/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Algebra.BigOperators.Intervals
import CslibFrontier.Foundations.Analysis.SpecialFunctions.FejerKernel
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# One-sided Fejér-bump polynomial on the Chebyshev grid

This module constructs the one-sided Fejér-bump polynomial interpolant `leftBumpPoly` of degree
at most `r - 1` on the Chebyshev grid `1 - 2 * j / n` (`0 ≤ j ≤ n`), together with grid-angle
separation and `∑ d⁻²` Fejér-kernel tail leakage bounds needed for Paturi's approximate-degree
upper bound (`CslibFrontier.Computability.QueryComplexity.PaturiSymmetric`).

## Main definitions

* `Cslib.QueryComplexity.PaturiSymmetric.leftBumpPoly`: one-sided Fejér-bump polynomial
  interpolating weights `w : ℕ → ℝ` on the first `Γ` Chebyshev nodes `1 - 2 * m / n`.

## Main results

* `Cslib.QueryComplexity.PaturiSymmetric.natDegree_leftBumpPoly_le`: degree bound
  `(leftBumpPoly r n Γ w).natDegree ≤ r - 1`.
* `Cslib.QueryComplexity.PaturiSymmetric.leftBumpPoly_error_le`: `60 * n * Γ / r ^ 2`
  pointwise approximation error bound at every grid node `1 - 2 * j / n` (`j ≤ n`).
-/

namespace Cslib.QueryComplexity.PaturiSymmetric

open scoped BigOperators
open Finset Polynomial Real

/-! ### Grid Angles and Fejér Kernel Decay on the Chebyshev Grid -/

private noncomputable def gridAngle (n m : ℕ) : ℝ :=
  Real.arccos (1 - 2 * (m : ℝ) / (n : ℝ))

private theorem gridAngle_zero (n : ℕ) : gridAngle n 0 = 0 := by
  simp only [gridAngle, Nat.cast_zero, mul_zero, zero_div, sub_zero, Real.arccos_one]

private theorem gridAngle_nonneg (n m : ℕ) : 0 ≤ gridAngle n m := Real.arccos_nonneg _

private theorem gridAngle_le_pi (n m : ℕ) : gridAngle n m ≤ Real.pi := Real.arccos_le_pi _

private theorem cos_gridAngle {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) :
    Real.cos (gridAngle n m) = 1 - 2 * (m : ℝ) / (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact Real.cos_arccos
    (by linarith [(div_le_iff₀ hnpos).mpr (by cast_linarith only [hm] : 2 * (m : ℝ) ≤ 2 * (n : ℝ))])
    (by linarith [div_nonneg (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ)) hnpos.le])

private theorem gridAngle_mono {n a b : ℕ} (hab : a ≤ b) : gridAngle n a ≤ gridAngle n b := by
  have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  exact Real.arccos_le_arccos (by gcongr)

private theorem fejerKernel_le_ten_div {r : ℕ} (hr : 1 ≤ r) {t : ℝ}
    (ht0 : 0 < t) (htpi : t ≤ Real.pi) : fejerKernel r t ≤ 10 / ((r : ℝ) ^ 2 * t ^ 2) := by
  have hsin : t / Real.pi ≤ Real.sin (t / 2) := by
    linarith [Real.mul_le_sin (by linarith only [ht0])
      (by linarith only [htpi] : t / 2 ≤ Real.pi / 2),
      show 2 / Real.pi * (t / 2) = t / Real.pi by ring]
  have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have h := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    nlinarith only [h, Real.sin_sq_add_cos_sq (t / 2)]
  have hsq : t ^ 2 / 5 ≤ 1 - Real.cos t := by
    have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith only [Real.pi_pos, Real.pi_lt_d2]
    have h2 : t ^ 2 / 5 ≤ 2 * (t / Real.pi) ^ 2 := by
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by norm_num) (sq_pos_of_pos Real.pi_pos)]
      nlinarith only [hpi2, sq_nonneg t]
    nlinarith only [hsin, hcos, div_nonneg ht0.le Real.pi_pos.le, h2]
  have hpos : 0 < 1 - Real.cos t := lt_of_lt_of_le (by positivity) hsq
  have hrpos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  refine le_trans (fejerKernel_le_div hr hpos) ?_
  rw [div_le_div_iff₀ (mul_pos hrpos hpos) (mul_pos hrpos (sq_pos_of_pos ht0))]
  nlinarith only [hsq, hrpos]

private theorem fejerKernel_le_grid_decay {n Γ r d : ℕ} (hn : 0 < n) (hΓ : 1 ≤ Γ)
    (hr : 1 ≤ r) (hd : 1 ≤ d) {t : ℝ}
    (hlow : (d : ℝ) / Real.sqrt ((n : ℝ) * (Γ : ℝ)) ≤ t) (htpi : t ≤ Real.pi) :
    fejerKernel r t ≤ 10 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 * (1 / ((d : ℝ) ^ 2)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hΓpos : (0 : ℝ) < (Γ : ℝ) := by exact_mod_cast hΓ
  have hrpos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsq : (d : ℝ) ^ 2 / ((n : ℝ) * (Γ : ℝ)) ≤ t ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hlow 2
    rwa [div_pow, Real.sq_sqrt (by positivity)] at h1
  refine le_trans (fejerKernel_le_ten_div hr (lt_of_lt_of_le (by positivity) hlow) htpi) ?_
  rw [show 10 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 * (1 / ((d : ℝ) ^ 2)) =
      10 / ((r : ℝ) ^ 2 * ((d : ℝ) ^ 2 / ((n : ℝ) * (Γ : ℝ)))) by
    field_simp [hrpos.ne', hnpos.ne', hΓpos.ne', hdpos.ne']]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [hsq, hrpos])

private theorem gridAngle_le_pi_div_two {n m : ℕ} (hn : 0 < n) (hm : 2 * m ≤ n) :
    gridAngle n m ≤ Real.pi / 2 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [← Real.arccos_zero]
  exact Real.arccos_le_arccos (sub_nonneg.mpr ((div_le_one hnpos).mpr (by exact_mod_cast hm)))

private theorem arccos_grid_sep {n Γ a b : ℕ} (hΓ : 1 ≤ Γ) (hΓn : 16 * Γ ≤ n)
    (hab : a < b) (hbΓ : b ≤ Γ) :
    ((b : ℝ) - (a : ℝ)) / Real.sqrt ((n : ℝ) * (Γ : ℝ)) ≤ gridAngle n b - gridAngle n a := by
  have hn : 0 < n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hΓpos : (0 : ℝ) < (Γ : ℝ) := by exact_mod_cast hΓ
  have hθab : gridAngle n a ≤ gridAngle n b := gridAngle_mono (le_of_lt hab)
  have hcos_diff : 2 * ((b : ℝ) - (a : ℝ)) / (n : ℝ) =
      2 * Real.sin ((gridAngle n a + gridAngle n b) / 2) *
        Real.sin ((gridAngle n b - gridAngle n a) / 2) := by
    have hcos : 2 * ((b : ℝ) - (a : ℝ)) / (n : ℝ) =
        Real.cos (gridAngle n a) - Real.cos (gridAngle n b) := by
      rw [cos_gridAngle hn (by omega), cos_gridAngle hn (by omega)]
      ring
    rw [hcos, Real.cos_sub_cos,
      show (gridAngle n a - gridAngle n b) / 2 = -((gridAngle n b - gridAngle n a) / 2) by ring,
      Real.sin_neg]
    ring
  have hsin1 := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [gridAngle_nonneg n a, gridAngle_nonneg n b, Real.pi_pos])
    (gridAngle_le_pi_div_two hn (by omega))
    (by linarith only [hθab] : (gridAngle n a + gridAngle n b) / 2 ≤ gridAngle n b)
  have hsinb : Real.sin (gridAngle n b) ≤ 2 * Real.sqrt ((Γ : ℝ) / (n : ℝ)) := by
    rw [gridAngle, Real.sin_arccos]
    have hbr : (b : ℝ) / (n : ℝ) ≤ (Γ : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hbΓ) hnpos.le
    have h1 : 1 - (1 - 2 * (b : ℝ) / (n : ℝ)) ^ 2 ≤ 4 * ((Γ : ℝ) / (n : ℝ)) := by
      have hrew : 2 * (b : ℝ) / (n : ℝ) = 2 * ((b : ℝ) / (n : ℝ)) := by ring
      nlinarith only [hbr, hrew, sq_nonneg ((b : ℝ) / (n : ℝ))]
    refine (Real.sqrt_le_sqrt h1).trans ?_
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbound : 2 * ((b : ℝ) - (a : ℝ)) / (n : ℝ) ≤
      2 * Real.sqrt ((Γ : ℝ) / (n : ℝ)) * (gridAngle n b - gridAngle n a) := by
    have hmul := mul_le_mul (hsin1.trans hsinb)
      (Real.sin_le (by linarith only [hθab] : 0 ≤ (gridAngle n b - gridAngle n a) / 2))
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hθab])
        (by linarith only [gridAngle_nonneg n a, gridAngle_le_pi n b, Real.pi_pos]))
      (by positivity)
    rw [hcos_diff, mul_assoc (2 : ℝ), mul_assoc (2 : ℝ)]
    linarith only [hmul, show 2 * Real.sqrt ((Γ : ℝ) / (n : ℝ)) *
      ((gridAngle n b - gridAngle n a) / 2) =
      Real.sqrt ((Γ : ℝ) / (n : ℝ)) * (gridAngle n b - gridAngle n a) by ring]
  have hsq_id : Real.sqrt ((Γ : ℝ) / (n : ℝ)) * (n : ℝ) = Real.sqrt ((n : ℝ) * (Γ : ℝ)) := by
    rw [Real.sqrt_div hΓpos.le, Real.sqrt_mul hnpos.le]
    field_simp [(Real.sqrt_pos.mpr hnpos).ne']
    rw [Real.sq_sqrt hnpos.le]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hnpos hΓpos)), ← hsq_id]
  have hmul := mul_le_mul_of_nonneg_right hbound hnpos.le
  rw [div_mul_cancel₀ _ hnpos.ne'] at hmul
  linarith only [hmul]

private theorem fejerKernel_grid_diff_le {n Γ r a b j : ℕ} (hΓ : 1 ≤ Γ) (hΓn : 16 * Γ ≤ n)
    (hr : 1 ≤ r) (hab : a < b) (hbΓ : b ≤ Γ) (hbj : b ≤ j) :
    fejerKernel r (gridAngle n j - gridAngle n a) ≤
      10 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 * (1 / (((b - a : ℕ) : ℝ) ^ 2)) :=
  fejerKernel_le_grid_decay (by omega) hΓ hr (by omega)
    (by
      rw [Nat.cast_sub (le_of_lt hab)]
      linarith only [arccos_grid_sep hΓ hΓn hab hbΓ, gridAngle_mono (n := n) hbj])
    (by linarith only [gridAngle_le_pi n j, gridAngle_nonneg n a])

private theorem sum_inv_sq_reindexed_le {s : Finset ℕ} {g : ℕ → ℕ}
    (hinj : ∀ a ∈ s, ∀ b ∈ s, g a = g b → a = b) (hpos : ∀ a ∈ s, 1 ≤ g a) {C : ℝ} (hC : 0 ≤ C) :
    ∑ m ∈ s, C * (1 / ((g m : ℝ) ^ 2)) ≤ 2 * C := by
  rw [← mul_sum, ← sum_image (f := fun d : ℕ => (1 : ℝ) / ((d : ℝ) ^ 2)) hinj, mul_comm 2 C]
  exact mul_le_mul_of_nonneg_left (sum_inv_sq_le_two fun d hd => by
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hd
    exact hpos m hm) hC

private theorem fejer_leakage_diff_sum_le {n Γ r j : ℕ} (hΓ : 1 ≤ Γ) (hΓn : 16 * Γ ≤ n)
    (hr : 1 ≤ r) :
    ∑ m ∈ (range Γ).erase j, fejerKernel r (gridAngle n j - gridAngle n m) ≤
      40 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 := by
  set C : ℝ := 10 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2
  have hCnn : 0 ≤ C := by positivity
  have h4C : 4 * C = 40 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 := by
    dsimp only [C]
    ring
  have hsub_le : ∀ {s : Finset ℕ} {k : ℕ}, (∀ m ∈ s, m < k) →
      ∑ m ∈ s, C * (1 / (((k - m : ℕ) : ℝ) ^ 2)) ≤ 2 * C := fun {s k} hlt =>
    sum_inv_sq_reindexed_le (g := fun m => k - m)
      (fun a ha b hb h => by
        have := hlt a ha
        have := hlt b hb
        omega)
      (fun a ha => by
        have := hlt a ha
        omega) hCnn
  by_cases hjΓ : j ≤ Γ
  · rw [← sum_filter_add_sum_filter_not ((range Γ).erase j) (· < j)]
    have hLo : ∑ m ∈ ((range Γ).erase j).filter (· < j),
        fejerKernel r (gridAngle n j - gridAngle n m) ≤ 2 * C :=
      (sum_le_sum fun m hm =>
        fejerKernel_grid_diff_le hΓ hΓn hr (mem_filter.mp hm).2 hjΓ le_rfl).trans
        (hsub_le fun m hm => (mem_filter.mp hm).2)
    have hHi : ∑ m ∈ ((range Γ).erase j).filter (fun m => ¬m < j),
        fejerKernel r (gridAngle n j - gridAngle n m) ≤ 2 * C :=
      (sum_le_sum fun m hm => by
        have hmem := mem_filter.mp hm
        have her := mem_erase.mp hmem.1
        rw [← fejerKernel_neg, neg_sub]
        exact fejerKernel_grid_diff_le hΓ hΓn hr (by omega)
          (le_of_lt (mem_range.mp her.2)) le_rfl).trans
        (sum_inv_sq_reindexed_le (g := fun m => m - j)
          (fun a ha b hb h => by
            have := (mem_filter.mp ha).2
            have := (mem_filter.mp hb).2
            omega)
          (fun a ha => by
            have hmem := mem_filter.mp ha
            have := (mem_erase.mp hmem.1).1
            omega) hCnn)
    linarith only [hLo, hHi, h4C]
  · have hsum : ∑ m ∈ (range Γ).erase j, fejerKernel r (gridAngle n j - gridAngle n m) ≤ 2 * C :=
      (sum_le_sum fun m hm =>
        fejerKernel_grid_diff_le hΓ hΓn hr (mem_range.mp (mem_erase.mp hm).2) le_rfl
          (by omega)).trans
        (hsub_le fun m hm => mem_range.mp (mem_erase.mp hm).2)
    linarith only [hsum, hCnn, h4C]

private theorem fejer_leakage_add_sum_le {n Γ r j : ℕ} (hΓ : 1 ≤ Γ) (hΓn : 16 * Γ ≤ n)
    (hr : 1 ≤ r) (hjn : j ≤ n) :
    ∑ m ∈ Ico 1 Γ, fejerKernel r (gridAngle n j + gridAngle n m) ≤
      20 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 := by
  have hn : 0 < n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrpos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  by_cases hj : 2 * j ≤ n
  · set C : ℝ := 10 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2
    have hsum := sum_inv_sq_reindexed_le (s := Ico 1 Γ) (g := fun m => m) (fun _ _ _ _ h => h)
      (fun _ hd => (mem_Ico.mp hd).1) (C := C) (by positivity)
    have hterm : ∑ m ∈ Ico 1 Γ, fejerKernel r (gridAngle n j + gridAngle n m) ≤
        ∑ m ∈ Ico 1 Γ, C * (1 / ((m : ℝ) ^ 2)) := sum_le_sum fun m hm => by
      have hm1 := (mem_Ico.mp hm).1
      have hmΓ := (mem_Ico.mp hm).2
      have hsep := arccos_grid_sep hΓ hΓn (a := 0) (b := m) (by omega) hmΓ.le
      rw [gridAngle_zero, Nat.cast_zero, sub_zero, sub_zero] at hsep
      exact fejerKernel_le_grid_decay hn hΓ hr hm1
        (by linarith only [hsep, gridAngle_nonneg n j])
        (by linarith only [gridAngle_le_pi_div_two hn hj,
          gridAngle_le_pi_div_two hn (by omega : 2 * m ≤ n)])
    have h2C : 2 * C = 20 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 := by
      dsimp only [C]
      ring
    linarith only [hterm, hsum, h2C]
  · have hcj_le : Real.cos (gridAngle n j) ≤ 0 := by
      rw [cos_gridAngle hn hjn, sub_nonpos, one_le_div hnpos]
      exact_mod_cast (by omega : n ≤ 2 * j)
    have hterm : ∀ m ∈ Ico 1 Γ, fejerKernel r (gridAngle n j + gridAngle n m) ≤ 2 / (r : ℝ) ^ 2 :=
      fun m hm => by
        have hmΓ := (mem_Ico.mp hm).2
        have hcm_ge : 0 ≤ Real.cos (gridAngle n m) := by
          rw [cos_gridAngle hn (by omega), sub_nonneg, div_le_one hnpos]
          exact_mod_cast (by omega : 2 * m ≤ n)
        have hcos_le : Real.cos (gridAngle n j + gridAngle n m) ≤ 0 := by
          rw [Real.cos_add]
          nlinarith only [hcj_le, hcm_ge,
            Real.sin_nonneg_of_nonneg_of_le_pi (gridAngle_nonneg n j) (gridAngle_le_pi n j),
            Real.sin_nonneg_of_nonneg_of_le_pi (gridAngle_nonneg n m) (gridAngle_le_pi n m)]
        refine (fejerKernel_le_div hr (by linarith only [hcos_le])).trans ?_
        rw [div_le_div_iff₀ (by nlinarith only [hrpos, hcos_le]) hrpos]
        nlinarith only [hrpos, hcos_le]
    have hcard : (#(Ico 1 Γ) : ℝ) ≤ (Γ : ℝ) := by
      rw [Nat.card_Ico]
      exact_mod_cast (by omega : Γ - 1 ≤ Γ)
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by cast_nlinarith only [hΓ, hΓn, hcard]) hrpos.le

/-! ### One-Sided Fejér-Bump Polynomial -/

private noncomputable def bumpAt (r n m : ℕ) : ℝ[X] :=
  if m = 0 then fejerCosPoly r 0 else C (2 : ℝ) * fejerCosPoly r (gridAngle n m)

/-- One-sided Fejér-bump polynomial of order `r` interpolating weights `w : ℕ → ℝ` on the first
`Γ` Chebyshev nodes `1 - 2 * m / n` (`m < Γ`). -/
public noncomputable def leftBumpPoly (r n Γ : ℕ) (w : ℕ → ℝ) : ℝ[X] :=
  ∑ m ∈ range Γ, C (w m) * bumpAt r n m

/-- Degree bound for the one-sided Fejér-bump polynomial:
`(leftBumpPoly r n Γ w).natDegree ≤ r - 1`. -/
public theorem natDegree_leftBumpPoly_le (r n Γ : ℕ) (w : ℕ → ℝ) :
    (leftBumpPoly r n Γ w).natDegree ≤ r - 1 := by
  have _ (θ₀ : ℝ) := natDegree_fejerCosPoly_le r θ₀
  refine natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
  dsimp only [bumpAt]
  split_ifs <;> nat_degree

private theorem eval_bumpAt_sub_ite {r n j : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    (bumpAt r n m).eval (Real.cos (gridAngle n j)) - (if m = j then 1 else 0) =
      (if m = j then 0 else fejerKernel r (gridAngle n j - gridAngle n m)) +
        (if m = 0 then 0 else fejerKernel r (gridAngle n j + gridAngle n m)) := by
  dsimp only [bumpAt]
  by_cases hm0 : m = 0 <;> by_cases hmj : m = j
  · subst hm0 hmj
    simp only [↓reduceIte, gridAngle_zero, eval_fejerCosPoly_cos, sub_zero, add_zero,
      fejerKernel_zero hr]
    ring
  · subst hm0
    simp only [↓reduceIte, hmj, gridAngle_zero, eval_fejerCosPoly_cos, sub_zero, add_zero]
    ring
  · subst hmj
    simp only [hm0, ↓reduceIte, eval_mul, eval_C, eval_fejerCosPoly_cos, sub_self,
      fejerKernel_zero hr]
    ring
  · simp only [hm0, hmj, ↓reduceIte, eval_mul, eval_C, eval_fejerCosPoly_cos]
    ring

/-- Pointwise approximation error of `leftBumpPoly r n Γ w` on the Chebyshev nodes `1 - 2 * j / n`
(`j ≤ n`): when `16 * Γ ≤ n`, `1 ≤ r`, and `|w m| ≤ 1` for `m < Γ`, the approximation
error from `if j < Γ then w j else 0` is at most `60 * n * Γ / r ^ 2`. -/
public theorem leftBumpPoly_error_le {n Γ r j : ℕ} {w : ℕ → ℝ} (hΓn : 16 * Γ ≤ n)
    (hr : 1 ≤ r) (hw : ∀ m < Γ, |w m| ≤ 1) (hjn : j ≤ n) :
    |(leftBumpPoly r n Γ w).eval (1 - 2 * (j : ℝ) / (n : ℝ)) - (if j < Γ then w j else 0)| ≤
      60 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos Γ with rfl | hΓ
  · simp [leftBumpPoly]
  have hdiff : (leftBumpPoly r n Γ w).eval (1 - 2 * (j : ℝ) / (n : ℝ)) -
      (if j < Γ then w j else 0) =
      ∑ m ∈ range Γ, w m * ((if m = j then 0 else fejerKernel r (gridAngle n j - gridAngle n m)) +
        (if m = 0 then 0 else fejerKernel r (gridAngle n j + gridAngle n m))) := by
    have hite : (if j < Γ then w j else 0) = ∑ m ∈ range Γ, w m * (if m = j then 1 else 0) := by
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range]
    have heval : (leftBumpPoly r n Γ w).eval (Real.cos (gridAngle n j)) =
        ∑ m ∈ range Γ, (C (w m) * bumpAt r n m).eval (Real.cos (gridAngle n j)) := by
      simpa only [leftBumpPoly, coe_evalRingHom] using
        map_sum (evalRingHom (Real.cos (gridAngle n j))) (fun m => C (w m) * bumpAt r n m) (range Γ)
    rw [(cos_gridAngle (by omega) hjn).symm, hite, heval, ← sum_sub_distrib]
    exact sum_congr rfl fun m _ => by rw [eval_mul, eval_C, ← mul_sub, eval_bumpAt_sub_ite hr]
  have hle : ∑ m ∈ range Γ,
        |w m * ((if m = j then 0 else fejerKernel r (gridAngle n j - gridAngle n m)) +
          (if m = 0 then 0 else fejerKernel r (gridAngle n j + gridAngle n m)))| ≤
      (∑ m ∈ (range Γ).erase j, fejerKernel r (gridAngle n j - gridAngle n m)) +
        (∑ m ∈ Ico 1 Γ, fejerKernel r (gridAngle n j + gridAngle n m)) := by
    refine le_trans (sum_le_sum (g := fun m =>
        (if m = j then 0 else fejerKernel r (gridAngle n j - gridAngle n m)) +
          (if m = 0 then 0 else fejerKernel r (gridAngle n j + gridAngle n m))) fun m hm => ?_) ?_
    · have hnn : 0 ≤ (if m = j then 0 else fejerKernel r (gridAngle n j - gridAngle n m)) +
          (if m = 0 then 0 else fejerKernel r (gridAngle n j + gridAngle n m)) := add_nonneg
        (by split_ifs <;> [exact le_refl 0; exact fejerKernel_nonneg hr _])
        (by split_ifs <;> [exact le_refl 0; exact fejerKernel_nonneg hr _])
      rw [abs_mul, abs_of_nonneg hnn]
      nlinarith only [hw m (mem_range.mp hm), hnn]
    · rw [sum_add_distrib]
      apply le_of_eq
      congr 1
      · by_cases hj : j ∈ range Γ
        · rw [← add_sum_erase _ _ hj]
          simp only [↓reduceIte, zero_add]
          exact sum_congr rfl fun m hm => by simp only [(mem_erase.mp hm).left, ↓reduceIte]
        · rw [erase_eq_of_notMem hj]
          exact sum_congr rfl fun m hm => by
            simp only [show m ≠ j from fun h => hj (h ▸ hm), ↓reduceIte]
      · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < Γ)]
        simp only [↓reduceIte, zero_add]
        exact sum_congr rfl fun m hm => by
          have := (mem_Ico.mp hm).left
          simp only [show m ≠ 0 by omega, ↓reduceIte]
  rw [hdiff]
  exact le_trans (abs_sum_le_sum_abs _ _) (le_trans hle (by
    linarith only [fejer_leakage_diff_sum_le hΓ hΓn hr (j := j),
      fejer_leakage_add_sum_le hΓ hΓn hr hjn,
      show 40 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 + 20 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 =
        60 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 by ring]))

end Cslib.QueryComplexity.PaturiSymmetric
