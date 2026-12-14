/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.GridLawExchange
import CslibFrontier.Foundations.Data.Finset.ExpectResample

/-!
# One-coordinate profiles of random grids

For one coordinate and one background word the profile is the distance table obtained
by varying that coordinate. The singleton pair variance averages the squared entries.
Weighted moments with nonnegative weights and exponent at least one respect pointwise
midpoint bounds.

## Main definitions

* `prof` and `profE` give individual profiles and their averages over a grid law.
* `ProfConvex` expresses the midpoint inequality for nonnegative tables.

## Main results

* `profConvex_weighted_rpow` includes graph energies and unweighted moments.
* `pv_singleton_eq` and `V_one_eq_profE` compute singleton variance from the profile.
* `profE_avgStep_le` bounds every convex profile functional after averaging two slices.

## References

* [OpenAI2026HamiltonianPermanent], profile estimates in the proof of Lemma 6.3,
  `build/product.tex` lines 315–317 and 327–329.
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.CAT0.GridLaw

variable {M : HadamardClass} {ι : Type*} {A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

/-- The one-coordinate profile of `g` at the coordinate `i` and the background `x`. -/
@[expose] noncomputable def prof {Y : Type*} [MetricSpace Y] (g : (ι → A) → Y) (i : ι)
    (x : ι → A) (a b : A) : ℝ :=
  dist (g (Function.update x i a)) (g (Function.update x i b))

/-- The mean of a functional of the profiles over active coordinates and uniform backgrounds. -/
@[expose] noncomputable def profE (L : GridLaw M ι A) (Φ : (A → A → ℝ) → ℝ) : ℝ :=
  L.E fun ω => 𝔼 i ∈ L.act ω, 𝔼 x, Φ (prof (L.g ω) i x)

/-- A functional of profiles is *convex* if it is at most the mean of its values at two profiles
whose mean dominates the given one. -/
@[expose] def ProfConvex (Φ : (A → A → ℝ) → ℝ) : Prop :=
  ∀ d d₁ d₂ : A → A → ℝ, (∀ a b, 0 ≤ d a b) → (∀ a b, 0 ≤ d₁ a b) → (∀ a b, 0 ≤ d₂ a b) →
    (∀ a b, d a b ≤ (d₁ a b + d₂ a b) / 2) → Φ d ≤ (Φ d₁ + Φ d₂) / 2

omit [Fintype ι] [DecidableEq ι] in
/-- Weighted moments of order at least one satisfy the profile midpoint inequality. -/
theorem profConvex_weighted_rpow (w : A → A → ℝ) (hw : ∀ a b, 0 ≤ w a b)
    {q : ℝ} (hq : 1 ≤ q) :
    ProfConvex fun d => ∑ a, ∑ b, w a b * d a b ^ q := by
  intro d d₁ d₂ h0 h1 h2 h
  beta_reduce
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_add, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw a b)
  have hmono := Real.rpow_le_rpow (h0 a b) (h a b) (zero_le_one.trans hq)
  have hconv := (convexOn_rpow hq).2 (Set.mem_Ici.2 (h1 a b)) (Set.mem_Ici.2 (h2 a b))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  calc d a b ^ q ≤ ((d₁ a b + d₂ a b) / 2) ^ q := hmono
    _ = (1 / 2 * d₁ a b + 1 / 2 * d₂ a b) ^ q := by ring_nf
    _ ≤ 1 / 2 * d₁ a b ^ q + 1 / 2 * d₂ a b ^ q := hconv
    _ = (d₁ a b ^ q + d₂ a b ^ q) / 2 := by ring

omit [Fintype ι] [DecidableEq ι] in
/-- Nonnegative weighted graph energies satisfy the profile midpoint inequality. -/
theorem profConvex_energy (w : A → A → ℝ) (hw : ∀ a b, 0 ≤ w a b) :
    ProfConvex fun d => ∑ a, ∑ b, w a b * d a b ^ 2 := by
  simpa only [Real.rpow_two] using profConvex_weighted_rpow w hw (q := 2) one_le_two

omit [Fintype ι] [DecidableEq ι] in
/-- Unweighted moments of order at least one satisfy the profile midpoint inequality. -/
theorem profConvex_rpow {q : ℝ} (hq : 1 ≤ q) :
    ProfConvex fun d : A → A → ℝ => ∑ a, ∑ b, d a b ^ q := by
  simpa only [one_mul] using
    profConvex_weighted_rpow (fun _ _ : A => 1) (fun _ _ => zero_le_one) hq

/-- The pair variance of one coordinate is the mean profile variance. -/
theorem pv_singleton_eq {Y : Type*} [MetricSpace Y] (g : (ι → A) → Y) (i : ι) :
    pv g {i} = 𝔼 x, 𝔼 a, 𝔼 b, prof g i x a b ^ 2 := by
  rw [pv_singleton, ← Fintype.expect_expect_update_pi (X := fun _ : ι => A) _ i]
  simp only [prof, Function.update_idem]

private theorem expect_singletons {α : Type*} (T : Finset α) (F : Finset α → ℝ) :
    𝔼 S ∈ T.powersetCard 1, F S = 𝔼 i ∈ T, F {i} := by
  rw [Finset.powersetCard_one]
  simp only [Finset.expect, Finset.card_map, Finset.sum_map]
  rfl

/-- The pair variance on one active coordinate is the mean square profile entry. -/
theorem V_one_eq_profE (L : GridLaw M ι A) :
    L.V 1 = L.profE fun d => 𝔼 a, 𝔼 b, d a b ^ 2 := by
  unfold V profE
  refine congrArg L.E (funext fun ω => ?_)
  rw [expect_singletons]
  exact Finset.expect_congr rfl fun i _ => pv_singleton_eq _ i

/-- Averaging two slices cannot increase a convex functional of the profiles on the
remaining coordinates. At least one coordinate must remain in every sample. -/
theorem profE_avgStep_le [Nonempty A] (L : GridLaw M ι A) (j : ℕ)
    (hj : ∀ ω, j + 1 ≤ (L.act ω).card) {Φ : (A → A → ℝ) → ℝ} (hΦ : ProfConvex Φ) :
    (L.avgStep j (fun ω => (Nat.le_succ j).trans (hj ω))).profE Φ ≤ L.profE Φ := by
  unfold profE
  rw [E_avgStep]
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (L.p_nonneg ω)
  -- A uniform singleton disjoint from the chosen block is uniform on the active set.
  let F (i : ι) (x : ι → A) := Φ (prof (L.g ω) i x)
  have h := Finset.expect_powersetCard_sdiff (L.act ω) (hj ω)
    (fun S => 𝔼 i ∈ S, 𝔼 x, F i x)
  simp only [expect_singletons, Finset.expect_singleton] at h
  refine LE.le.trans_eq ?_ h
  rw [Finset.expect_eq_sum_div_card ((L.act ω).powersetCard j), ← Finset.sum_coe_sort,
    ← Fintype.card_coe, ← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_le_expect fun ⟨J, _⟩ _ => ?_
  dsimp only [avgStep]
  rw [Finset.expect_congr rfl fun u _ => Finset.expect_comm _ _ _, Finset.expect_comm]
  refine Finset.expect_le_expect fun i hi => ?_
  have hiJ := (Finset.mem_sdiff.mp hi).2
  calc
    _ ≤ 𝔼 u, 𝔼 v, 𝔼 x, (F i (J.piecewise u x) + F i (J.piecewise v x)) / 2 := by
      refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun v _ =>
        Finset.expect_le_expect fun x _ => ?_
      refine hΦ _ _ _ (fun _ _ => dist_nonneg) (fun _ _ => dist_nonneg)
        (fun _ _ => dist_nonneg) fun a b => ?_
      simp only [prof, ← Finset.update_piecewise_of_notMem _ _ _ hiJ]
      exact dist_mid_mid_le_add _ _ _ _
    _ = 𝔼 x, F i x := by
      simp only [add_div, Finset.expect_add_distrib, ← Finset.expect_div,
        Finset.expect_const univ_nonempty, Fintype.expect_expect_piecewise, add_halves]

end Cslib.CAT0.GridLaw
