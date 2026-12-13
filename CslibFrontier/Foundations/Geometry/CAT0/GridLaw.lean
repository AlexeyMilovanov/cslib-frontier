/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Quadrilateral
public import CslibFrontier.Foundations.Geometry.CAT0.Tables
import CslibFrontier.Foundations.Data.Finset.ExpectResample
public import Mathlib.Data.Finset.Piecewise

/-!
# Random grids and averaging of slices

We use the finite averaging step of [OpenAI2026HamiltonianPermanent, Section 6.1]. A *random
grid* (`Cslib.CAT0.GridLaw`) is a finite probability family of placements `g ω : (ι → A) → Y ω` of
the words over an alphabet `A` in members of a class, each depending only on the letters at a set
`act ω` of *active* coordinates whose size may vary with the sample.
The *pair variance* of a block `S` of coordinates
is `PV_S(g) = 𝔼_x 𝔼_y d(g x, g (x with S replaced by y))²` (`Cslib.CAT0.GridLaw.pv`),
and
`V_k = 𝔼_ω avg_{S ⊆ act ω, |S| = k} PV_S(g ω)` (`Cslib.CAT0.GridLaw.V`): this is the paper's
expected uniform pair variance of the `k`-grid across all block positions.

*Averaging slices* (`Cslib.CAT0.GridLaw.avgStep`): choose a block `J` of `j` active coordinates and
two independent uniform settings `u, v` of it, and replace `g` by the pointwise midpoints of the two
slices at `u` and `v`. Every sample loses exactly `j` active coordinates
(`Cslib.CAT0.GridLaw.card_act_avgStep`). When `j + k` fits in every active set, Equation (6.1)
gives `V_k(avg L) ≤ V_k(L) - Def_{j,k}(L) / 4` (`Cslib.CAT0.GridLaw.V_avgStep_le`).
Here `Def_{j,k}` is the expected defect of the squares spanned by a change in `J` and a
change in a disjoint `k`-block.

## Main definitions

* `Cslib.CAT0.GridLaw`, `Cslib.CAT0.GridLaw.pv`, `Cslib.CAT0.GridLaw.V`,
  `Cslib.CAT0.GridLaw.defect`, `Cslib.CAT0.GridLaw.avgStep`.

## Main results

* `Cslib.CAT0.GridLaw.V_avgStep_le`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 6.1
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.CAT0

universe u v

/-- A *random grid* of words over `A` with coordinates `ι` in members of the class `M`. -/
structure GridLaw (M : HadamardClass) (ι : Type u) (A : Type v) where
  /-- The sample space. -/
  Ω : Type (max u v)
  [fΩ : Fintype Ω]
  /-- The probabilities. -/
  p : Ω → ℝ
  p_nonneg : ∀ ω, 0 ≤ p ω
  p_sum : ∑ ω, p ω = 1
  /-- The spaces. -/
  Y : Ω → Type
  [met : ∀ ω, MetricSpace (Y ω)]
  mem : ∀ ω, M.Mem (Y ω)
  /-- The placements. -/
  g : ∀ ω, (ι → A) → Y ω
  /-- The active coordinates. -/
  act : Ω → Finset ι
  /-- The placements only depend on the active coordinates. -/
  dummy : ∀ ω (x x' : ι → A), (∀ i ∈ act ω, x i = x' i) → g ω x = g ω x'

attribute [instance] GridLaw.fΩ GridLaw.met

namespace GridLaw

variable {M : HadamardClass} {ι : Type u} {A : Type v} [Fintype ι] [DecidableEq ι] [Fintype A]

instance (L : GridLaw M ι A) (ω : L.Ω) : CompleteCAT0Space (L.Y ω) := M.cat0 _ (L.mem ω)

/-- The expectation over the random grid. -/
@[expose] noncomputable def E (L : GridLaw M ι A) (F : L.Ω → ℝ) : ℝ := ∑ ω, L.p ω * F ω

/-- The pair variance of the block `S`: `𝔼_x 𝔼_y d(g x, g (S.piecewise y x))²`. -/
@[expose] noncomputable def pv {Y : Type*} [MetricSpace Y] (g : (ι → A) → Y) (S : Finset ι) : ℝ :=
  𝔼 x, 𝔼 y, dist (g x) (g (S.piecewise y x)) ^ 2

/-- The expected pair variance of `k`-blocks of active coordinates. -/
@[expose] noncomputable def V (L : GridLaw M ι A) (k : ℕ) : ℝ :=
  L.E fun ω => 𝔼 S ∈ (L.act ω).powersetCard k, pv (L.g ω) S

/-- The defect of the square spanned by the change `u → v` in `J` and `x → S.piecewise y x`. -/
@[expose] noncomputable def sqDefect {Y : Type*} [MetricSpace Y] (g : (ι → A) → Y)
    (J S : Finset ι) (u v x y : ι → A) : ℝ :=
  quadDefect (g (J.piecewise u x)) (g (J.piecewise u (S.piecewise y x)))
    (g (J.piecewise v (S.piecewise y x))) (g (J.piecewise v x))

/-- The expected defect of the squares spanned by a change in a `j`-block and a change in a
disjoint `k`-block of active coordinates. -/
@[expose] noncomputable def defect (L : GridLaw M ι A) (j k : ℕ) : ℝ :=
  L.E fun ω => 𝔼 J ∈ (L.act ω).powersetCard j, 𝔼 S ∈ (L.act ω \ J).powersetCard k,
    𝔼 u, 𝔼 v, 𝔼 x, 𝔼 y, sqDefect (L.g ω) J S u v x y

/-! ### Uniform slices -/

omit [Fintype ι] [Fintype A] in
private theorem piecewise_comm {J S : Finset ι} (hd : Disjoint J S) (u y x : ι → A) :
    J.piecewise u (S.piecewise y x) = S.piecewise y (J.piecewise u x) := by
  ext i
  by_cases hJ : i ∈ J
  · have hS : i ∉ S := Finset.disjoint_left.1 hd hJ
    simp [hJ, hS]
  · by_cases hS : i ∈ S <;> simp [hJ, hS]

/-- The pair variance of a uniform slice is the pair variance. -/
theorem expect_pv_slice {Y : Type*} [MetricSpace Y] (g : (ι → A) → Y) {J S : Finset ι}
    (hd : Disjoint J S) :
    𝔼 u, pv (fun x => g (J.piecewise u x)) S = pv g S := by
  simpa only [pv, piecewise_comm hd] using
    Fintype.expect_expect_piecewise J fun z => 𝔼 y, dist (g z) (g (S.piecewise y z)) ^ 2

/-! ### Averaging slices -/

/-- A sample, a block of exactly `j` active coordinates and two words. -/
abbrev StepΩ (L : GridLaw M ι A) (j : ℕ) : Type (max u v) :=
  Σ ω : L.Ω, ↥((L.act ω).powersetCard j) × (ι → A) × (ι → A)

/-- Choose a uniform block of `j` active coordinates and two independent uniform settings.
Take the pointwise midpoints of the corresponding slices. -/
@[expose] noncomputable def avgStep [Nonempty A] (L : GridLaw M ι A) (j : ℕ)
    (hj : ∀ ω, j ≤ (L.act ω).card) : GridLaw M ι A where
  Ω := StepΩ L j
  p := fun q => L.p q.1 / Fintype.card (↥((L.act q.1).powersetCard j) × (ι → A) × (ι → A))
  p_nonneg := fun q => div_nonneg (L.p_nonneg q.1) (by positivity)
  p_sum := by
    rw [Fintype.sum_sigma, ← L.p_sum]
    refine sum_congr rfl fun ω _ => ?_
    have : Nonempty ↥((L.act ω).powersetCard j) := (powersetCard_nonempty.2 (hj ω)).coe_sort
    simp +instances only [sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  Y := fun q => L.Y q.1
  mem := fun q => L.mem q.1
  g := fun ⟨ω, ⟨J, _⟩, u, v⟩ x => mid (L.g ω (J.piecewise u x)) (L.g ω (J.piecewise v x))
  act := fun ⟨ω, J, _⟩ => L.act ω \ J.val
  dummy := fun ⟨ω, ⟨J, _⟩, u, v⟩ x x' h => by
    have e : ∀ w : ι → A, ∀ i ∈ L.act ω,
        (J.piecewise w x) i = (J.piecewise w x') i := fun w i hi => by
      by_cases hJ : i ∈ J
      · simp [hJ]
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hJ]
        exact h i (Finset.mem_sdiff.2 ⟨hi, hJ⟩)
    change mid _ _ = mid _ _
    rw [L.dummy _ _ _ (e u), L.dummy _ _ _ (e v)]

/-- Every sample loses exactly `j` active coordinates, so averaging can be iterated. -/
theorem card_act_avgStep [Nonempty A] (L : GridLaw M ι A) (j : ℕ)
    (hj : ∀ ω, j ≤ (L.act ω).card) (q : (L.avgStep j hj).Ω) :
    ((L.avgStep j hj).act q).card = (L.act q.1).card - j := by
  obtain ⟨ω, ⟨J, hJ⟩, u, v⟩ := q
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 hJ
  change (L.act ω \ J).card = _
  rw [Finset.card_sdiff_of_subset hsub, hcard]

/-! ### Double counting of disjoint blocks -/

private theorem choose_mul_choose_comm (n j k : ℕ) :
    n.choose j * (n - j).choose k = n.choose k * (n - k).choose j := by
  have h1 := Nat.choose_mul (n := n) (Nat.le_add_right j k)
  have h2 := Nat.choose_mul (n := n) (Nat.le_add_left k j)
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel, ← Nat.choose_symm_add] at h2
  exact h1.symm.trans h2

omit [Fintype ι] [Fintype A] in
/-- **Double counting**: a uniform `k`-block disjoint from a uniform `j`-block of `T` is a uniform
`k`-block of `T`. -/
private theorem expect_powersetCard_sdiff (T : Finset ι) {j k : ℕ} (hjk : j + k ≤ T.card)
    (f : Finset ι → ℝ) :
    𝔼 J ∈ T.powersetCard j, 𝔼 S ∈ (T \ J).powersetCard k, f S = 𝔼 S ∈ T.powersetCard k, f S := by
  have hcard {a b : ℕ} (J : Finset ι) (hJ : J ∈ T.powersetCard a) :
      ((T \ J).powersetCard b).card = (T.card - a).choose b := by
    obtain ⟨hsub, hsize⟩ := Finset.mem_powersetCard.1 hJ
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hsub, hsize]
  have hswap : ∑ J ∈ T.powersetCard j, ∑ S ∈ (T \ J).powersetCard k, f S =
      ∑ S ∈ T.powersetCard k, ∑ J ∈ (T \ S).powersetCard j, f S := by
    refine Finset.sum_comm' fun J S => ?_
    simp only [Finset.mem_powersetCard, Finset.subset_sdiff, disjoint_comm (a := S), and_assoc,
      and_left_comm, and_comm]
  have hL : 𝔼 J ∈ T.powersetCard j, 𝔼 S ∈ (T \ J).powersetCard k, f S =
      (∑ J ∈ T.powersetCard j, ∑ S ∈ (T \ J).powersetCard k, f S) /
        ((T.card.choose j : ℝ) * (T.card - j).choose k) := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_powersetCard]
    rw [Finset.sum_congr rfl fun J hJ => by
      rw [Finset.expect_eq_sum_div_card, hcard J hJ]]
    rw [← Finset.sum_div, div_div, mul_comm]
  rw [hL, hswap, Finset.expect_eq_sum_div_card, Finset.card_powersetCard]
  have h2 : ∑ S ∈ T.powersetCard k, ∑ J ∈ (T \ S).powersetCard j, f S =
      (T.card - k).choose j * ∑ S ∈ T.powersetCard k, f S := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S hS => by
      rw [Finset.sum_const, hcard S hS, nsmul_eq_mul]
  have hc : (T.card.choose j : ℝ) * (T.card - j).choose k =
      T.card.choose k * (T.card - k).choose j := by
    exact_mod_cast choose_mul_choose_comm T.card j k
  rw [h2, hc, mul_comm (T.card.choose k : ℝ)]
  exact mul_div_mul_left _ _ (by exact_mod_cast (Nat.choose_pos (by omega)).ne')

/-! ### Averaging decreases the pair variances -/

/-- Averaging the pointwise midpoint inequality (6.1) bounds the pair variance. -/
private theorem pv_mid_le {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]
    (g : (ι → A) → Y) (J S : Finset ι) (u v : ι → A) :
    pv (fun x => mid (g (J.piecewise u x)) (g (J.piecewise v x))) S ≤
      (pv (fun x => g (J.piecewise u x)) S + pv (fun x => g (J.piecewise v x)) S) / 2 -
        (𝔼 x, 𝔼 y, sqDefect g J S u v x y) / 4 := by
  have h := Finset.expect_le_expect fun x (_ : x ∈ univ) =>
    Finset.expect_le_expect fun y (_ : y ∈ univ) =>
      dist_mid_mid_sq_le_quadDefect (g (J.piecewise u x)) (g (J.piecewise u (S.piecewise y x)))
        (g (J.piecewise v (S.piecewise y x))) (g (J.piecewise v x))
  simpa only [pv, sqDefect, Finset.expect_sub_distrib, ← Finset.expect_div,
    Finset.expect_add_distrib] using h

/-- Expectations over the averaged grid. -/
theorem E_avgStep [Nonempty A] (L : GridLaw M ι A) (j : ℕ) (hj : ∀ ω, j ≤ (L.act ω).card)
    (F : (L.avgStep j hj).Ω → ℝ) :
    (L.avgStep j hj).E F =
      L.E fun ω => 𝔼 J : (L.act ω).powersetCard j, 𝔼 u, 𝔼 v, F ⟨ω, J, u, v⟩ := by
  dsimp +instances only [E, avgStep]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ω _ => ?_
  dsimp +instances only
  rw [← Finset.mul_sum, div_mul_eq_mul_div, mul_div_assoc, ← Fintype.expect_eq_sum_div_card]
  simp only [Fintype.expect_prod_type]

/-- **Averaging decreases the pair variances** [OpenAI2026HamiltonianPermanent, Section 6.1,
consequence of Equation (6.1)] gives `V_k(avg L) ≤ V_k(L) - Def_{j,k}(L) / 4`. -/
theorem V_avgStep_le [Nonempty A] (L : GridLaw M ι A) (j k : ℕ)
    (hjk : ∀ ω, j + k ≤ (L.act ω).card) :
    (L.avgStep j (fun ω => (Nat.le_add_right j k).trans (hjk ω))).V k ≤
      L.V k - L.defect j k / 4 := by
  unfold V defect
  rw [E_avgStep]
  dsimp only [E]
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [mul_div_assoc, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (L.p_nonneg ω)
  -- Draw the two disjoint blocks in the same order on both sides.
  rw [← expect_powersetCard_sdiff (L.act ω) (hjk ω) (fun S => pv (L.g ω) S), Finset.expect_div,
    ← Finset.expect_sub_distrib]
  -- View the outer average as an average over the subtype of valid blocks.
  rw [Finset.expect_eq_sum_div_card ((L.act ω).powersetCard j), ← Finset.sum_coe_sort,
    ← Fintype.card_coe, ← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_le_expect fun ⟨J, _⟩ _ => ?_
  dsimp only [avgStep]
  -- Fix the untouched block before averaging over the two slice settings.
  rw [Finset.expect_congr rfl fun u _ => Finset.expect_comm _ _ _, Finset.expect_comm,
    Finset.expect_div, ← Finset.expect_sub_distrib]
  refine Finset.expect_le_expect fun S hS => ?_
  have hd : Disjoint J S :=
    Finset.disjoint_of_subset_right (Finset.mem_powersetCard.1 hS).1 Finset.disjoint_sdiff
  have h := Finset.expect_le_expect fun u (_ : u ∈ univ) =>
    Finset.expect_le_expect fun v (_ : v ∈ univ) => pv_mid_le (L.g ω) J S u v
  simp only [Finset.expect_sub_distrib, Finset.expect_add_distrib, ← Finset.expect_div,
    Finset.expect_const univ_nonempty, expect_pv_slice _ hd, add_self_div_two] at h
  exact h

end GridLaw

end Cslib.CAT0
