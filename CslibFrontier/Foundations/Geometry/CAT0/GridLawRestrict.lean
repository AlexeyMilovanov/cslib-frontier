/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.GridLawProfile
import CslibFrontier.Foundations.Data.Finset.ExpectResample

/-!
# Restricting a random grid to a fixed dimension

Retain a uniform subset of the active coordinates. Equivalently, sample the coordinates
to delete, then fix them at a uniform background word. Each sample is reduced to the
requested dimension or keeps its original dimension if smaller. Blocks that fit preserve their
mean pair variance, square defect and one-coordinate profile statistics.

## Main definitions

* `GridLaw.restrictLaw` freezes a random complement of the requested dimension.

## Main results

* `card_act_restrictLaw` gives the number of active coordinates for every sample.
* `V_restrictLaw` and `defect_restrictLaw` preserve statistics of blocks that still fit.
* `profE_restrictLaw` preserves mean profile functionals in positive dimension.

## References

* [OpenAI2026HamiltonianPermanent], proof of Lemma 6.2, `build/product.tex` lines 93–105.
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.CAT0.GridLaw

variable {M : HadamardClass} {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]

/-- Freeze all but at most `m` active coordinates at independent uniform letters. -/
@[expose] noncomputable def restrictLaw (L : GridLaw M ι A) (m : ℕ) : GridLaw M ι A where
  Ω := Σ ω : L.Ω, ↥((L.act ω).powersetCard ((L.act ω).card - m)) × (ι → A)
  p := fun ⟨ω, _⟩ => L.p ω /
    Fintype.card (↥((L.act ω).powersetCard ((L.act ω).card - m)) × (ι → A))
  p_nonneg := fun q => div_nonneg (L.p_nonneg q.1) (by positivity)
  p_sum := by
    rw [Fintype.sum_sigma, ← L.p_sum]
    refine sum_congr rfl fun ω _ => ?_
    have : Nonempty ↥((L.act ω).powersetCard ((L.act ω).card - m)) :=
      (powersetCard_nonempty.mpr (Nat.sub_le _ _)).coe_sort
    simp +instances only [sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  Y := fun q => L.Y q.1
  mem := fun q => L.mem q.1
  g := fun ⟨ω, ⟨D, _⟩, z⟩ x => L.g ω (D.piecewise z x)
  act := fun ⟨ω, D, _⟩ => L.act ω \ D.val
  dummy := fun ⟨ω, ⟨D, _⟩, z⟩ x y h => by
    apply L.dummy
    intro i hi
    by_cases hd : i ∈ D
    · simp [hd]
    · simp [hd, h i (mem_sdiff.mpr ⟨hi, hd⟩)]

/-- Restriction to dimension `m` leaves smaller grids at their original dimension. -/
theorem card_act_restrictLaw (L : GridLaw M ι A) (m : ℕ) (q : (L.restrictLaw m).Ω) :
    ((L.restrictLaw m).act q).card = min m (L.act q.1).card := by
  obtain ⟨ω, ⟨D, hD⟩, z⟩ := q
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hD
  change (L.act ω \ D).card = min m (L.act ω).card
  rw [card_sdiff_of_subset hsub, hcard]
  omega

private theorem E_restrictLaw (L : GridLaw M ι A) (m : ℕ) (F : (L.restrictLaw m).Ω → ℝ) :
    (L.restrictLaw m).E F =
      L.E fun ω => 𝔼 D : (L.act ω).powersetCard ((L.act ω).card - m), 𝔼 z, F ⟨ω, D, z⟩ := by
  dsimp +instances only [E, restrictLaw]
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun ω _ => ?_
  dsimp +instances only
  rw [← mul_sum, div_mul_eq_mul_div, mul_div_assoc, ← Fintype.expect_eq_sum_div_card]
  rw [Fintype.expect_prod_type]

private theorem expect_coe_eq {α : Type*} (T : Finset α) (f : α → ℝ) :
    𝔼 t ∈ T, f t = 𝔼 t : T, f t := by
  rw [expect_eq_sum_div_card, ← sum_coe_sort, ← Fintype.card_coe,
    ← Fintype.expect_eq_sum_div_card]

omit [Fintype ι] [Fintype A] [Nonempty A] in
private theorem surviving_blocks (T : Finset ι) {j k m : ℕ} (hf : j + k ≤ m)
    (f : Finset ι → Finset ι → ℝ) :
    𝔼 D ∈ T.powersetCard (T.card - m), 𝔼 J ∈ (T \ D).powersetCard j,
      𝔼 S ∈ ((T \ D) \ J).powersetCard k, f J S =
    𝔼 J ∈ T.powersetCard j, 𝔼 S ∈ (T \ J).powersetCard k, f J S := by
  by_cases h : m ≤ T.card
  case neg => simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
  -- Sample the first surviving block before the deleted block.
  rw [expect_powersetCard_sdiff_comm]
  refine expect_congr rfl fun J hJ => ?_
  simp_rw [sdiff_right_comm T _ J]
  apply expect_powersetCard_sdiff
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hJ
  rw [card_sdiff_of_subset hsub, hcard]
  omega

omit [Fintype ι] [Fintype A] [Nonempty A] in
private theorem surviving_block (T : Finset ι) {k m : ℕ} (hk : k ≤ m) (f : Finset ι → ℝ) :
    𝔼 D ∈ T.powersetCard (T.card - m), 𝔼 S ∈ (T \ D).powersetCard k, f S =
      𝔼 S ∈ T.powersetCard k, f S := by
  simpa using surviving_blocks T (j := 0) (k := k) (m := m) (by omega) (fun _ S => f S)

/-- Random restriction preserves pair variance for every block that still fits. -/
theorem V_restrictLaw (L : GridLaw M ι A) {m k : ℕ}
    (hk : k ≤ m) : (L.restrictLaw m).V k = L.V k := by
  unfold V
  rw [E_restrictLaw]
  refine congrArg L.E (funext fun ω => ?_)
  rw [← surviving_block (L.act ω) hk (fun S => pv (L.g ω) S)]
  rw [expect_coe_eq ((L.act ω).powersetCard _)]
  refine expect_congr rfl fun ⟨D, _⟩ _ => ?_
  dsimp only [restrictLaw]
  rw [expect_comm]
  refine expect_congr rfl fun S hS => expect_pv_slice _ ?_
  exact disjoint_of_subset_right (mem_powersetCard.mp hS).1 disjoint_sdiff

/-- The defect is unchanged for two disjoint blocks that still fit. -/
theorem defect_restrictLaw (L : GridLaw M ι A) {m j k : ℕ}
    (hf : j + k ≤ m) : (L.restrictLaw m).defect j k = L.defect j k := by
  unfold defect
  rw [E_restrictLaw]
  refine congrArg L.E (funext fun ω => ?_)
  rw [← surviving_blocks (L.act ω) hf (fun J S =>
    𝔼 u, 𝔼 v, 𝔼 x, 𝔼 y, sqDefect (L.g ω) J S u v x y)]
  rw [expect_coe_eq ((L.act ω).powersetCard _)]
  refine expect_congr rfl fun ⟨D, _⟩ _ => ?_
  dsimp only [restrictLaw]
  rw [expect_comm]
  refine expect_congr rfl fun J hJ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun S hS => ?_
  -- Freezing deleted coordinates commutes with changing a surviving block.
  have hD {T : Finset ι} (ht : T ⊆ L.act ω \ D) (z u x : ι → A) :
      D.piecewise z (T.piecewise u x) = T.piecewise u (D.piecewise z x) := by
    ext i
    by_cases hi : i ∈ T
    · simp [hi, (mem_sdiff.mp (ht hi)).2]
    · simp [Finset.piecewise, hi]
  rw [expect_comm]
  refine expect_congr rfl fun u _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun v _ => ?_
  rw [← Fintype.expect_expect_piecewise (X := fun _ : ι => A) D
    (fun x => 𝔼 y, sqDefect (L.g ω) J S u v x y)]
  simp only [sqDefect, hD (mem_powersetCard.mp hJ).1,
    hD ((mem_powersetCard.mp hS).1.trans sdiff_subset)]
  rfl

/-- A random surviving coordinate has the original distribution of distance profiles. -/
theorem profE_restrictLaw (L : GridLaw M ι A) {m : ℕ} (hm : 1 ≤ m)
    (Φ : (A → A → ℝ) → ℝ) : (L.restrictLaw m).profE Φ = L.profE Φ := by
  unfold profE
  rw [E_restrictLaw]
  refine congrArg L.E (funext fun ω => ?_)
  have ha := surviving_block (L.act ω) hm (fun S => 𝔼 i ∈ S, 𝔼 x, Φ (prof (L.g ω) i x))
  have single (U : Finset ι) (F : Finset ι → ℝ) :
      𝔼 S ∈ U.powersetCard 1, F S = 𝔼 i ∈ U, F {i} := by
    rw [powersetCard_one]
    simp only [Finset.expect, card_map, sum_map]
    rfl
  simp only [single, expect_singleton] at ha
  refine Eq.trans ?_ ha
  rw [expect_coe_eq ((L.act ω).powersetCard _)]
  refine expect_congr rfl fun ⟨D, _⟩ _ => ?_
  dsimp only [restrictLaw]
  rw [expect_comm]
  refine expect_congr rfl fun i hi => ?_
  rw [← Fintype.expect_expect_piecewise (X := fun _ : ι => A) D
    (fun x => Φ (prof (L.g ω) i x))]
  refine expect_congr rfl fun z _ => expect_congr rfl fun x _ => congrArg Φ ?_
  funext a b
  simp only [prof, Finset.update_piecewise_of_notMem _ _ _ (mem_sdiff.mp hi).2]
  rfl

end Cslib.CAT0.GridLaw
