/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.GridLaw
import CslibFrontier.Foundations.Geometry.CAT0.GridLawExchange
import CslibFrontier.Foundations.Data.Finset.ExpectResample

/-!
# Exchange inequalities for blocks of coordinates

**[OpenAI2026HamiltonianPermanent, Equation (5.3), proof of Lemma 6.3].** Apply two-block
subadditivity to split a block of `r l` coordinates into blocks of size `l`. Averaging over
the splittings, a uniform `l`-block carries at least a `1 / r` share of the pair
variance (`Cslib.CAT0.GridLaw.pv_le_mul_expect`).

## Main results

* `Cslib.CAT0.GridLaw.pv_le_mul_expect`.
* `Cslib.CAT0.GridLaw.single_V_ge`: initial grid laws from placements with large pair variance.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Equation (5.3)
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.CAT0.GridLaw

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

/-- **Averaged block exchange** [OpenAI2026HamiltonianPermanent, proof of Lemma 6.3]: the pair
variance of a block of `r l` coordinates is at most `r` times the mean pair variance of its
`l`-subsets. -/
theorem pv_le_mul_expect {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y] (g : (ι → A) → Y)
    {l : ℕ} :
    ∀ (r : ℕ) (T : Finset ι), T.card = r * l → pv g T ≤ r * 𝔼 S ∈ T.powersetCard l, pv g S := by
  intro r
  induction r with
  | zero =>
    intro T hT
    rw [zero_mul, Finset.card_eq_zero] at hT
    subst hT
    simp [pv]
  | succ r ih =>
    intro T hT
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [zero_add, one_mul] at hT
      rw [← hT, Finset.powersetCard_self, Finset.expect_singleton]
      simp
    rw [Nat.succ_mul] at hT
    have hrl := Nat.le_mul_of_pos_left l hr
    have hne : (T.powersetCard l).Nonempty := Finset.powersetCard_nonempty.2 (by omega)
    have havg : pv g T ≤ 𝔼 U ∈ T.powersetCard l,
        (r * 𝔼 S ∈ (T \ U).powersetCard l, pv g S + pv g U) := by
      refine Finset.le_expect hne fun U hU => ?_
      obtain ⟨hUT, hcard⟩ := Finset.mem_powersetCard.1 hU
      have h := pv_union_le g (T \ U) U
      rw [Finset.sdiff_union_of_subset hUT] at h
      exact h.trans (add_le_add_left (ih _ (by rw [card_sdiff_of_subset hUT]; omega)) _)
    rw [Finset.expect_add_distrib, ← Finset.mul_expect,
      Finset.expect_powersetCard_sdiff T (by omega : l + l ≤ T.card) (pv g)] at havg
    simpa only [Nat.cast_succ, add_mul, one_mul] using havg

/-! ### Grid laws of one placement -/

/-- The grid law of a single placement of all words. -/
@[expose] noncomputable def single {M : HadamardClass} {Y : Type} [MetricSpace Y] (hY : M.Mem Y)
    (f : (ι → A) → Y) : GridLaw M ι A where
  Ω := PUnit
  p := fun _ => 1
  p_nonneg := fun _ => zero_le_one
  p_sum := by simp
  Y := fun _ => Y
  mem := fun _ => hY
  g := fun _ => f
  act := fun _ => univ
  dummy := fun _ x x' h => by rw [funext fun i => h i (Finset.mem_univ i)]

omit [DecidableEq ι] [Fintype A] in
theorem E_single {M : HadamardClass} {Y : Type} [MetricSpace Y] (hY : M.Mem Y)
    (f : (ι → A) → Y) (F : (single hY f).Ω → ℝ) : (single hY f).E F = F PUnit.unit := by
  change ∑ ω : PUnit, 1 * F ω = F PUnit.unit
  rw [Fintype.sum_unique, one_mul]

/-- **Initial grid laws from placements** [OpenAI2026HamiltonianPermanent, proof of Lemma 6.3]:
if all `r l` coordinates of a placement have pair variance at least `r l h`, then a uniform block of
`l` coordinates has mean pair variance at least `l h`. -/
theorem single_V_ge {M : HadamardClass} {Y : Type} [MetricSpace Y] (hY : M.Mem Y)
    (f : (ι → A) → Y) {l r : ℕ} (hr : 0 < r) (hcard : Fintype.card ι = r * l)
    {h : ℝ} (hf : (r * l : ℕ) * h ≤ pv f univ) : l * h ≤ (single hY f).V l := by
  have : CompleteCAT0Space Y := M.cat0 _ hY
  have key := pv_le_mul_expect f (l := l) r univ (by rw [Finset.card_univ, hcard])
  unfold V
  rw [E_single]
  change (l : ℝ) * h ≤ 𝔼 S ∈ (univ : Finset ι).powersetCard l, pv f S
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  push_cast at hf
  rw [mul_assoc] at hf
  exact le_of_mul_le_mul_left (hf.trans key) hr'

end Cslib.CAT0.GridLaw
