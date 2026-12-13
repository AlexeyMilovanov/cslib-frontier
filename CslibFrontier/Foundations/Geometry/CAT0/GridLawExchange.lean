/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.GridLaw
import CslibFrontier.Foundations.Data.Finset.ExpectResample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Block exchange for uniform words in CAT(0) spaces

Resampling two disjoint blocks gives a quadrilateral. Its expected defect is
twice the difference between the sum of the two pair variances and the pair
variance of the union. For overlapping blocks, sample four letters at each
shared coordinate so that both diagonals still resample the full union.

This grid calculation applies to uniform word resampling, a special case of the
independent exchangeable pairs in [OpenAI2026HamiltonianPermanent].

## Main results

* `GridLaw.pv_eq_expect_slices` expresses pair variance by sampling slice settings first.
* `GridLaw.pv_union_add_defect` computes the defect correction for disjoint blocks.
* `GridLaw.pv_union_le` gives subadditivity for arbitrary blocks.
* `GridLaw.pv_le_sum_pv_singleton` bounds the cost of resampling a block by
  the sum of the costs of resampling individual coordinates.
* `GridLaw.V_le_mul_V_one` gives the bound averaged over random active blocks.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  24 November 2026, product.tex, lines 83–91 and 313–324][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.CAT0.GridLaw

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

/-- The pair variance of one coordinate samples a single replacement letter. -/
theorem pv_singleton {Y : Type*} [MetricSpace Y] (g : (ι → A) → Y) (r : ι) :
    pv g {r} = 𝔼 z, 𝔼 a, dist (g z) (g (Function.update z r a)) ^ 2 := by
  unfold pv
  refine Finset.expect_congr rfl fun z _ => ?_
  simp only [Finset.piecewise_singleton]
  have : Nonempty A := ⟨z r⟩
  rw [← Fintype.expect_expect_update_pi
    (fun y : ι → A => dist (g z) (g (Function.update z r (y r))) ^ 2) r]
  simp

/-- The pair variance of a block, with the uniform settings drawn first. -/
theorem pv_eq_expect_slices {Y : Type*} [MetricSpace Y] (g : (ι → A) → Y) (J : Finset ι) :
    𝔼 u, 𝔼 v, 𝔼 x, dist (g (J.piecewise u x)) (g (J.piecewise v x)) ^ 2 = pv g J := by
  have key := Fintype.expect_expect_piecewise J fun z : ι → A =>
    𝔼 v, dist (g z) (g (J.piecewise v z)) ^ 2
  simp only [Finset.piecewise_idem_right] at key
  unfold pv
  rw [← key]
  refine Finset.expect_congr rfl fun u _ => ?_
  rw [Finset.expect_comm]

/-- The expected square defect measures the loss of pair variance under union.
This identity uses only the metric. -/
theorem pv_union_add_defect {Y : Type*} [MetricSpace Y] (g : (ι → A) → Y)
    {S S' : Finset ι} (hd : Disjoint S S') :
    pv g (S ∪ S') + (𝔼 u, 𝔼 v, 𝔼 x, 𝔼 y, sqDefect g S S' u v x y) / 2 =
      pv g S + pv g S' := by
  rcases isEmpty_or_nonempty (ι → A) with he | he
  · simp [pv]
  let f (u x : ι → A) := g (S.piecewise u x)
  let D (u v : ι → A) := 𝔼 x, 𝔼 y, dist (f u x) (f v (S'.piecewise y x)) ^ 2
  -- The two slices form opposite sides of a quadrilateral.
  have hquad (u v) : D u v + D v u + (𝔼 x, 𝔼 y, sqDefect g S S' u v x y) =
      pv (f u) S' + pv (f v) S' + 2 * 𝔼 x, dist (f u x) (f v x) ^ 2 := by
    let F x := dist (f u x) (f v x) ^ 2
    have hsum : 2 * 𝔼 x, F x = (𝔼 x, 𝔼 _y : ι → A, F x) +
        (𝔼 x, 𝔼 y, F (S'.piecewise y x)) := by
      rw [Finset.expect_comm _ _ (fun x y => F (S'.piecewise y x)), Fintype.expect_expect_piecewise]
      simp only [two_mul, Finset.expect_const Finset.univ_nonempty]
    rw [hsum]
    unfold D pv
    simp only [← Finset.expect_add_distrib]
    refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
    let z := S'.piecewise y x
    change _ + _ + quadDefect (f u x) (f u z) (f v z) (f v x) = _
    rw [quadDefect, dist_comm (f v z) (f v x), dist_comm (f v x) (f u x),
      dist_comm (f u z) (f v x)]
    unfold F
    dsimp only [z]
    ring
  -- The independent settings on the two blocks combine to one uniform setting on the union.
  have hdiag : 𝔼 u, 𝔼 v, D u v = pv g (S ∪ S') := by
    unfold pv
    rw [← Fintype.expect_expect_piecewise S (fun x =>
      𝔼 y, dist (g x) (g ((S ∪ S').piecewise y x)) ^ 2)]
    refine Finset.expect_congr rfl fun u _ => ?_
    unfold D
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [← Fintype.expect_expect_piecewise S fun y =>
      dist (g (S.piecewise u x)) (g ((S ∪ S').piecewise y (S.piecewise u x))) ^ 2]
    refine Finset.expect_congr rfl fun v _ => Finset.expect_congr rfl fun y _ => ?_
    have e : (S ∪ S').piecewise (S.piecewise v y) (S.piecewise u x) =
        S.piecewise v (S'.piecewise y x) := by
      ext i
      by_cases hi : i ∈ S <;> by_cases hi' : i ∈ S' <;> simp [hi, hi']
    rw [e]
  have h := expect_congr (s := univ) rfl fun u _ =>
    expect_congr (s := univ) rfl fun v _ => hquad u v
  have hrev : 𝔼 u, 𝔼 v, D v u = pv g (S ∪ S') := by rw [Finset.expect_comm, hdiag]
  have hside : 𝔼 u, pv (f u) S' = pv g S' := expect_pv_slice g hd
  have hrung : 𝔼 u, 𝔼 v, 𝔼 x, dist (f u x) (f v x) ^ 2 = pv g S := pv_eq_expect_slices g S
  simp only [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    ← Finset.mul_expect, hdiag, hrev, hside, hrung] at h
  linarith

/-- Read two words from a table of independent letters. Their labels agree exactly
off the resampled block, so their expected squared distance is its pair variance. -/
private theorem expect_dist_labels [Nonempty A] {Y : Type*} [MetricSpace Y]
    (g : (ι → A) → Y) (S : Finset ι) (p q : ι → Bool × Bool)
    (h : ∀ i, p i = q i ↔ i ∉ S) :
    (𝔼 z : ι × Bool × Bool → A,
      dist (g fun i => z (i, p i)) (g fun i => z (i, q i)) ^ 2) = pv g S := by
  -- Complete the two labels to an injection by filling the unused slots outside S.
  let r (i : ι) := if i ∈ S then q i else (!(p i).1, (p i).2)
  have hr (i : ι) : p i ≠ r i := by
    by_cases hi : i ∈ S
    · simpa [r, hi] using mt (h i).mp (not_not.mpr hi)
    · intro he
      have := congrArg Prod.fst he
      simp [r, hi] at this
  let e : Bool × ι ↪ ι × Bool × Bool :=
    ⟨fun x => (x.2, if x.1 then r x.2 else p x.2), by
      rintro ⟨a, i⟩ ⟨b, j⟩ he
      have hij : i = j := congrArg Prod.fst he
      subst j
      cases a <;> cases b <;> simp [hr i, (hr i).symm] at he ⊢⟩
  let F (x : (ι → A) × (ι → A)) := dist (g x.1) (g (S.piecewise x.2 x.1)) ^ 2
  let split := (Equiv.curry Bool ι A).trans (Equiv.boolArrowEquivProd (ι → A))
  calc
    _ = 𝔼 z, F (split (z ∘ e)) := by
      refine expect_congr rfl fun z _ => ?_
      have eq : S.piecewise (fun i => z (i, r i)) (fun i => z (i, p i)) =
          (fun i => z (i, q i)) := by
        funext i
        by_cases hi : i ∈ S
        · simp [hi, r]
        · simp [hi, (h i).mpr hi]
      exact congrArg (fun y => dist (g fun i => z (i, p i)) (g y) ^ 2) eq.symm
    _ = 𝔼 x, F (split x) := Fintype.expect_comp_embedding e (fun x => F (split x))
    _ = 𝔼 x, F x := Fintype.expect_equiv split _ _ fun _ => rfl
    _ = pv g S := Fintype.expect_prod_type F

/-- Pair variance is subadditive, including when the blocks overlap. -/
theorem pv_union_le {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y] (g : (ι → A) → Y)
    (S S' : Finset ι) : pv g (S ∪ S') ≤ pv g S + pv g S' := by
  rcases isEmpty_or_nonempty A with h | h
  · have hd (x y : ι → A) : dist (g x) (g y) = 0 := by rw [Subsingleton.elim x y, dist_self]
    simp [pv, hd]
  -- Each bit changes on one block. In the overlap all four corners use distinct letters.
  let a (_ : ι) := (false, false)
  let b (i : ι) := (decide (i ∈ S), false)
  let c (i : ι) := (decide (i ∈ S), decide (i ∈ S'))
  let d (i : ι) := (false, decide (i ∈ S'))
  let f (z : ι × Bool × Bool → A) (p : ι → Bool × Bool) := g fun i => z (i, p i)
  have hq : 0 ≤ 𝔼 z, quadDefect (f z a) (f z b) (f z c) (f z d) :=
    expect_nonneg fun _ _ => quadDefect_nonneg _ _ _ _
  simp only [quadDefect, f, expect_add_distrib, expect_sub_distrib] at hq
  rw [expect_dist_labels g S a b, expect_dist_labels g S' b c,
    expect_dist_labels g S c d, expect_dist_labels g S' d a,
    expect_dist_labels g (S ∪ S') a c, expect_dist_labels g (S ∪ S') b d] at hq
  · linarith
  all_goals simp [a, b, c, d]

/-- The cost of resampling a uniform word on a block is bounded by the sum of
the costs for the individual coordinates. -/
theorem pv_le_sum_pv_singleton {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]
    (g : (ι → A) → Y) (T : Finset ι) : pv g T ≤ ∑ r ∈ T, pv g {r} := by
  induction T using Finset.induction_on with
  | empty => simp [pv]
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi, ← Finset.singleton_union]
    exact (pv_union_le g {i} T).trans (add_le_add_right ih _)

variable {M : HadamardClass}

/-- Averaging singleton exchange over active blocks gives `V l ≤ l * V 1`.
An active set with fewer than `l` coordinates contributes zero to the left. -/
theorem V_le_mul_V_one (L : GridLaw M ι A) (l : ℕ) : L.V l ≤ l * L.V 1 := by
  unfold V E
  rw [mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (L.p_nonneg ω)
  let T := L.act ω
  let g := L.g ω
  change (𝔼 S ∈ T.powersetCard l, pv g S) ≤ l * 𝔼 S ∈ T.powersetCard 1, pv g S
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [pv]
  by_cases h : l ≤ T.card
  · refine (expect_le_expect fun S _ => pv_le_sum_pv_singleton g S).trans_eq ?_
    have hswap : ∑ S ∈ T.powersetCard l, ∑ i ∈ S, pv g {i} =
        ∑ i ∈ T, ∑ _S ∈ (T.powersetCard l).filter ({i} ⊆ ·), pv g {i} := by
      refine sum_comm' fun S i => ?_
      simp only [mem_filter, singleton_subset_iff, and_assoc]
      exact ⟨fun ⟨hS, hi⟩ => ⟨hS, hi, (mem_powersetCard.mp hS).1 hi⟩,
        fun h => ⟨h.1, h.2.1⟩⟩
    rw [expect_eq_sum_div_card, hswap, card_powersetCard, powersetCard_one, expect_eq_sum_div_card,
      card_map, sum_map]
    simp only [Function.Embedding.coeFn_mk]
    rw [mul_div_assoc', mul_sum, sum_div, sum_div]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_const, card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr hi)
      (by simpa using (show 1 ≤ l from hl)), card_singleton, nsmul_eq_mul]
    have hT : 0 < T.card := hl.trans_le h
    rw [div_eq_div_iff (by exact_mod_cast (Nat.choose_pos h).ne') (by positivity)]
    have hc := Nat.choose_mul (n := T.card) (k := l) (s := 1) hl
    simp only [Nat.choose_one_right] at hc
    have hc' : (T.card.choose l : ℝ) * l = T.card * ((T.card - 1).choose (l - 1) : ℝ) := by
      exact_mod_cast hc
    linear_combination -(pv g {i}) * hc'
  · rw [powersetCard_eq_empty.mpr (not_le.mp h), expect_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => sq_nonneg _)

end Cslib.CAT0.GridLaw
