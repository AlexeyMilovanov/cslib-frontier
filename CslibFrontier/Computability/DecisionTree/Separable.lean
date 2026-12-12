/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Leaves
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Data.Finset.Quantile
import Mathlib.Tactic.Ring

/-!
# Large rectangles in separable and bi-monotone comparison trees

A separable comparison tests whether the sum of one score from each side meets a threshold.
More generally, a bi-monotone comparison combines one real score from each side using a Boolean
kernel that is monotone in each score separately. The scores may be arbitrary real-valued
functions; neither distinct scores nor linearity is required. Every nonempty finite product domain
contains a rectangle routed to one leaf whose sides lose at most the structural leaf count of the
tree.

## Main definitions

* `Cslib.BiMonotoneComparison`: a comparison whose Boolean kernel is monotone in each real score
  separately.
* `Cslib.BiMonotoneComparison.ofMax`, `Cslib.BiMonotoneComparison.ofMin`: threshold comparisons of
  the maximum and minimum of two scores.
* `Cslib.SeparableComparison`: a threshold comparison of the sum of two separate scores.

## Main results

* `Cslib.BiMonotoneComparison.exists_rectangle`, `Cslib.SeparableComparison.exists_rectangle`:
  the finite quantile alternative.
* `Cslib.DecisionTree.exists_weighted_leaf_rectangle`: the common-leaf bound for real weights
  of positive total on each side.
* `Cslib.DecisionTree.exists_leaf_rectangle_biMonotone`,
  `Cslib.DecisionTree.exists_leaf_rectangle`: a rectangle reaches one leaf, with side losses
  bounded by the number of leaves.
* `Cslib.DecisionTree.card_mul_le_mul_leafCount_sq_biMonotone`,
  `Cslib.DecisionTree.card_mul_le_mul_leafCount_sq`: a monochromatic-area bound forces many leaves.

## References

* [*Threshold Circuits as Decision Trees and Finite-State Programs*, Lemma 2.1, Theorem 2.2, and
  Theorem 2.6][ThresholdCircuitRepresentations2026]
-/

@[expose] public section

namespace Cslib

/-- A bi-monotone comparison applies a Boolean combiner that is monotone in each real score
separately. Queries with a nonincreasing score direction are represented by negating that
score. -/
structure BiMonotoneComparison (X Y : Type*) where
  /-- The left score. -/
  left : X → ℝ
  /-- The right score. -/
  right : Y → ℝ
  /-- The Boolean combiner of the two scores. -/
  kernel : ℝ → ℝ → Bool
  /-- The combiner is monotone in the left score for each fixed right score. -/
  monotone_left : ∀ b, Monotone (fun a => kernel a b)
  /-- The combiner is monotone in the right score for each fixed left score. -/
  monotone_right : ∀ a, Monotone (fun b => kernel a b)

namespace BiMonotoneComparison

variable {X Y : Type*}

/-- The answer to a bi-monotone comparison. -/
def eval (q : BiMonotoneComparison X Y) (x : X) (y : Y) : Bool :=
  q.kernel (q.left x) (q.right y)

/-- Compare the maximum of two scores against a threshold: the disjunction of one left-only and
one right-only threshold. -/
noncomputable def ofMax (left : X → ℝ) (right : Y → ℝ) (threshold : ℝ) :
    BiMonotoneComparison X Y where
  left := left
  right := right
  kernel a b := decide (threshold ≤ max a b)
  monotone_left b a₁ a₂ ha := by
    by_cases h : threshold ≤ max a₁ b <;>
      simp [h, fun h : threshold ≤ max a₁ b => h.trans (max_le_max_right b ha)]
  monotone_right a b₁ b₂ hb := by
    by_cases h : threshold ≤ max a b₁ <;>
      simp [h, fun h : threshold ≤ max a b₁ => h.trans (max_le_max_left a hb)]

@[simp]
theorem eval_ofMax (left : X → ℝ) (right : Y → ℝ) (threshold : ℝ) (x : X) (y : Y) :
    (ofMax left right threshold).eval x y = decide (threshold ≤ max (left x) (right y)) :=
  rfl

/-- Compare the minimum of two scores against a threshold: the conjunction of one left-only and
one right-only threshold. -/
noncomputable def ofMin (left : X → ℝ) (right : Y → ℝ) (threshold : ℝ) :
    BiMonotoneComparison X Y where
  left := left
  right := right
  kernel a b := decide (threshold ≤ min a b)
  monotone_left b a₁ a₂ ha := by
    by_cases h : threshold ≤ min a₁ b <;>
      simp [h, fun h : threshold ≤ min a₁ b => h.trans (min_le_min_right b ha)]
  monotone_right a b₁ b₂ hb := by
    by_cases h : threshold ≤ min a b₁ <;>
      simp [h, fun h : threshold ≤ min a b₁ => h.trans (min_le_min_left a hb)]

@[simp]
theorem eval_ofMin (left : X → ℝ) (right : Y → ℝ) (threshold : ℝ) (x : X) (y : Y) :
    (ofMin left right threshold).eval x y = decide (threshold ≤ min (left x) (right y)) :=
  rfl

/-- Either the false branch retains proportion `a` on both sides, or the true branch retains
proportion `1 - a` on both sides. The selected sides are nonempty, including when scores tie. -/
theorem exists_rectangle (q : BiMonotoneComparison X Y) (A : Finset X) (B : Finset Y)
    (hA : A.Nonempty) (hB : B.Nonempty) {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    ∃ (b : Bool) (A' : Finset X) (B' : Finset Y), A' ⊆ A ∧ B' ⊆ B ∧
      A'.Nonempty ∧ B'.Nonempty ∧
      (if b then 1 - a else a) * A.card ≤ (A'.card : ℝ) ∧
      (if b then 1 - a else a) * B.card ≤ (B'.card : ℝ) ∧
      ∀ x ∈ A', ∀ y ∈ B', q.eval x y = b := by
  classical
  obtain ⟨x₀, hx₀, hxlo, hxhi⟩ := A.exists_quantile hA q.left ha ha₁
  obtain ⟨y₀, hy₀, hylo, hyhi⟩ := B.exists_quantile hB q.right ha ha₁
  let A' := A.filter fun x =>
    if q.eval x₀ y₀ then q.left x₀ ≤ q.left x else q.left x ≤ q.left x₀
  let B' := B.filter fun y =>
    if q.eval x₀ y₀ then q.right y₀ ≤ q.right y else q.right y ≤ q.right y₀
  refine ⟨q.eval x₀ y₀, A', B', Finset.filter_subset _ _, Finset.filter_subset _ _,
    ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, by split_ifs <;> exact le_rfl⟩⟩,
    ⟨y₀, Finset.mem_filter.mpr ⟨hy₀, by split_ifs <;> exact le_rfl⟩⟩, ?_⟩
  cases hq : q.eval x₀ y₀
  · refine ⟨by simpa only [A', hq, Bool.false_eq_true, ↓reduceIte] using hxlo,
      by simpa only [B', hq, Bool.false_eq_true, ↓reduceIte] using hylo, fun x hx y hy => ?_⟩
    simp only [A', B', hq, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter] at hx hy
    exact le_antisymm (hq ▸ (q.monotone_left _ hx.2).trans (q.monotone_right _ hy.2))
      (Bool.false_le _)
  · refine ⟨by simpa only [A', hq, ↓reduceIte] using hxhi,
      by simpa only [B', hq, ↓reduceIte] using hyhi, fun x hx y hy => ?_⟩
    simp only [A', B', hq, ↓reduceIte, Finset.mem_filter] at hx hy
    exact le_antisymm (Bool.le_true _)
      (hq ▸ (q.monotone_left _ hx.2).trans (q.monotone_right _ hy.2))

end BiMonotoneComparison

/-- A comparison of the sum of two independent scores against a threshold. -/
structure SeparableComparison (X Y : Type*) where
  /-- The left score. -/
  left : X → ℝ
  /-- The right score. -/
  right : Y → ℝ
  /-- Equality at this threshold takes the `true` branch. -/
  threshold : ℝ

namespace SeparableComparison

variable {X Y : Type*}

/-- The answer to a separable comparison. -/
noncomputable def eval (q : SeparableComparison X Y) (x : X) (y : Y) : Bool :=
  decide (q.threshold ≤ q.left x + q.right y)

/-- Every separable comparison is a bi-monotone comparison with additive threshold kernel. -/
noncomputable def toBiMonotone (q : SeparableComparison X Y) : BiMonotoneComparison X Y where
  left := q.left
  right := q.right
  kernel a b := decide (q.threshold ≤ a + b)
  monotone_left b a₁ a₂ ha := by
    by_cases h : q.threshold ≤ a₁ + b <;>
      simp [h, fun h : q.threshold ≤ a₁ + b => h.trans (add_le_add_left ha b)]
  monotone_right a b₁ b₂ hb := by
    by_cases h : q.threshold ≤ a + b₁ <;>
      simp [h, fun h : q.threshold ≤ a + b₁ => h.trans (add_le_add_right hb a)]

@[simp]
theorem eval_toBiMonotone (q : SeparableComparison X Y) (x : X) (y : Y) :
    q.toBiMonotone.eval x y = q.eval x y :=
  rfl

/-- Either the false branch retains proportion `a` on both sides, or the true branch retains
proportion `1 - a` on both sides. The selected sides are nonempty, including when scores tie. -/
theorem exists_rectangle (q : SeparableComparison X Y) (A : Finset X) (B : Finset Y)
    (hA : A.Nonempty) (hB : B.Nonempty) {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    ∃ (b : Bool) (A' : Finset X) (B' : Finset Y), A' ⊆ A ∧ B' ⊆ B ∧
      A'.Nonempty ∧ B'.Nonempty ∧
      (if b then 1 - a else a) * A.card ≤ (A'.card : ℝ) ∧
      (if b then 1 - a else a) * B.card ≤ (B'.card : ℝ) ∧
      ∀ x ∈ A', ∀ y ∈ B', q.eval x y = b :=
  q.toBiMonotone.exists_rectangle A B hA hB ha ha₁

end SeparableComparison

namespace DecisionTree

variable {X Y β : Type*}

/-- Retain the target mass on each side for one of the two branches. For a fixed row, test
whether enough columns answer false. Among the rows that pass, a maximum left score works
for all of them. Among the others, a minimum left score works for the true branch. -/
private theorem split_mass (q : BiMonotoneComparison X Y)
    (A : Finset X) (B : Finset Y) (μ : X → ℝ) (ν : Y → ℝ)
    {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hA : a + c ≤ ∑ x ∈ A, μ x) (hB : b + d ≤ ∑ y ∈ B, ν y) :
    ∃ (s : Bool) (U : Finset X) (V : Finset Y), U ⊆ A ∧ V ⊆ B ∧
      (if s then c else a) ≤ ∑ x ∈ U, μ x ∧ (if s then d else b) ≤ ∑ y ∈ V, ν y ∧
      ∀ x ∈ U, ∀ y ∈ V, q.eval x y = s := by
  classical
  let low (x : X) (y : Y) := q.eval x y = false
  let good (x : X) := b ≤ ∑ y ∈ B with low x y, ν y
  by_cases h : a ≤ ∑ x ∈ A with good x, μ x
  · obtain ⟨x₀, hx₀, hmax⟩ := (A.filter good).exists_max_image q.left
      (Finset.nonempty_of_sum_ne_zero (ha.trans_le h).ne')
    refine ⟨false, _, B.filter (low x₀), Finset.filter_subset _ _, Finset.filter_subset _ _,
      h, (Finset.mem_filter.mp hx₀).2, ?_⟩
    intro x hx y hy
    have h₀ : q.eval x₀ y = false := (Finset.mem_filter.mp hy).2
    exact le_antisymm ((q.monotone_left _ (hmax x hx)).trans_eq h₀) (Bool.false_le _)
  · have h' : c ≤ ∑ x ∈ A with ¬good x, μ x := by
      rw [← A.sum_filter_add_sum_filter_not good μ] at hA
      exact le_of_add_le_add_left ((add_le_add_left (not_le.mp h).le _).trans hA)
    obtain ⟨x₀, hx₀, hmin⟩ := (A.filter fun x => ¬good x).exists_min_image q.left
      (Finset.nonempty_of_sum_ne_zero (hc.trans_le h').ne')
    refine ⟨true, _, B.filter (fun y => ¬low x₀ y), Finset.filter_subset _ _,
      Finset.filter_subset _ _, h', ?_, ?_⟩
    · have h₀ : ¬good x₀ := (Finset.mem_filter.mp hx₀).2
      rw [← B.sum_filter_add_sum_filter_not (low x₀) ν] at hB
      exact le_of_add_le_add_left ((add_le_add_left (not_le.mp h₀).le _).trans hB)
    · intro x hx y hy
      have h₀ : q.eval x₀ y = true := by
        simpa only [low, Bool.not_eq_false] using (Finset.mem_filter.mp hy).2
      exact le_antisymm (Bool.le_true _) (h₀.symm.trans_le (q.monotone_left _ (hmin x hx)))

/-- Weighted common-leaf rectangle for a bi-monotone comparison tree. Each side retains at
least a `1 / leafCount` fraction of its original mass. Only the two totals need be positive,
so even signed weights are allowed. For probability weights this gives the product-distribution
bound discussed after Corollary 2.3 of [ThresholdCircuitRepresentations2026]. -/
theorem exists_weighted_leaf_rectangle (t : DecisionTree (BiMonotoneComparison X Y) β)
    (A : Finset X) (B : Finset Y) (μ : X → ℝ) (ν : Y → ℝ)
    (hA : 0 < ∑ x ∈ A, μ x) (hB : 0 < ∑ y ∈ B, ν y) :
    ∃ (U : Finset X) (V : Finset Y) (p : List Bool), U ⊆ A ∧ V ⊆ B ∧
      (∑ x ∈ A, μ x) / t.leafCount ≤ ∑ x ∈ U, μ x ∧
      (∑ y ∈ B, ν y) / t.leafCount ≤ ∑ y ∈ V, ν y ∧
      ∀ x ∈ U, ∀ y ∈ V, t.path (fun q => q.eval x y) = p := by
  -- Keep a fixed target for each side. A subtree must retain one target per leaf.
  have hL : (0 : ℝ) < t.leafCount := Nat.cast_pos.mpr t.leafCount_pos
  suffices ∀ a b : ℝ, 0 < a → 0 < b →
      t.leafCount * a ≤ ∑ x ∈ A, μ x → t.leafCount * b ≤ ∑ y ∈ B, ν y →
      ∃ (U : Finset X) (V : Finset Y) (p : List Bool), U ⊆ A ∧ V ⊆ B ∧
        a ≤ ∑ x ∈ U, μ x ∧ b ≤ ∑ y ∈ V, ν y ∧
        ∀ x ∈ U, ∀ y ∈ V, t.path (fun q => q.eval x y) = p from
    this _ _ (div_pos hA hL) (div_pos hB hL)
      (mul_div_cancel₀ _ hL.ne').le (mul_div_cancel₀ _ hL.ne').le
  clear hA hB hL
  intro a b ha hb
  induction t generalizing A B with
  | leaf z =>
    simp only [leafCount, Nat.cast_one, one_mul]
    exact fun hA hB => ⟨A, B, [], Finset.Subset.refl _, Finset.Subset.refl _, hA, hB,
      fun _ _ _ _ => rfl⟩
  | node q l r ihl ihr =>
    simp only [leafCount, Nat.cast_add, add_mul]
    intro hA hB
    obtain ⟨s, U, V, hU, hV, hu, hv, hq⟩ := split_mass q A B μ ν
      (mul_pos (Nat.cast_pos.mpr l.leafCount_pos) ha)
      (mul_pos (Nat.cast_pos.mpr r.leafCount_pos) ha) hA hB
    obtain ⟨U', V', p, hU', hV', hu', hv', hp⟩ :=
      (show ∃ (S : Finset X) (T : Finset Y) (p : List Bool), S ⊆ U ∧ T ⊆ V ∧
          a ≤ ∑ x ∈ S, μ x ∧ b ≤ ∑ y ∈ T, ν y ∧
          ∀ x ∈ S, ∀ y ∈ T, (if s then r else l).path (fun q => q.eval x y) = p from by
        cases s
        · exact ihl _ _ hu hv
        · exact ihr _ _ hu hv)
    refine ⟨U', V', s :: p, hU'.trans hU, hV'.trans hV, hu', hv', ?_⟩
    intro x hx y hy
    have h := hp x hx y hy
    rw [path, hq x (hU' hx) y (hV' hy)]
    cases s <;> exact congrArg (List.cons _) h

/-- A nonempty product domain contains a rectangle reaching one leaf of a bi-monotone comparison
tree, with at most the leaf count lost from each side. The natural-number inequalities are the
division-free form of `|A'| ≥ |A| / L` and `|B'| ≥ |B| / L`. -/
theorem exists_leaf_rectangle_biMonotone (t : DecisionTree (BiMonotoneComparison X Y) β)
    (A : Finset X) (B : Finset Y) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ (A' : Finset X) (B' : Finset Y) (p : List Bool), A' ⊆ A ∧ B' ⊆ B ∧
      A'.Nonempty ∧ B'.Nonempty ∧ A.card ≤ A'.card * t.leafCount ∧ B.card ≤ B'.card * t.leafCount ∧
      ∀ x ∈ A', ∀ y ∈ B', t.path (fun q => q.eval x y) = p := by
  obtain ⟨U, V, p, hU, hV, hu, hv, hp⟩ := t.exists_weighted_leaf_rectangle A B
    (fun _ => 1) (fun _ => 1) (by simpa using hA.card_pos) (by simpa using hB.card_pos)
  have hL : (0 : ℝ) < t.leafCount := Nat.cast_pos.mpr t.leafCount_pos
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, div_le_iff₀ hL] at hu hv
  have h₁ : A.card ≤ U.card * t.leafCount := by exact_mod_cast hu
  have h₂ : B.card ≤ V.card * t.leafCount := by exact_mod_cast hv
  exact ⟨U, V, p, hU, hV, Finset.card_pos.mp (Nat.pos_of_mul_pos_right (hA.card_pos.trans_le h₁)),
    Finset.card_pos.mp (Nat.pos_of_mul_pos_right (hB.card_pos.trans_le h₂)), h₁, h₂, hp⟩

/-- A bound on monochromatic rectangle area forces a squared lower bound on the leaf count of a
bi-monotone comparison tree. This is the division-free form of `L ≥ √(|A| |B| / R)`. -/
theorem card_mul_le_mul_leafCount_sq_biMonotone (t : DecisionTree (BiMonotoneComparison X Y) β)
    (A : Finset X) (B : Finset Y) (hA : A.Nonempty) (hB : B.Nonempty) {R : ℕ}
    (hR : ∀ (A' : Finset X), A' ⊆ A → ∀ (B' : Finset Y), B' ⊆ B → ∀ z,
      (∀ x ∈ A', ∀ y ∈ B', t.eval (fun q => q.eval x y) = z) → A'.card * B'.card ≤ R) :
    A.card * B.card ≤ R * t.leafCount ^ 2 := by
  obtain ⟨A', B', p, hA', hB', ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, hAc, hBc, hp⟩ :=
    t.exists_leaf_rectangle_biMonotone A B hA hB
  have harea := hR A' hA' B' hB' (t.eval fun q => q.eval x₀ y₀) fun x hx y hy =>
    t.eval_eq_of_path_eq ((hp x hx y hy).trans (hp x₀ hx₀ y₀ hy₀).symm)
  calc A.card * B.card ≤ (A'.card * t.leafCount) * (B'.card * t.leafCount) := by gcongr
    _ = (A'.card * B'.card) * t.leafCount ^ 2 := by ring
    _ ≤ R * t.leafCount ^ 2 := Nat.mul_le_mul_right _ harea

/-- A nonempty product domain contains a rectangle reaching one leaf, with at most the leaf
count lost from each side. The natural-number inequalities are the division-free form of
`|A'| ≥ |A| / L` and `|B'| ≥ |B| / L`. -/
theorem exists_leaf_rectangle (t : DecisionTree (SeparableComparison X Y) β)
    (A : Finset X) (B : Finset Y) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ (A' : Finset X) (B' : Finset Y) (p : List Bool), A' ⊆ A ∧ B' ⊆ B ∧
      A'.Nonempty ∧ B'.Nonempty ∧ A.card ≤ A'.card * t.leafCount ∧ B.card ≤ B'.card * t.leafCount ∧
      ∀ x ∈ A', ∀ y ∈ B', t.path (fun q => q.eval x y) = p := by
  simpa [Function.comp_def] using
    (t.mapQueries SeparableComparison.toBiMonotone).exists_leaf_rectangle_biMonotone A B hA hB

/-- A bound on monochromatic rectangle area forces a squared lower bound on the leaf count.
This is the division-free form of `L ≥ √(|A| |B| / R)`. -/
theorem card_mul_le_mul_leafCount_sq (t : DecisionTree (SeparableComparison X Y) β)
    (A : Finset X) (B : Finset Y) (hA : A.Nonempty) (hB : B.Nonempty) {R : ℕ}
    (hR : ∀ (A' : Finset X), A' ⊆ A → ∀ (B' : Finset Y), B' ⊆ B → ∀ z,
      (∀ x ∈ A', ∀ y ∈ B', t.eval (fun q => q.eval x y) = z) → A'.card * B'.card ≤ R) :
    A.card * B.card ≤ R * t.leafCount ^ 2 := by
  have h := (t.mapQueries SeparableComparison.toBiMonotone).card_mul_le_mul_leafCount_sq_biMonotone
    A B hA hB fun A' hA' B' hB' z hz => hR A' hA' B' hB' z fun x hx y hy => by
      simpa [Function.comp_def] using hz x hx y hy
  simpa using h

end DecisionTree

end Cslib
