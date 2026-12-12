/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CutRank
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cut rank of shifted copies of one quadratic form

A permutation for each row determines the column in which each bit participates.
All columns may use the same matrix. Restricting a cut to each column gives a
lower bound on polar rank by summing the polar ranks of the individual copies.

For each column the rows of a fixed cut are sampled independently, with possibly
different inclusion probabilities. Their expected number is the size of the cut
divided by the column count. Hoeffding bounds the additive imbalance, and a
multiplicative Chernoff lower tail sharpens the row-shift loss for sparse cuts.
A union bound allows arbitrary dependence between different columns.

## Main definitions

* `Matrix.shiftedBlocks` copies a matrix across columns with per-row column permutations.

## Main results

* `Matrix.sum_cutRank_le_shiftedBlocks` sums the polar ranks of the copies.
* `Matrix.ncard_bad_shiftedBlocks_le` amplifies a rank estimate on small cuts.
* `Matrix.ncard_bad_shiftedBlocks_mul_le` gives a multiplicative sparse-cut variant.
-/

public section

namespace Matrix

open Set

/-- Row classes supported on disjoint column classes contribute additively to rank. -/
private theorem sum_blockRank_le_of_labels {ι κ α K : Type*} [Field K] [Finite κ]
    (M : Matrix ι κ K) (X : Set ι) (Y : Set κ) (f : ι → α) (g : κ → α)
    (h : ∀ i ∈ X, ∀ j ∈ Y, f i ≠ g j → M i j = 0) (s : Finset α) :
    ∑ a ∈ s, M.blockRank {i | i ∈ X ∧ f i = a} Y ≤ M.blockRank X Y := by
  classical
  let R (t : Finset α) := {i | i ∈ X ∧ f i ∈ t}
  suffices ∀ t : Finset α, ∑ a ∈ t, M.blockRank {i | i ∈ X ∧ f i = a} Y ≤
      M.blockRank (R t) Y from
    (this s).trans (M.blockRank_mono_left Y fun _ hi => hi.1)
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    refine (Nat.add_le_add_left ih _).trans (M.add_blockRank_le_of_disjoint
      (T₁ := {j | g j = a}) (T₂ := {j | g j ∈ t}) ?_ ?_ ?_ ?_ ?_)
    · exact fun i hi => ⟨hi.1, Finset.mem_insert.mpr (Or.inl hi.2)⟩
    · exact fun i hi => ⟨hi.1, Finset.mem_insert_of_mem hi.2⟩
    · exact disjoint_left.mpr fun j hj hj' =>
        ha ((show g j = a from hj) ▸ (show g j ∈ t from hj'))
    · exact fun i hi j hj hn => h i hi.1 j hj fun e => hn (e.symm.trans hi.2)
    · intro i hi j hj hn
      apply h i hi.1 j hj
      intro e
      exact hn (show g j ∈ t from e ▸ (show f i ∈ t from hi.2))

/-- Copy a matrix across columns, after permuting column labels separately for each row. -/
@[expose] def shiftedBlocks {ι α K : Type*} [Zero K] [DecidableEq α]
    (M : Matrix ι ι K) (p : ι → Equiv.Perm α) :
    Matrix (ι × α) (ι × α) K :=
  Matrix.of fun i j => if p i.1 i.2 = p j.1 j.2 then M i.1 j.1 else 0

section Rank

variable {ι α K : Type*} [Field K] [Fintype α] [Finite ι] [DecidableEq α]

/-- Every column contributes its entire polar cut rank, even if the same matrix
is reused in all columns. -/
theorem sum_cutRank_le_shiftedBlocks (M : Matrix ι ι K) (p : ι → Equiv.Perm α)
    (X : Set (ι × α)) :
    ∑ a, (M + Mᵀ).cutRank {i | (i, (p i).symm a) ∈ X} ≤
      (M.shiftedBlocks p + (M.shiftedBlocks p)ᵀ).cutRank X := by
  let A := M.shiftedBlocks p + (M.shiftedBlocks p)ᵀ
  let f := fun i : ι × α => p i.1 i.2
  have h (i) (_ : i ∈ X) (j) (_ : j ∈ Xᶜ) (hne : f i ≠ f j) : A i j = 0 := by
    simp only [f] at hne
    simp [A, shiftedBlocks, hne, Ne.symm hne]
  refine le_trans (Finset.sum_le_sum fun a _ => ?_)
    (A.sum_blockRank_le_of_labels X Xᶜ f f h Finset.univ)
  let e (i : ι) := (i, (p i).symm a)
  have he : Function.Injective e := fun _ _ h => congrArg Prod.fst h
  have hm : A.submatrix e e = M + Mᵀ := by
    ext i j
    simp [A, shiftedBlocks, e]
  unfold cutRank
  rw [← hm, blockRank_submatrix A he he]
  refine A.blockRank_mono ?_ ?_
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨hi, (p i).apply_symm_apply a⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact hi

end Rank

/-! ## Rank loss for a random shift in each row -/

variable {α β K : Type*} [Fintype α] [Fintype β] [Field K] {m : ℕ}

private theorem indicator_sum_eq_ncard {ι : Type*} [Fintype ι] (P : ι → Prop)
    [DecidablePred P] :
    (∑ i, if P i then (1 : ℝ) else 0) = {i | P i}.ncard := by
  rw [Finset.sum_boole, ← Set.toFinset_ofPred, Set.toFinset_card, Set.fintypeCard_eq_ncard]

private theorem ncard_prod_fibers {ι β : Type*} [Finite β] [Fintype ι]
    (P : ι → β → Prop) :
    ({x : ι × β | P x.1 x.2}.ncard : ℝ) = ∑ i, ({b | P i b}.ncard : ℝ) := by
  classical
  let _ := Fintype.ofFinite β
  rw [← indicator_sum_eq_ncard, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => indicator_sum_eq_ncard (P i)

private theorem ncard_bad_product {ι : Type*} [Fintype ι] (A : Set ι)
    (P : ι → β → Prop) {p q : ℝ} (hq : 0 ≤ q)
    (hA : (A.ncard : ℝ) ≤ Fintype.card ι * p)
    (hP : ∀ i ∉ A, ({b | P i b}.ncard : ℝ) ≤ Fintype.card β * q) :
    ({x : ι × β | P x.1 x.2}.ncard : ℝ) ≤ Fintype.card (ι × β) * (p + q) := by
  classical
  rw [ncard_prod_fibers P]
  calc
    _ ≤ ∑ i, ((if i ∈ A then (1 : ℝ) else 0) * Fintype.card β + Fintype.card β * q) := by
      apply Finset.sum_le_sum
      intro i _
      split
      · rw [one_mul]
        have he := Set.ncard_le_ncard (subset_univ {b | P i b})
        rw [Set.ncard_univ, Nat.card_eq_fintype_card] at he
        exact (Nat.cast_le.mpr he).trans (le_add_of_nonneg_right (by positivity))
      · rename_i hi
        rw [zero_mul, zero_add]
        exact hP i hi
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, indicator_sum_eq_ncard, Set.ofPred_mem_eq,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
      exact (add_le_add_left (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)) _).trans_eq
        (by ring)

private theorem mean_hit_count (X : Set (Fin m × α)) [DecidablePred (· ∈ X)]
    (e : α ≃ α) :
    (∑ i, ∑ a, (Fintype.card α : ℝ)⁻¹ * (if (i, e a) ∈ X then (1 : ℝ) else 0)) =
      (X.ncard : ℝ) / Fintype.card α := by
  simp only [← Finset.mul_sum]
  have he (i : Fin m) :
      (∑ a, if (i, e a) ∈ X then (1 : ℝ) else 0) =
        ∑ a, if (i, a) ∈ X then (1 : ℝ) else 0 :=
    e.sum_comp fun a => if (i, a) ∈ X then (1 : ℝ) else 0
  simp_rw [he]
  rw [← Fintype.sum_prod_type (fun u => if u ∈ X then (1 : ℝ) else 0),
    indicator_sum_eq_ncard, Set.ofPred_mem_eq]
  rw [div_eq_inv_mul]

private theorem good_fiber_size (X : Set (Fin m × α)) [Nonempty α] {γ : ℝ} {u : ℕ}
    (hX : (u + m * γ) * Fintype.card α ≤ X.ncard)
    (hY : (u + m * γ) * Fintype.card α ≤ Xᶜ.ncard) (Y : Set (Fin m))
    (h : ¬(m : ℝ) * γ ≤ |(Y.ncard : ℝ) - X.ncard / (Fintype.card α : ℝ)|) :
    u ≤ Y.ncard ∧ u ≤ Yᶜ.ncard := by
  have hc : (0 : ℝ) < Fintype.card α := by positivity
  have hn : (X.ncard : ℝ) + Xᶜ.ncard = m * (Fintype.card α : ℝ) := by
    exact_mod_cast (ncard_add_ncard_compl X).trans (by simp)
  have hm : (Y.ncard : ℝ) + Yᶜ.ncard = m := by
    exact_mod_cast (ncard_add_ncard_compl Y).trans (Nat.card_fin m)
  have hx := (le_div_iff₀ hc).mpr hX
  have hy := (le_div_iff₀ hc).mpr hY
  have hs : (X.ncard : ℝ) / Fintype.card α + Xᶜ.ncard / (Fintype.card α : ℝ) = m := by
    rw [← add_div, hn, mul_div_cancel_right₀ _ hc.ne']
  obtain ⟨hl, hr⟩ := abs_lt.mp (lt_of_not_ge h)
  constructor
  · exact_mod_cast (show (u : ℝ) ≤ Y.ncard by linarith)
  · exact_mod_cast (show (u : ℝ) ≤ Yᶜ.ncard by linarith)

private theorem ncard_small_side (M : β → Matrix (Fin m) (Fin m) K) (r u : ℕ) (δ : ℝ)
    (h : ∀ Y : Set (Fin m), u ≤ Y.ncard → Y.ncard ≤ m / 2 →
      ({z | (M z + (M z)ᵀ).cutRank Y < r}.ncard : ℝ) ≤ Fintype.card β * δ)
    (Y : Set (Fin m)) (hl : u ≤ Y.ncard) (hr : u ≤ Yᶜ.ncard) :
    ({z | (M z + (M z)ᵀ).cutRank Y < r}.ncard : ℝ) ≤ Fintype.card β * δ := by
  by_cases hu : Y.ncard ≤ m / 2
  · exact h Y hl hu
  have hc : Y.ncard + Yᶜ.ncard = m := (ncard_add_ncard_compl Y).trans (Nat.card_fin m)
  have he (z : β) : (M z + (M z)ᵀ).cutRank Y = (M z + (M z)ᵀ).cutRank Yᶜ := by
    rw [← cutRank_transpose_compl, transpose_add, transpose_transpose, add_comm]
  simp_rw [he]
  exact h _ hr (by omega)

section NonemptyShift

variable [Nonempty α]

open Cslib.Probability.PMF in
private theorem ncard_shift_deviation (X : Set (Fin m × α)) (e : α ≃ α)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ({s : Fin m → α | (m : ℝ) * γ ≤
      |({i | (i, e (s i)) ∈ X}.ncard : ℝ) - X.ncard / (Fintype.card α : ℝ)|}.ncard : ℝ) ≤
      Fintype.card (Fin m → α) * (2 * Real.exp (-2 * m * γ ^ 2)) := by
  classical
  let score (i : Fin m) (a : α) := if (i, e a) ∈ X then (1 : ℝ) else 0
  have h := pi_sum_abs_sub_mean_ge_card_mul (fun _ : Fin m => uniformOfFintype α)
    score (fun i a _ => by dsimp [score]; split <;> simp) hγ
  have he (s : Fin m → α) : (∑ i, score i (s i)) = ({i | (i, e (s i)) ∈ X}.ncard : ℝ) :=
    indicator_sum_eq_ncard _
  simp only [Fintype.card_fin, uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, he] at h
  unfold score at h
  rw [mean_hit_count X e, pi_uniformOfFintype] at h
  rw [← Set.fintypeCard_eq_ncard, ← Set.toFinset_card, Set.toFinset_ofPred]
  exact card_filter_univ_le_of_toOuterMeasure_uniformOfFintype_le _ h

open Cslib.Probability.PMF in
/-- Multiplicative lower tail for independently shifted rows. If a uniformly
shifted column is expected to meet `X` at least `2 * v` times, fewer than `v`
hits occur for at most an `exp (-v / 4)` fraction of all row shifts. Unlike the
additive deviation bound, the exponent is linear in the sparse mean. -/
private theorem ncard_shift_low_le (X : Set (Fin m × α)) (e : α ≃ α) (v : ℕ)
    (hX : 2 * v * Fintype.card α ≤ X.ncard) :
    ({s : Fin m → α | {i | (i, e (s i)) ∈ X}.ncard < v}.ncard : ℝ) ≤
      Fintype.card (Fin m → α) * Real.exp (-(v : ℝ) / 4) := by
  classical
  let score (i : Fin m) (a : α) := if (i, e a) ∈ X then (1 : ℝ) else 0
  have hXr : (2 * v : ℝ) * Fintype.card α ≤ X.ncard := by exact_mod_cast hX
  have hmean : (2 * v : ℝ) ≤ ∑ i, ∑ a, ((uniformOfFintype α) a).toReal * score i a := by
    simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, score]
    rw [mean_hit_count X e]
    exact (le_div_iff₀ (by positivity)).mpr hXr
  have htail := pi_sum_le_one_sub_mul (fun _ : Fin m => uniformOfFintype α) score
    (fun i a _ => by dsimp [score]; split <;> simp) hmean (δ := (2 : ℝ)⁻¹) (by positivity)
  have hsub : {s : Fin m → α | {i | (i, e (s i)) ∈ X}.ncard < v} ⊆
      {s | ∑ i, score i (s i) ≤ (1 - (2 : ℝ)⁻¹) * (2 * v : ℝ)} := fun s hs => by
    change {i | (i, e (s i)) ∈ X}.ncard < v at hs
    change ∑ i, score i (s i) ≤ (1 - (2 : ℝ)⁻¹) * (2 * v : ℝ)
    rw [indicator_sum_eq_ncard]
    have : (({i | (i, e (s i)) ∈ X}.ncard : ℕ) : ℝ) ≤ v := Nat.cast_le.mpr (Nat.le_of_lt hs)
    linarith
  have hprob :
      ((pi fun _ : Fin m => uniformOfFintype α).toOuterMeasure
        {s | {i | (i, e (s i)) ∈ X}.ncard < v}).toReal ≤ Real.exp (-(v : ℝ) / 4) :=
    (toOuterMeasure_toReal_mono _ hsub).trans
      (htail.trans_eq (by congr 1; ring))
  rw [← Set.fintypeCard_eq_ncard]
  simpa [Fintype.card_fun] using
    card_filter_pi_le_of_toOuterMeasure_le
      (fun s : Fin m → α => {i | (i, e (s i)) ∈ X}.ncard < v) hprob

private theorem ncard_bad_column (M : β → Matrix (Fin m) (Fin m) K) (X : Set (Fin m × α))
    (e : α ≃ α) {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (r u : ℕ)
    (hX : (u + m * γ) * Fintype.card α ≤ X.ncard)
    (hY : (u + m * γ) * Fintype.card α ≤ Xᶜ.ncard)
    (h : ∀ Y : Set (Fin m), u ≤ Y.ncard → Y.ncard ≤ m / 2 →
      ({z | (M z + (M z)ᵀ).cutRank Y < r}.ncard : ℝ) ≤ Fintype.card β * δ) :
    ({w : (Fin m → α) × β |
      (M w.2 + (M w.2)ᵀ).cutRank {i | (i, e (w.1 i)) ∈ X} < r}.ncard : ℝ) ≤
        Fintype.card ((Fin m → α) × β) * (2 * Real.exp (-2 * m * γ ^ 2) + δ) := by
  refine ncard_bad_product (ι := Fin m → α) (β := β) _ (fun s z =>
    (M z + (M z)ᵀ).cutRank {i | (i, e (s i)) ∈ X} < r) hδ (ncard_shift_deviation X e hγ) ?_
  intro s hs
  obtain ⟨hl, hr⟩ := good_fiber_size X hX hY {i | (i, e (s i)) ∈ X} hs
  exact ncard_small_side M r u δ h _ hl hr

private theorem ncard_bad_column_mul (M : β → Matrix (Fin m) (Fin m) K)
    (X : Set (Fin m × α)) (e : α ≃ α) {δ : ℝ} (hδ : 0 ≤ δ) (r u : ℕ)
    (hX : 2 * u * Fintype.card α ≤ X.ncard)
    (hY : 2 * u * Fintype.card α ≤ Xᶜ.ncard)
    (h : ∀ Y : Set (Fin m), u ≤ Y.ncard → Y.ncard ≤ m / 2 →
      ({z | (M z + (M z)ᵀ).cutRank Y < r}.ncard : ℝ) ≤ Fintype.card β * δ) :
    ({w : (Fin m → α) × β |
      (M w.2 + (M w.2)ᵀ).cutRank {i | (i, e (w.1 i)) ∈ X} < r}.ncard : ℝ) ≤
        Fintype.card ((Fin m → α) × β) * (2 * Real.exp (-(u : ℝ) / 4) + δ) := by
  let A := {s : Fin m → α | {i | (i, e (s i)) ∈ X}.ncard < u} ∪
    {s : Fin m → α | {i | (i, e (s i)) ∈ Xᶜ}.ncard < u}
  have hA : (A.ncard : ℝ) ≤ Fintype.card (Fin m → α) * (2 * Real.exp (-(u : ℝ) / 4)) :=
    ((Nat.cast_le.mpr (ncard_union_le _ _)).trans_eq (Nat.cast_add _ _)).trans
      (by linarith [ncard_shift_low_le X e u hX, ncard_shift_low_le Xᶜ e u hY])
  refine ncard_bad_product (ι := Fin m → α) (β := β) A (fun s z =>
    (M z + (M z)ᵀ).cutRank {i | (i, e (s i)) ∈ X} < r) hδ hA ?_
  intro s hs
  have hs' : s ∉ {s : Fin m → α | {i | (i, e (s i)) ∈ X}.ncard < u} ∧
      s ∉ {s : Fin m → α | {i | (i, e (s i)) ∈ Xᶜ}.ncard < u} := by
    simpa only [A, mem_union, not_or] using hs
  have hl : u ≤ {i | (i, e (s i)) ∈ X}.ncard := Nat.le_of_not_gt hs'.1
  have hr : u ≤ {i | (i, e (s i)) ∈ X}ᶜ.ncard := by
    have := Nat.le_of_not_gt hs'.2
    rw [show {i | (i, e (s i)) ∈ X}ᶜ = {i | (i, e (s i)) ∈ Xᶜ} by ext; simp]
    exact this
  exact ncard_small_side M r u δ h _ hl hr

end NonemptyShift

private theorem ncard_bad_shiftedBlocks_of_column [DecidableEq α]
    (M : β → Matrix (Fin m) (Fin m) K) (p : α → Equiv.Perm α)
    (X : Set (Fin m × α)) {δ R : ℝ} (r u : ℕ)
    (hX : (u : ℝ) * Fintype.card α ≤ X.ncard)
    (hY : (u : ℝ) * Fintype.card α ≤ Xᶜ.ncard)
    (h : ∀ Y : Set (Fin m), u ≤ Y.ncard → Y.ncard ≤ m / 2 →
      ({z | (M z + (M z)ᵀ).cutRank Y < r}.ncard : ℝ) ≤ Fintype.card β * δ)
    (hb : ∀ [Nonempty α], 0 ≤ δ → ∀ a : α, ({w : (Fin m → α) × β |
      (M w.2 + (M w.2)ᵀ).cutRank {i | (i, (p (w.1 i)).symm a) ∈ X} < r}.ncard : ℝ) ≤
        Fintype.card ((Fin m → α) × β) * R) :
    ({w : (Fin m → α) × β |
      let A := (M w.2).shiftedBlocks (p ∘ w.1)
      (A + Aᵀ).cutRank X < Fintype.card α * r}.ncard : ℝ) ≤
        Fintype.card ((Fin m → α) × β) * (Fintype.card α * R) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp [Fintype.card_eq_zero]
  rcases isEmpty_or_nonempty β with hβ | hβ
  · simp [Set.eq_empty_of_isEmpty, Fintype.card_eq_zero]
  have hcardα : (0 : ℝ) < Fintype.card α := by positivity
  have hcardβ : (0 : ℝ) < Fintype.card β := by positivity
  have hXtot : (X.ncard : ℝ) + Xᶜ.ncard = m * Fintype.card α := by
    exact_mod_cast (ncard_add_ncard_compl X).trans (by simp)
  have h2u : 2 * u ≤ m := by
    have h2ur : (2 : ℝ) * u ≤ m := by nlinarith
    exact_mod_cast h2ur
  let Y : Set (Fin m) := Set.range (Fin.castLE (by omega : u ≤ m))
  have hYcard : Y.ncard = u := by
    rw [Set.ncard_range_of_injective (Fin.castLE_injective _), Nat.card_fin]
  have hδ : 0 ≤ δ :=
    nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans (h Y hYcard.ge (by omega))) hcardβ
  let B (a : α) := {w : (Fin m → α) × β |
    (M w.2 + (M w.2)ᵀ).cutRank {i | (i, (p (w.1 i)).symm a) ∈ X} < r}
  have hu : {w : (Fin m → α) × β |
      let A := (M w.2).shiftedBlocks (p ∘ w.1)
      (A + Aᵀ).cutRank X < Fintype.card α * r} ⊆ ⋃ a, B a := by
    intro w hw
    by_contra hn
    simp only [mem_ofPred_eq] at hw
    apply not_le_of_gt hw
    refine le_trans ?_ ((M w.2).sum_cutRank_le_shiftedBlocks (p ∘ w.1) X)
    have hr := Finset.sum_le_sum (s := Finset.univ) (f := fun _ : α => r)
      (g := fun a => (M w.2 + (M w.2)ᵀ).cutRank {i | (i, (p (w.1 i)).symm a) ∈ X})
      (fun a _ => le_of_not_gt fun ha => hn (mem_iUnion.mpr ⟨a, ha⟩))
    simpa using hr
  refine (Nat.cast_le.mpr ((ncard_le_ncard hu).trans (ncard_iUnion_le_of_fintype B))).trans ?_
  rw [Nat.cast_sum]
  refine (Finset.sum_le_sum fun a _ => hb hδ a).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm]

/-- Reuse one seed across randomly permuted columns. Each column label must have a
uniform preimage when the permutation parameter is uniform. If every cut with
smaller side at least `u` has rank at least `r` except with probability `δ`, rank
scales by the number of columns. The additional error comes from row sampling. -/
theorem ncard_bad_shiftedBlocks_le [DecidableEq α]
    (M : β → Matrix (Fin m) (Fin m) K)
    (p : α → Equiv.Perm α) (hp : ∀ a, Function.Bijective fun b => (p b).symm a)
    (X : Set (Fin m × α)) {γ δ : ℝ} (hγ : 0 ≤ γ) (r u : ℕ)
    (hX : (u + m * γ) * Fintype.card α ≤ X.ncard)
    (hY : (u + m * γ) * Fintype.card α ≤ Xᶜ.ncard)
    (h : ∀ Y : Set (Fin m), u ≤ Y.ncard → Y.ncard ≤ m / 2 →
      ({z | (M z + (M z)ᵀ).cutRank Y < r}.ncard : ℝ) ≤ Fintype.card β * δ) :
    ({w : (Fin m → α) × β |
      let A := (M w.2).shiftedBlocks (p ∘ w.1)
      (A + Aᵀ).cutRank X < Fintype.card α * r}.ncard : ℝ) ≤
        Fintype.card ((Fin m → α) × β) *
          (Fintype.card α * (2 * Real.exp (-2 * m * γ ^ 2) + δ)) :=
  ncard_bad_shiftedBlocks_of_column M p X r u
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (Nat.cast_nonneg _)).trans hX)
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (Nat.cast_nonneg _)).trans hY)
    h fun hδ a => ncard_bad_column M X (Equiv.ofBijective _ (hp a)) hγ hδ r u hX hY h

/-- Multiplicative variant of `ncard_bad_shiftedBlocks_le`. Requiring expected
intersection at least `2 * u` on each side gives error `2 * exp (-u / 4)`,
which is sharper than additive Hoeffding for sparse cuts. -/
theorem ncard_bad_shiftedBlocks_mul_le [DecidableEq α]
    (M : β → Matrix (Fin m) (Fin m) K)
    (p : α → Equiv.Perm α) (hp : ∀ a, Function.Bijective fun b => (p b).symm a)
    (X : Set (Fin m × α)) {δ : ℝ} (r u : ℕ)
    (hX : 2 * u * Fintype.card α ≤ X.ncard)
    (hY : 2 * u * Fintype.card α ≤ Xᶜ.ncard)
    (h : ∀ Y : Set (Fin m), u ≤ Y.ncard → Y.ncard ≤ m / 2 →
      ({z | (M z + (M z)ᵀ).cutRank Y < r}.ncard : ℝ) ≤ Fintype.card β * δ) :
    ({w : (Fin m → α) × β |
      let A := (M w.2).shiftedBlocks (p ∘ w.1)
      (A + Aᵀ).cutRank X < Fintype.card α * r}.ncard : ℝ) ≤
        Fintype.card ((Fin m → α) × β) *
          (Fintype.card α * (2 * Real.exp (-(u : ℝ) / 4) + δ)) :=
  ncard_bad_shiftedBlocks_of_column M p X r u
    (by exact_mod_cast (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left u two_pos)).trans hX)
    (by exact_mod_cast (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left u two_pos)).trans hY)
    h fun hδ a => ncard_bad_column_mul M X (Equiv.ofBijective _ (hp a)) hδ r u hX hY h

end Matrix
