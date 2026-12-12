/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Combinatorics.BernoulliSubset

/-!
# Decision trees after thinning a set of variables

A test `F` takes the set of positive coordinates as input. For each small positive set `T`,
suppose that every extension changing the answer must meet a fixed set of at most `B` further
coordinates. A residual decision tree queries an available coordinate from that set. An answer
of one adds the coordinate to `T`. Both branches remove it from the available set.

## Main results

* `exists_exceptional_sets` counts the possible sets of coordinates on long paths before the
  last thinning.
* `bernProb_no_tree_le_of_no_disjoint_extensions` derives the probability bound from small
  accepting certificates and a bound on the number of disjoint accepting extensions.
-/

public section

namespace Cslib.DecisionTree

open Finset Combinatorics.BernoulliSubset
open scoped Function

variable {ι : Type*} [DecidableEq ι]

/-- Count the sets of coordinates on paths of length `m`. Each step has at most `B` choices
of coordinate and two answers. A surviving restriction that contains none of these sets
admits a tree of depth at most `m`. -/
theorem exists_exceptional_sets (F : Finset ι → Bool) (S : Finset ι) (m B : ℕ)
    (hP : ∀ T ⊆ S, #T ≤ m → ∃ P ⊆ S \ T, #P ≤ B ∧
      ∀ Y, T ⊆ Y → Y ⊆ S → Disjoint Y P → F Y = F T) :
    ∃ E : Finset (Finset ι), #E ≤ (2 * B) ^ m ∧ (∀ D ∈ E, D ⊆ S ∧ #D = m) ∧
      ∀ R ⊆ S, (∀ D ∈ E, ¬ D ⊆ R) → ∃ t : DecisionTree ι Bool,
        t.depth ≤ m ∧ t.Computes (fun x => F (R.filter fun i => x i)) := by
  -- T records earlier positive answers, A the coordinates still available for queries.
  suffices build : ∀ (k : ℕ) (T A : Finset ι), T ⊆ S → A ⊆ S → #T + k ≤ m →
      ∃ E : Finset (Finset ι), #E ≤ (2 * B) ^ k ∧ (∀ D ∈ E, D ⊆ A ∧ #D = k) ∧
        ∀ R ⊆ A, (∀ D ∈ E, ¬ D ⊆ R) → ∃ t : DecisionTree ι Bool,
          t.depth ≤ k ∧ t.Computes (fun x => F (T ∪ R.filter fun i => x i)) by
    simpa using build m ∅ S (empty_subset _) Subset.rfl (by simp)
  intro k
  induction k with
  | zero =>
    intro T A _ _ _
    exact ⟨{∅}, by simp, by simp, fun R _ h => (h ∅ (by simp) (empty_subset R)).elim⟩
  | succ k ih =>
    intro T A hT hA hk
    obtain ⟨P, hPS, hB, hstable⟩ := hP T hT (by omega)
    let Q := A ∩ P
    let next (i : Q) (b : Bool) := cond b (insert i.val T) T
    have choices (i : Q) (b : Bool) := ih (next i b) (A.erase i.val)
      (by
        have hi := hA (mem_inter.mp i.property).1
        cases b
        · exact hT
        · exact insert_subset hi hT)
      ((erase_subset _ _).trans hA)
      (by
        have := card_insert_le i.val T
        cases b <;> simp only [next, Bool.cond_false, Bool.cond_true] <;> omega)
    choose E hE hsize htree using choices
    let extend (a : Q × Bool) := (E a.1 a.2).image (insert a.1.val)
    refine ⟨(Q.attach ×ˢ univ).biUnion extend, ?_, ?_, ?_⟩
    · refine (card_biUnion_le_card_mul _ _ ((2 * B) ^ k) fun a _ =>
        card_image_le.trans (hE a.1 a.2)).trans ?_
      rw [card_product, card_attach, card_univ, Fintype.card_bool, pow_succ', mul_comm #Q]
      exact Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ ((card_le_card inter_subset_right).trans hB))
    · intro D hD
      obtain ⟨⟨i, b⟩, _, hD'⟩ := mem_biUnion.mp hD
      obtain ⟨U, hU, rfl⟩ := mem_image.mp hD'
      obtain ⟨hUA, hcard⟩ := hsize i b U hU
      obtain ⟨hsub, hnot⟩ := subset_erase.mp hUA
      exact ⟨insert_subset (mem_inter.mp i.property).1 hsub,
        (card_insert_of_notMem hnot).trans (congrArg (· + 1) hcard)⟩
    intro R hR havoid
    by_cases h : Disjoint R P
    · refine ⟨leaf (F T), Nat.zero_le _, fun x => (hstable _ subset_union_left
        (union_subset hT ((filter_subset _ R).trans (hR.trans hA))) ?_).symm⟩
      exact disjoint_union_left.mpr ⟨(subset_sdiff.mp hPS).2.symm,
        disjoint_of_subset_left (filter_subset _ _) h⟩
    obtain ⟨i, hi, hiP⟩ := not_disjoint_iff.mp h
    let j : Q := ⟨i, mem_inter.mpr ⟨hR hi, hiP⟩⟩
    have branch (b : Bool) := htree j b (R.erase i) (erase_subset_erase _ hR) (by
      intro D hD hsub
      exact havoid (insert i D) (mem_biUnion.mpr ⟨(j, b), by simp, mem_image_of_mem _ hD⟩)
        (insert_subset hi (hsub.trans (erase_subset _ _))))
    obtain ⟨t₀, hd₀, he₀⟩ := branch false
    obtain ⟨t₁, hd₁, he₁⟩ := branch true
    refine ⟨node i t₀ t₁, Nat.succ_le_succ (max_le hd₀ hd₁), fun x => ?_⟩
    simp only [eval_node, he₀ x, he₁ x, filter_erase]
    cases hx : x i
    · rw [erase_eq_of_notMem (by simp [hx])]
      rfl
    · change F (insert i T ∪ (R.filter fun u => x u).erase i) = _
      rw [insert_union, ← union_insert, insert_erase (mem_filter.mpr ⟨hi, hx⟩)]

omit [DecidableEq ι] in
/-- Greedy packing. Each chosen set removes at most `c` available coordinates, and
the process must stop before it finds `H` pairwise disjoint sets. -/
private theorem exists_transversal (S : Finset ι) (H c : ℕ) (A : Finset ι → Prop)
    (hpack : ¬ ∃ U : Fin H → Finset ι,
      (∀ i, U i ⊆ S ∧ A (U i)) ∧ Pairwise (Disjoint on U)) :
    ∃ P ⊆ S, #P ≤ H * c ∧ ∀ D ⊆ S, #D ≤ c → Disjoint D P → ¬ A D := by
  classical
  induction H generalizing S with
  | zero =>
    exact (hpack ⟨Fin.elim0, fun i => i.elim0, fun {i} => i.elim0⟩).elim
  | succ H ih =>
    by_cases h : ∃ D ⊆ S, #D ≤ c ∧ A D
    · obtain ⟨D, hD, hc, ha⟩ := h
      have hrest : ¬ ∃ U : Fin H → Finset ι,
          (∀ i, U i ⊆ S \ D ∧ A (U i)) ∧ Pairwise (Disjoint on U) := by
        rintro ⟨U, hU, hdis⟩
        refine hpack ⟨Fin.cons D U, ?_, ?_⟩
        · rw [Fin.forall_fin_succ]
          exact ⟨⟨hD, ha⟩, fun i => ⟨(hU i).1.trans sdiff_subset, (hU i).2⟩⟩
        · rw [pairwise_fin_succ_iff]
          have hd (i) := (subset_sdiff.mp (hU i).1).2
          exact ⟨hd, fun i => (hd i).symm, hdis⟩
      obtain ⟨P, hP, hcard, hmeet⟩ := ih _ hrest
      refine ⟨P ∪ D, union_subset (hP.trans sdiff_subset) hD, ?_, ?_⟩
      · rw [Nat.succ_mul]
        exact (card_union_le _ _).trans (Nat.add_le_add hcard hc)
      · intro X hX hsize hdis
        obtain ⟨hXP, hXD⟩ := disjoint_union_right.mp hdis
        exact hmeet X (subset_sdiff.mpr ⟨hX, hXD⟩) hsize hXP
    · exact ⟨∅, empty_subset _, Nat.zero_le _, fun D hD hc _ ha => h ⟨D, hD, hc, ha⟩⟩

/-- A step in the restriction argument. Suppose every accepting input has a certificate
of size at most `c`, and no rejecting input of size at most `m` has `H` disjoint accepting
extensions. Retaining each coordinate independently with probability `p` makes the test
computable by a depth-`m` tree except with probability at most `(2 H c p)^m`. -/
theorem bernProb_no_tree_le_of_no_disjoint_extensions (F : Finset ι → Bool) (S : Finset ι)
    (m H c : ℕ) (hH : 0 < H)
    (hcert : ∀ Y ⊆ S, F Y = true → ∃ C : Finset ι, #C ≤ c ∧
      ∀ Z ⊆ S, (∀ i ∈ C, i ∈ Z ↔ i ∈ Y) → F Z = true)
    (hpack : ∀ T ⊆ S, #T ≤ m → F T = false → ¬ ∃ U : Fin H → Finset ι,
      (∀ i, U i ⊆ S \ T ∧ F (T ∪ U i) = true) ∧ Pairwise (Disjoint on U))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernProb S p (fun R => ¬ ∃ t : DecisionTree ι Bool,
      t.depth ≤ m ∧ t.Computes (fun x => F (R.filter fun i => x i))) ≤
        (2 * (H * c : ℝ) * p) ^ m := by
  have hP : ∀ T ⊆ S, #T ≤ m → ∃ P ⊆ S \ T, #P ≤ H * c ∧
      ∀ Y, T ⊆ Y → Y ⊆ S → Disjoint Y P → F Y = F T := by
    intro T hT hm
    cases ht : F T with
    | true =>
      obtain ⟨C, hC, hfix⟩ := hcert T hT ht
      refine ⟨C ∩ (S \ T), inter_subset_right,
        (card_le_card inter_subset_left).trans (hC.trans (Nat.le_mul_of_pos_left _ hH)), ?_⟩
      intro Y hTY hY hdis
      refine hfix Y hY fun i hi => ⟨fun h => ?_, fun h => hTY h⟩
      exact by_contra fun hn =>
        disjoint_left.mp hdis h (mem_inter.mpr ⟨hi, mem_sdiff.mpr ⟨hY h, hn⟩⟩)
    | false =>
      obtain ⟨P, hPS, hcard, hmeet⟩ := exists_transversal (S \ T) H c
        (fun D => F (T ∪ D) = true) (hpack T hT hm ht)
      refine ⟨P, hPS, hcard, ?_⟩
      intro Y hTY hY hdis
      apply Bool.eq_false_iff.mpr
      intro ha
      obtain ⟨C, hC, hfix⟩ := hcert Y hY ha
      -- Keep only the positive certificate coordinates outside T.
      let D := C ∩ (Y \ T)
      have hDY : D ⊆ Y := inter_subset_right.trans sdiff_subset
      refine hmeet D (inter_subset_right.trans (sdiff_subset_sdiff hY Subset.rfl))
        ((card_le_card inter_subset_left).trans hC)
        (disjoint_of_subset_left hDY hdis) ?_
      refine hfix _ ((union_subset hTY hDY).trans hY) fun i hi =>
        ⟨fun h => union_subset hTY hDY h, fun h => ?_⟩
      by_cases hiT : i ∈ T
      · exact mem_union_left _ hiT
      · exact mem_union_right _ (mem_inter.mpr ⟨hi, mem_sdiff.mpr ⟨h, hiT⟩⟩)
  obtain ⟨E, hnum, hsize, htree⟩ := exists_exceptional_sets F S m _ hP
  calc
    _ ≤ bernProb S p (fun R => ∃ D ∈ E, D ⊆ R) := by
      refine bernProb_mono hp0 hp1 fun R hR h => ?_
      by_contra hn
      exact h (htree R hR fun D hD hs => hn ⟨D, hD, hs⟩)
    _ ≤ ∑ D ∈ E, bernProb S p (fun R => D ⊆ R) :=
      bernProb_exists_le E S hp0 hp1 fun D R => D ⊆ R
    _ = ∑ _D ∈ E, p ^ m := sum_congr rfl fun D hD => by
      rw [bernProb_subset (hsize D hD).1, (hsize D hD).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnum) (pow_nonneg hp0 _)

end Cslib.DecisionTree
