/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.BernoulliSubset
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.TermCertificates
import CslibFrontier.Computability.DecisionTree.RestrictionFamily
import Mathlib.Tactic.Linarith

/-!
# Extension probabilities for matrix tests

Each unerased row contains a single exceptional entry. After fixing the base erasures,
a cover of the matching negatives forces every accepting extension to erase a row in the
cover. Thus the large extension probability event reduces directly to the counting bound.
-/

public section

namespace Cslib.Complexity.HiddenValues

open Finset Combinatorics.BernoulliSubset

variable {A : Type*} [DecidableEq A] {V : A → Type*}

open Classical in
/-- Test an OR of signed terms. A pair is present exactly when its row is unerased
and its column matches the hidden entry. -/
@[expose] noncomputable def matrixTest (F : Finset (Term V)) (X : ∀ a, V a) (D : Finset A) :
    Bool :=
  decide (∃ t ∈ F, t.Holds X fun a => decide (a ∉ D))

open Classical in
/-- After erasing `T`, remove terms requiring one of those rows and drop negative
requirements on those rows in all remaining terms. -/
private noncomputable def residual (F : Finset (Term V)) (T : Finset A) : Finset (Term V) :=
  (F.filter fun t => ∀ p ∈ t.pos, p.1 ∉ T).image fun t =>
    ⟨t.pos, t.neg.filter fun p => p.1 ∉ T⟩

variable {F : Finset (Term V)} {X : ∀ a, V a} {T : Finset A} {d H : ℕ}

private theorem residual_bounds (hw : ∀ t ∈ F, #t.pos + #t.neg ≤ d)
    (hc : ∀ t ∈ F, Disjoint t.pos t.neg) (T : Finset A) :
    (∀ t ∈ residual F T, #t.pos + #t.neg ≤ d) ∧
    (∀ t ∈ residual F T, Disjoint t.pos t.neg) := by
  classical
  constructor
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
    exact (Nat.add_le_add_left (card_filter_le _ _) _).trans (hw u (mem_filter.mp hu).1)
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
    exact disjoint_of_subset_right (filter_subset _ _) (hc u (mem_filter.mp hu).1)

private theorem hits_nonempty_of_matrixTest_eq_false (h : matrixTest F X T = false) :
    ∀ t ∈ residual F T, t.Active X → (t.hits X).Nonempty := by
  classical
  intro t ht ha
  obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
  obtain ⟨huF, hpos⟩ := mem_filter.mp hu
  by_contra hn
  apply Bool.eq_false_iff.mp h
  refine decide_eq_true ⟨u, huF, fun p hp => ⟨decide_eq_true (hpos p hp), ha p hp⟩, ?_⟩
  rintro ⟨a, y⟩ hp ⟨he, hX⟩
  change X a = y at hX
  subst y
  exact hn ⟨a, Term.mem_hits.mpr (mem_filter.mpr ⟨hp, of_decide_eq_true he⟩)⟩

private theorem meets_of_matrixTest_eq_true {D E : Finset A}
    (hcover : ∀ t ∈ residual F T, t.Active X → ¬ Disjoint (t.hits X) E)
    (h : matrixTest F X (T ∪ D) = true) : ∃ a ∈ E, a ∈ D := by
  classical
  obtain ⟨t, ht, hh⟩ := of_decide_eq_true h
  let u : Term V := ⟨t.pos, t.neg.filter fun p => p.1 ∉ T⟩
  have hu : u ∈ residual F T := by
    refine mem_image.mpr ⟨t, mem_filter.mpr ⟨ht, ?_⟩, rfl⟩
    exact fun p hp hT => of_decide_eq_true (hh.1 p hp).1 (mem_union_left _ hT)
  obtain ⟨a, ha, haE⟩ := not_disjoint_iff.mp (hcover u hu hh.active)
  obtain ⟨hneg, hT⟩ := mem_filter.mp (Term.mem_hits.mp ha)
  refine ⟨a, haE, ?_⟩
  by_contra hD
  exact hh.2 ⟨a, X a⟩ hneg ⟨decide_eq_true (by simp [hT, hD]), rfl⟩

private theorem extension_le_of_covered {L : ℕ} (hcover : Covered (residual F T) L X)
    (R : Finset A) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernProb R p (fun S => ∃ D ⊆ S \ T, matrixTest F X (T ∪ D) = true) ≤ L * p := by
  obtain ⟨E, hE, hcov⟩ := hcover
  calc
    _ ≤ bernProb R p (fun S => ∃ i ∈ E ∩ R, {i} ⊆ S) := by
      refine bernProb_mono hp0 hp1 ?_
      rintro S hS ⟨D, hD, ha⟩
      obtain ⟨a, haE, haD⟩ := meets_of_matrixTest_eq_true hcov ha
      have haS := (mem_sdiff.mp (hD haD)).1
      exact ⟨a, mem_inter.mpr ⟨haE, hS haS⟩, singleton_subset_iff.mpr haS⟩
    _ ≤ ∑ i ∈ E ∩ R, bernProb R p (fun S => {i} ⊆ S) :=
      bernProb_exists_le _ _ hp0 hp1 (fun i S => {i} ⊆ S)
    _ = ∑ _i ∈ E ∩ R, p := by
      refine sum_congr rfl fun i hi => ?_
      rw [bernProb_subset (singleton_subset_iff.mpr (mem_inter.mp hi).2), card_singleton, pow_one]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((card_le_card inter_subset_left).trans hE)) hp0

/-- Each row's enablement is the complement of its own erasure bit, so a satisfied
width-`d` term provides an accepting certificate of size at most `d`. -/
private theorem matrixTest_certificate (X : ∀ a, V a) (R : Finset A)
    (hw : ∀ t ∈ F, #t.pos + #t.neg ≤ d) :
    ∀ Y ⊆ R, matrixTest F X Y = true → ∃ C : Finset A, #C ≤ d ∧
      ∀ Z ⊆ R, (∀ i ∈ C, i ∈ Z ↔ i ∈ Y) → matrixTest F X Z = true := by
  classical
  intro Y _ ha
  obtain ⟨t, ht, hh⟩ := of_decide_eq_true ha
  refine ⟨t.addresses, t.card_addresses_le.trans (hw t ht), ?_⟩
  intro Z _ he
  exact decide_eq_true ⟨t, ht, hh.of_agree fun i hi => by simp [he i hi]⟩

/-- For one base erasure set, at most a `2⁻ᴴ` fraction of arrays reject there yet
admit an accepting extension with probability at least one half. -/
private theorem card_matrixTest_large_extension_le [Fintype A] [∀ a, Fintype (V a)]
    (R T : Finset A) (B : Finset (∀ a, V a))
    (hw : ∀ t ∈ F, #t.pos + #t.neg ≤ d) (hc : ∀ t ∈ F, Disjoint t.pos t.neg)
    (hsmall : 2 * (d : ℝ) * (∑ a, (Fintype.card (V a) : ℝ)⁻¹) ≤ 1 / 4)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : ((d + 1) * H : ℝ) * p < 1 / 2)
    (hB : ∀ X ∈ B, matrixTest F X T = false ∧
      1 / 2 ≤ bernProb R p (fun S => ∃ D ⊆ S \ T, matrixTest F X (T ∪ D) = true)) :
    (#B : ℝ) ≤ Fintype.card (∀ a, V a) * (1 / 2 : ℝ) ^ H := by
  obtain ⟨hw', hc'⟩ := residual_bounds hw hc T
  refine card_uncovered_le B hw' hc' (fun X hX =>
    hits_nonempty_of_matrixTest_eq_false (hB X hX).1) ?_ hsmall
  · intro X hX hcover
    have hl := (hB X hX).2.trans (extension_le_of_covered hcover R hp0 hp1)
    exact hp.not_ge (by simpa using hl)

/-- Uniform-array restriction bound for a family of matrix tests. The left side sums over
all possible hidden entries, with independent retention probability `p * p` in the rows of
`R`. The two terms pay for large extension probabilities and disjoint extensions together,
then for long decision paths. -/
theorem sum_bernProb_matrixTest_no_tree_le {J : Type*} [Fintype A] [∀ a, Fintype (V a)]
    (I : Finset J) (tests : J → Finset (Term V)) (R : Finset A) (m H d : ℕ)
    (hR : #R ≤ 2 ^ m) (hH : 0 < H)
    (hw : ∀ i ∈ I, ∀ t ∈ tests i, #t.pos + #t.neg ≤ d)
    (hc : ∀ i ∈ I, ∀ t ∈ tests i, Disjoint t.pos t.neg)
    (hsmall : 2 * (d : ℝ) * (∑ a, (Fintype.card (V a) : ℝ)⁻¹) ≤ 1 / 4)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (hL : ((d + 1) * H : ℝ) * p < 1 / 2) :
    (∑ X, bernProb R (p * p) (fun S => ∃ i ∈ I, ¬ ∃ t : DecisionTree A Bool,
      t.depth ≤ m ∧ t.Computes (fun y => matrixTest (tests i) X (S.filter fun j => y j)))) ≤
      Fintype.card (∀ a, V a) * (#I : ℝ) *
        ((m + 1 : ℝ) * 2 ^ (m ^ 2) * ((1 / 2) ^ H + (1 / 2) ^ H) +
          (2 * (H * d : ℝ) * p) ^ m) := by
  have h := DecisionTree.sum_bernProb_exists_no_tree_le I (fun i => matrixTest (tests i))
    R (fun _ => True) m H d hR hH (fun i hi X _ => matrixTest_certificate X R (hw i hi))
    hp0 hp (ε := (1 / 2) ^ H)
    (fun i hi T _ _ B hB => card_matrixTest_large_extension_le R T B (hw i hi) (hc i hi)
      hsmall hp0 (by linarith) hL fun X hX => (hB X hX).2)
  simpa only [true_and] using h

end Cslib.Complexity.HiddenValues
