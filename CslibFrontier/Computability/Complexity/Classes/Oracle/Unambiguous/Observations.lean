/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.TermCertificates
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Invisible
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting arrays with many mutually stable trials

A sample fixes a family of erasure worlds. In each observation class we fix one
witness to many stable trials. All positive pairs in the witness remain valid.
Hits shared by distinct trials can only come from guesses at invisible coordinates.
-/

public section

namespace Cslib.Complexity.HiddenValues

open Finset

variable {A : Type*} {V : A → Type*} {ι : Type*} [DecidableEq ι]

/-- More than `L` samples have a satisfied term whose enablement stays at its base
value in all worlds belonging to the other samples. -/
@[expose] def ManyStable (F : Finset (Term V)) (X : ∀ a, V a)
    (enable : Finset ι → A → Bool) (T : Finset ι) (L : ℕ)
    (S : Fin (8 * L) → Finset ι) : Prop :=
  ∃ (I : Finset (Fin (8 * L))) (t : Fin (8 * L) → Term V), L < #I ∧
    (∀ i ∈ I, t i ∈ F ∧ ∃ D ⊆ S i \ T, (t i).Holds X (enable (T ∪ D))) ∧
    ∀ i j, i ≠ j → i ∈ I → ∀ D ⊆ S j \ T, ∀ a ∈ (t i).addresses,
      enable (T ∪ D) a = enable T a



private def Hidden {L : ℕ} (e : Finset ι → A → Bool) (T : Finset ι)
    (S : Fin (8 * L) → Finset ι) (a : A) : Prop :=
  e T a = false ∧ ∀ i D, D ⊆ S i \ T → e (T ∪ D) a = false

private theorem shared_hidden {L : ℕ} {S : Fin (8 * L) → Finset ι}
    {X : ∀ a, V a} {e : Finset ι → A → Bool} {T : Finset ι}
    {I : Finset (Fin (8 * L))} {t : Fin (8 * L) → Term V}
    (hs : ∀ i j, i ≠ j → i ∈ I → ∀ D ⊆ S j \ T, ∀ a ∈ (t i).addresses,
      e (T ∪ D) a = e T a)
    {i j : Fin (8 * L)} (hne : i ≠ j) (hi : i ∈ I) (hj : j ∈ I)
    (hacc : ∃ D ⊆ S i \ T, (t i).Holds X (e (T ∪ D))) {a : A}
    (hai : a ∈ (t i).hits X) (haj : a ∈ (t j).hits X) : Hidden e T S a := by
  classical
  have addr {u : Term V} (ha : a ∈ u.hits X) : a ∈ u.addresses :=
    mem_union_right _ (mem_image_of_mem Sigma.fst (Term.mem_hits.mp ha))
  obtain ⟨D, hD, h⟩ := hacc
  have hb := (hs j i hne.symm hj D hD a (addr haj)).symm.trans (h.disabled_of_mem_hits hai)
  refine ⟨hb, fun k Z hZ => ?_⟩
  by_cases hk : i = k
  · subst k
    exact (hs j i hne.symm hj Z hZ a (addr haj)).trans hb
  exact (hs i k hk hi Z hZ a (addr hai)).trans hb

open Classical in
private theorem ManyStable.guesses {F : Finset (Term V)} {L d : ℕ}
    {S : Fin (8 * L) → Finset ι} {X : ∀ a, V a} {e : Finset ι → A → Bool} {T : Finset ι}
    (h : ManyStable F X e T L S) (hw : ∀ t ∈ F, #t.pos + #t.neg ≤ d) :
    ∃ P : Finset (Σ a, V a), #P ≤ 8 * L * d ∧ (∀ p ∈ P, Hidden e T S p.1) ∧
      ∀ Z : ∀ a, V a, (∀ a, ¬Hidden e T S a → Z a = X a) →
        Covered F L Z → ∃ p ∈ P, Z p.1 = p.2 := by
  obtain ⟨I, t, hI, ht, hs⟩ := h
  let P := (I.biUnion fun i => (t i).neg).filter fun p => Hidden e T S p.1
  refine ⟨P, (card_filter_le _ _).trans ?_, fun _ hp => (mem_filter.mp hp).2, ?_⟩
  · refine (card_biUnion_le_card_mul _ _ d (fun i hi =>
      (Nat.le_add_left _ _).trans (hw _ (ht i hi).1))).trans (Nat.mul_le_mul_right d ?_)
    simpa only [Fintype.card_fin] using I.card_le_univ
  rintro Z hagree ⟨E, hsize, hcover⟩
  by_contra hn
  have meet (i : ↥I) : ∃ a, a ∈ (t i).hits Z ∧ a ∈ E := by
    obtain ⟨hmem, D, hD, hhold⟩ := ht i i.property
    apply not_disjoint_iff.mp
    refine hcover _ hmem fun p hp => (hagree p.1 ?_).trans (hhold.active p hp)
    exact fun hh => Bool.false_ne_true ((hh.2 i D hD).symm.trans (hhold.1 p hp).1)
  choose f hf hE using meet
  have visible (i : ↥I) : ¬Hidden e T S (f i) := by
    intro hhid
    exact hn ⟨⟨f i, Z (f i)⟩, mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨i, i.property, Term.mem_hits.mp (hf i)⟩, hhid⟩, rfl⟩
  have hit (i : ↥I) : f i ∈ (t i).hits X := by
    rw [Term.mem_hits, ← hagree (f i) (visible i)]
    exact Term.mem_hits.mp (hf i)
  have hinj : Function.Injective (fun i : ↥I => (⟨f i, hE i⟩ : ↥E)) := by
    intro i j hij
    have heq : f i = f j := congrArg Subtype.val hij
    by_contra hne
    exact visible i (shared_hidden hs (fun he => hne (Subtype.ext he)) i.property j.property
      (ht i i.property).2 (hit i) (heq.symm ▸ hit j))
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_coe, Fintype.card_coe] at hle
  exact hI.not_ge (hle.trans hsize)

open Classical in
private theorem count_fibers {α β : Type*} [DecidableEq β] (f : α → β)
    (B U : Finset α)
    (h : ∀ X ∈ B, (#{Z ∈ B | f Z = f X} : ℝ) ≤ 2 * (#{Z ∈ U | f Z = f X} : ℝ)) :
    (#B : ℝ) ≤ 2 * (#U : ℝ) := by
  rw [card_eq_sum_card_image f B, Nat.cast_sum]
  refine (sum_le_sum fun b hb => ?_).trans
    (b := ∑ b ∈ B.image f, 2 * (#{Z ∈ U | f Z = b} : ℝ)) ?_
  · obtain ⟨X, hX, rfl⟩ := mem_image.mp hb
    exact h X hX
  rw [← mul_sum, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  gcongr
  exact filter_subset _ U

variable [Finite A] [DecidableEq A] [∀ a, Fintype (V a)]

/-- For fixed samples at most twice as many arrays can have many stable successes and
reject the base as can reject it without a small cover. The update hypothesis says that
a disabled coordinate cannot affect either the enabled addresses or the test output. -/
theorem card_manyStable_le (F : Finset (Term V)) (R T : Finset ι) (hT : T ⊆ R)
    (enable : (∀ a, V a) → Finset ι → A → Bool) (test : (∀ a, V a) → Finset ι → Bool)
    (L d : ℕ) (S : Fin (8 * L) → Finset ι) (hS : ∀ i, S i ⊆ R)
    (hw : ∀ t ∈ F, #t.pos + #t.neg ≤ d)
    (hfix : ∀ X Y, Y ⊆ R → ∀ a v, enable X Y a = false →
      enable (Function.update X a v) Y = enable X Y ∧
      test (Function.update X a v) Y = test X Y)
    {ε : ℝ} (hcard : ∀ a, 1 ≤ ε * (Fintype.card (V a) : ℝ))
    (hsmall : 8 * (L : ℝ) * d * ε ≤ 1 / 2)
    (B : Finset (∀ a, V a))
    (hB : ∀ X ∈ B, test X T = false ∧ ManyStable F X (enable X) T L S)
    (U : Finset (∀ a, V a)) (hU : ∀ X, test X T = false → ¬ Covered F L X → X ∈ U) :
    (#B : ℝ) ≤ 2 * (#U : ℝ) := by
  classical
  let := Fintype.ofFinite A
  let hid (X : ∀ a, V a) := Hidden (enable X) T S
  let obs (X : ∀ a, V a) :=
    (test X T, hid X, fun a => if hid X a then none else some (X a))
  have update (Z : ∀ a, V a) (a : A) (ha : hid Z a) (v : V a) :
      obs (Function.update Z a v) = obs Z := by
    obtain ⟨hb, ht⟩ := hfix Z T hT a v ha.1
    have hh : hid (Function.update Z a v) = hid Z := by
      funext j
      unfold hid Hidden
      rw [hb]
      refine propext (and_congr_right fun _ => forall_congr' fun i => forall_congr' fun D =>
        forall_congr' fun hD => ?_)
      rw [(hfix Z _ (union_subset hT ((hD.trans sdiff_subset).trans (hS i))) a v
        (ha.2 i D hD)).1]
    simp only [obs, ht, hh]
    congr 2
    funext j
    by_cases hj : j = a <;> simp [hj, ha]
  refine count_fibers obs B U fun X hX => ?_
  obtain ⟨hbase, hs⟩ := hB X hX
  obtain ⟨P, hp, hhid, hguess⟩ := hs.guesses hw
  let C := univ.filter fun Z => obs Z = obs X
  let invisible := univ.filter (hid X)
  have hh {Z} (he : obs Z = obs X) : hid Z = hid X := congrArg (fun q => q.2.1) he
  have hc : ∀ Z ∈ C, ∀ a ∈ invisible, ∀ w, Function.update Z a w ∈ C := by
    intro Z hZ a ha w
    have he := (mem_filter.mp hZ).2
    exact mem_filter.mpr ⟨mem_univ _,
      (update Z a ((hh he).symm ▸ (mem_filter.mp ha).2) w).trans he⟩
  let M := C.filter fun Z => ∃ p ∈ P, Z p.1 = p.2
  have hm : (#M : ℝ) ≤ (#C : ℝ) * (1 / 2) := by
    refine (card_invisible_matches_le C invisible P hc
      (fun p h => mem_filter.mpr ⟨mem_univ _, hhid p h⟩) (fun a _ => hcard a)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain hP | ⟨q, -⟩ := P.eq_empty_or_nonempty
    · simp [hP]
    have hε : 0 ≤ ε := by
      by_contra h
      nlinarith [hcard q.1, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (V q.1))]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) hε).trans hsmall
  have hsub : C ⊆ M ∪ {Z ∈ U | obs Z = obs X} := by
    intro Z hZ
    have he := (mem_filter.mp hZ).2
    by_cases hcov : Covered F L Z
    · refine mem_union_left _ (mem_filter.mpr ⟨hZ, hguess Z (fun a ha => ?_) hcov⟩)
      have hv : (if hid Z a then none else some (Z a)) =
          (if hid X a then none else some (X a)) := congrArg (fun q => q.2.2 a) he
      rw [hh he, ite_eq_right ha, ite_eq_right ha] at hv
      exact Option.some.inj hv
    have hrej : test Z T = false := (congrArg Prod.fst he).trans hbase
    exact mem_union_right _ (mem_filter.mpr ⟨hU Z hrej hcov, he⟩)
  have hu : (#C : ℝ) ≤ (#M : ℝ) + (#{Z ∈ U | obs Z = obs X} : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hc' : {Z ∈ B | obs Z = obs X} ⊆ C := filter_subset_filter _ (subset_univ _)
  apply le_trans (b := (#C : ℝ)) (Nat.cast_le.mpr (card_le_card hc'))
  linarith

end Cslib.Complexity.HiddenValues
