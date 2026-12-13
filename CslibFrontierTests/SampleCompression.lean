/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Halving
import CslibFrontier.MachineLearning.PACLearning.Compression.Agnostic
import CslibFrontier.MachineLearning.PACLearning.Compression.MistakeBound
import CslibFrontier.MachineLearning.PACLearning.Compression.MoranYehudayoff
import CslibFrontier.MachineLearning.PACLearning.Compression.Order
import CslibFrontier.MachineLearning.PACLearning.ListDSVandermonde.SampleCompression
import Mathlib.Tactic.Ring

/-!
# Concrete sample compression scheme and non-compressibility tests

Checks threshold, interval, halving, agnostic (`GeneralCompressionScheme`), and multiclass list
(`UnlabeledListCompressionScheme`, `UnorderedListCompressionScheme`) compression schemes on
realizable, noisy non-realizable, and infinite-label concrete classes, and proves that
`Set.univ : ConceptClass ℕ Bool` admits no finite sample compression scheme.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SampleCompression

open Cslib.MachineLearning.PACLearning Cslib.MachineLearning.OnlineLearning.MistakeBound

private def thresholdSample : LabeledSample ℕ Bool 4 :=
  ![(3, true), (7, false), (4, true), (0, true)]

private def intervalSample : LabeledSample ℕ Bool 5 :=
  ![(4, true), (1, false), (2, true), (8, false), (5, true)]

-- Threshold scheme keeps the largest positive example; fails on a non-realizable sample.
example : lowerSetScheme.compress thresholdSample = [2] ∧
    (∀ i, lowerSetScheme.learner thresholdSample (thresholdSample i).1 = (thresholdSample i).2) ∧
    lowerSetScheme.learner (![(1, false), (2, true)] : LabeledSample ℕ Bool 2) 1 = true := by
  decide

-- Interval scheme keeps smallest and largest positive examples.
example : (ordConnectedScheme.ofSubset lowerSetClass_subset_ordConnectedClass).compress
      thresholdSample = [3, 2] ∧
    ordConnectedScheme.compress intervalSample = [2, 4] ∧
    ∀ i, ordConnectedScheme.learner intervalSample (intervalSample i).1 =
      (intervalSample i).2 := by
  decide

private def three : Finset (Fin 2 → Bool) :=
  {fun _ => false, fun i => decide (i = 1), fun _ => true}

private theorem mistakeBound_halving_three_le :
    mistakeBound (halving three) (three : Set _) ≤ (1 : ℕ) :=
  (mistakeBound_halving_le three).trans (by decide)

private def halvingScheme : SampleCompressionScheme (three : Set (Fin 2 → Bool)) 1 :=
  .ofMistakeBound (halving three) mistakeBound_halving_three_le

private def falseSample : LabeledSample (Fin 2) Bool 3 := ![(0, false), (1, false), (0, false)]

-- Halving keeps the mistake example `[1]`, and keeps `[]` when making zero mistakes.
example : halvingScheme.compress falseSample = [1] ∧
    (∀ i, halvingScheme.learner falseSample (falseSample i).1 = (falseSample i).2) ∧
    halvingScheme.compress (![(0, false), (1, true)] : LabeledSample (Fin 2) Bool 2) = [] := by
  decide

-- Negative witness: `Set.univ : ConceptClass ℕ Bool` has infinite VC dimension, hence no scheme.
example : ¬ ∃ k : ℕ, Nonempty (SampleCompressionScheme (Set.univ : ConceptClass ℕ Bool) k) := by
  rw [exists_sampleCompressionScheme_iff_hasFiniteVCDim, hasFiniteVCDim_iff]
  rintro ⟨d, hd⟩
  have hsh : SetShatters (Set.univ : ConceptClass ℕ Bool) ↑(Finset.range (d + 1)) := by
    intro A hA
    classical
    refine ⟨fun n => decide (n ∈ A), Set.mem_univ _, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
      Finset.mem_coe]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, hA hx⟩⟩
  have hle := hd (Finset.range (d + 1)) hsh
  simp only [Finset.card_range] at hle
  omega

section Agnostic

open MeasureTheory
open scoped ENNReal

/-- Size-`1` general compression scheme keeping index `0` and outputting its constant label. -/
private def firstLabelScheme : GeneralCompressionScheme Bool Bool 1 where
  compress {m} _ := if h : 0 < m then [⟨0, h⟩] else []
  reconstruct xs _ := match xs with | (_, y) :: _ => y | [] => false
  length_compress_le {m} _ := by split_ifs <;> simp

/-- Non-realizable noisy distribution on `Bool × Bool` with Bayes error `1 / 4`. -/
private noncomputable def noisyBoolMeasure : Measure (Bool × Bool) :=
  ((3 / 4 : ℝ≥0∞) • Measure.dirac (false, true)) +
    ((1 / 4 : ℝ≥0∞) • Measure.dirac (false, false))

private instance : IsProbabilityMeasure noisyBoolMeasure := by
  constructor
  rw [noisyBoolMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    mul_one, mul_one, ← ENNReal.add_div]
  have h4 : (3 : ℝ≥0∞) + 1 = 4 := by norm_num
  rw [h4]
  exact ENNReal.div_self (by norm_num) (by norm_num)

-- Concrete held-out miscount `1` and error `1 / 3` on a 4-point sample.
example :
    let S : LabeledSample Bool Bool 4 := fun i =>
      if i.val = 2 then (false, false) else (false, true)
    let J := firstLabelScheme.keptSet S
    heldOutMiscount J (firstLabelScheme.learner S) S = 1 ∧
      heldOutError J (firstLabelScheme.learner S) S = 1 / 3 := by
  intro S J
  have hkeep : J = ({0} : Finset (Fin 4)) := by
    simp [J, GeneralCompressionScheme.keptSet, firstLabelScheme]
  have hlearn : firstLabelScheme.learner S = fun _ => true := by
    funext x
    simp [GeneralCompressionScheme.learner, firstLabelScheme, S]
  have hcard : Jᶜ.card = 3 := by rw [hkeep]; decide
  have hmis : heldOutMiscount J (firstLabelScheme.learner S) S = 1 := by
    rw [heldOutMiscount, hkeep, hlearn]
    decide
  refine ⟨hmis, ?_⟩
  rw [heldOutError, hmis, hcard]
  norm_num

-- Non-realizable witness (`error ≥ 1 / 4` for every hypothesis) and `< 1` Hoeffding bound.
example (h : Bool → Bool) : (1 / 4 : ℝ≥0∞) ≤ error noisyBoolMeasure h := by
  rw [error, noisyBoolMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  cases hb : h false
  · have h1 : (false, true) ∈ {q : Bool × Bool | h q.1 ≠ q.2} := by simp [hb]
    rw [Measure.dirac_apply_of_mem h1, mul_one]
    exact (ENNReal.div_le_div_right (by norm_num) 4).trans le_self_add
  · have h2 : (false, false) ∈ {q : Bool × Bool | h q.1 ≠ q.2} := by simp [hb]
    rw [Measure.dirac_apply_of_mem h2, mul_one]
    exact le_add_self

example :
    Measure.pi (fun _ : Fin 10 => noisyBoolMeasure)
        {S | Real.sqrt ((1 * Real.log (10 + 1 : ℝ) + Real.log (2 / (1 / 10 : ℝ))) /
            (2 * ((10 - 1 : ℕ) : ℝ))) ≤
          |heldOutError (firstLabelScheme.keptSet S) (firstLabelScheme.learner S) S -
            (error noisyBoolMeasure (firstLabelScheme.learner S)).toReal|} ≤
      ENNReal.ofReal (1 / 10) := by
  simpa using firstLabelScheme.measure_pi_hoeffding_gt_le (measurableReconstruction_of_countable _)
    noisyBoolMeasure (m := 10) (by omega) (δ := 1 / 10) (by norm_num)

end Agnostic

section ListCompression

open Finset

/-- Constructive unlabeled `(1, 1, 1)`-list sample compression scheme for `lowerSetClass ℕ`:
compresses a finite sample to its largest positive point (or `∅` if none exists). -/
private def lowerSetUnlabeled : UnlabeledListCompressionScheme (lowerSetClass ℕ) 1 1 1 where
  reconstruct S _ x := if h : S.Nonempty then {decide (x ≤ S.max' h)} else {false}
  list_card_le S _ x := by
    split_ifs <;> simp
  compress_exists U c hc := by
    let P : Finset ℕ := U.filter fun x => c x = true
    by_cases hP : P.Nonempty
    · refine ⟨{P.max' hP}, 0, ?_, by simp, fun x hxU => ?_⟩
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp (Finset.max'_mem P hP)).1
      · have hmax_true : c (P.max' hP) = true := (Finset.mem_filter.mp (Finset.max'_mem P hP)).2
        have hiff : c x = true ↔ x ≤ P.max' hP :=
          ⟨fun hx => Finset.le_max' P x (Finset.mem_filter.mpr ⟨hxU, hx⟩),
            fun hxm => mem_lowerSetClass.mp hc hxm hmax_true⟩
        have hcx : c x = decide (x ≤ P.max' hP) :=
          Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hiff)
        simp [hcx]
    · refine ⟨∅, 0, Finset.empty_subset _, by simp, fun x hxU => ?_⟩
      have hfalse : c x = false :=
        Bool.eq_false_iff.mpr fun hx => hP ⟨x, Finset.mem_filter.mpr ⟨hxU, hx⟩⟩
      simp [hfalse]

-- `lowerSetClass ℕ` has `HasListDSDimLe 1 1` and exact `dsDim (lowerSetClass ℕ) = 1`.
example : HasListDSDimLe 1 1 (lowerSetClass ℕ) ∧ dsDim (lowerSetClass ℕ) = 1 := by
  have hle_list : HasListDSDimLe 1 1 (lowerSetClass ℕ) :=
    dsDim_le_of_unlabeledCompression lowerSetUnlabeled
  have hle_ds : dsDim (lowerSetClass ℕ) ≤ 1 :=
    dsDim_le_of_unlabeledListCompression lowerSetUnlabeled
  have hsh : DSShatters (lowerSetClass ℕ) (↑({0} : Finset ℕ) : Set ℕ) := by
    refine ⟨Finset.univ, fun f _ => ?_, ⟨Finset.univ_nonempty, fun f _ i => ?_⟩⟩
    · cases h0 : f ⟨0, by simp⟩
      · refine ⟨fun _ => false, mem_lowerSetClass.mpr fun _ _ _ h => by simp at h,
          funext fun x => ?_⟩
        have hx : x = ⟨0, by simp⟩ := Subtype.ext (Finset.mem_singleton.mp x.property)
        subst hx
        simp [h0]
      · refine ⟨fun _ => true, mem_lowerSetClass.mpr fun _ _ _ _ => rfl, funext fun x => ?_⟩
        have hx : x = ⟨0, by simp⟩ := Subtype.ext (Finset.mem_singleton.mp x.property)
        subst hx
        simp [h0]
    · refine ⟨fun j => !f j, Finset.mem_univ _, by simp, fun j hj => ?_⟩
      exfalso
      apply hj
      exact Subtype.ext ((Finset.mem_singleton.mp j.property).trans
        (Finset.mem_singleton.mp i.property).symm)
  have hge_ds : (1 : ℕ∞) ≤ dsDim (lowerSetClass ℕ) := by
    simpa using hsh.card_le_dsDim
  exact ⟨hle_list, le_antisymm hle_ds hge_ds⟩

/-- Infinite-label class on `ℕ → ℕ` whose concepts agree at every point with either a threshold
indicator `(if x ≤ n then 0 else 1)` or the label `2`. -/
private def natThresholdOrTwo : ConceptClass ℕ ℕ :=
  {c : ℕ → ℕ | ∃ n : ℕ, ∀ x : ℕ, c x = (if x ≤ n then 0 else 1) ∨ c x = 2}

/-- Unlabeled `(2, 1, 1)`-list compression scheme for `natThresholdOrTwo`. -/
private def natThresholdOrTwoUnlabeled :
    UnlabeledListCompressionScheme natThresholdOrTwo 2 1 1 where
  reconstruct S _ x := if h : S.Nonempty then {if x ≤ S.max' h then 0 else 1, 2} else {1, 2}
  list_card_le S _ x := by
    split_ifs <;> decide
  compress_exists U c hc := by
    rcases hc with ⟨n, hc⟩
    let P : Finset ℕ := U.filter fun x => x ≤ n
    by_cases hP : P.Nonempty
    · refine ⟨{P.max' hP}, 0, ?_, by simp, fun x hxU => ?_⟩
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp (Finset.max'_mem P hP)).1
      · have hmax_le : P.max' hP ≤ n := (Finset.mem_filter.mp (Finset.max'_mem P hP)).2
        have hiff : x ≤ n ↔ x ≤ P.max' hP :=
          ⟨fun hxn => Finset.le_max' P x (Finset.mem_filter.mpr ⟨hxU, hxn⟩),
            fun hxm => hxm.trans hmax_le⟩
        have hif : (if x ≤ P.max' hP then (0 : ℕ) else 1) = if x ≤ n then 0 else 1 := by
          by_cases hxn : x ≤ n
          · simp [hxn, hiff.mp hxn]
          · simp [hxn, mt hiff.mpr hxn]
        rcases hc x with h01 | h2
        · simp [hif, h01]
        · simp [h2]
    · refine ⟨∅, 0, Finset.empty_subset _, by simp, fun x hxU => ?_⟩
      have hnot : ¬ x ≤ n := fun hxn => hP ⟨x, Finset.mem_filter.mpr ⟨hxU, hxn⟩⟩
      rcases hc x with h01 | h2
      · simp [hnot] at h01
        simp [h01]
      · simp [h2]

private theorem two_pow_mul_succ_lt_three_pow {m : ℕ} (hm : 4 ≤ m) :
    2 ^ m * (1 + m) < 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc 2 ^ (k + 1) * (1 + (k + 1))
        = 2 ^ k * (2 * (k + 2)) := by ring
      _ ≤ 2 ^ k * (3 * (1 + k)) := Nat.mul_le_mul_left (2 ^ k) (by omega)
      _ = 3 * (2 ^ k * (1 + k)) := by ring
      _ < 3 * 3 ^ k := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 3 ^ (k + 1) := by ring

-- `natThresholdOrTwo` genuinely `2`-DS-shatters `{1}` and satisfies `HasListDSDimLe 2 3` via
-- `unlabeledListCompression_ds_bound`.
example : ListDSShatters 2 natThresholdOrTwo {1} ∧ HasListDSDimLe 2 3 natThresholdOrTwo := by
  constructor
  · let P : Finset (({1} : Finset ℕ) → ℕ) := {fun _ => 0, fun _ => 1, fun _ => 2}
    have hPcard : P.card = 3 := by
      have h01 : (fun _ : ({1} : Finset ℕ) => (0 : ℕ)) ≠ fun _ => 1 := fun h =>
        by simpa using congrFun h ⟨1, by simp⟩
      have h02 : (fun _ : ({1} : Finset ℕ) => (0 : ℕ)) ≠ fun _ => 2 := fun h =>
        by simpa using congrFun h ⟨1, by simp⟩
      have h12 : (fun _ : ({1} : Finset ℕ) => (1 : ℕ)) ≠ fun _ => 2 := fun h =>
        by simpa using congrFun h ⟨1, by simp⟩
      simp [P, h01, h02, h12]
    refine ⟨P, ⟨Finset.insert_nonempty _ _, fun f _ i => ⟨P, Finset.Subset.rfl, by omega, ?_⟩⟩,
      fun f hf => ?_⟩
    · intro g _ j hj
      exfalso
      apply hj
      exact Subtype.ext ((Finset.mem_singleton.mp j.property).trans
        (Finset.mem_singleton.mp i.property).symm)
    · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · refine ⟨fun x => if x ≤ 1 then 0 else 1, ⟨1, fun _ => Or.inl rfl⟩, fun x => ?_⟩
        have hx : x.val = 1 := Finset.mem_singleton.mp x.property
        simp [hx]
      · refine ⟨fun x => if x ≤ 0 then 0 else 1, ⟨0, fun _ => Or.inl rfl⟩, fun x => ?_⟩
        have hx : x.val = 1 := Finset.mem_singleton.mp x.property
        simp [hx]
      · exact ⟨fun _ => 2, ⟨0, fun _ => Or.inr rfl⟩, fun _ => rfl⟩
  · intro W hW
    have hb := unlabeledListCompression_ds_bound natThresholdOrTwoUnlabeled hW
    have hsum : ∑ r ∈ Finset.range 2, W.card.choose r = 1 + W.card := by
      simp [Finset.sum_range_succ]
    rw [hsum, one_mul] at hb
    change 3 ^ W.card ≤ 2 ^ W.card * (1 + W.card) at hb
    by_contra hgt
    have hlt := two_pow_mul_succ_lt_three_pow (by omega : 4 ≤ W.card)
    omega

/-- Infinite-label concept class of two-valued functions `ℕ → ℕ`. -/
private def natTwoLabelClass : ConceptClass ℕ ℕ :=
  {c : ℕ → ℕ | ∃ a b : ℕ, ∀ x : ℕ, c x = a ∨ c x = b}

/-- Unordered labeled `(2, 2, 1)`-list compression scheme for `natTwoLabelClass`: reconstructs the
set of labels occurring in the compressed labeled subset whenever at most `2` distinct labels
appear. -/
private def natTwoLabelUnordered : UnorderedListCompressionScheme natTwoLabelClass 2 2 1 where
  reconstruct T _ _ := if (T.image Prod.snd).card ≤ 2 then T.image Prod.snd else ∅
  list_card_le T _ _ := by
    split_ifs with h
    · exact h
    · simp
  compress_exists U c hc := by
    classical
    rcases hc with ⟨a, b, hc⟩
    let pick (v : ℕ) : Finset ℕ := if h : ∃ x ∈ U, c x = v then {h.choose} else ∅
    have hpick_sub (v : ℕ) : pick v ⊆ U := by
      dsimp only [pick]
      split_ifs with h
      · exact Finset.singleton_subset_iff.mpr h.choose_spec.1
      · exact Finset.empty_subset _
    have hpick_card (v : ℕ) : (pick v).card ≤ 1 := by
      dsimp only [pick]
      split_ifs <;> simp
    let S : Finset ℕ := pick a ∪ pick b
    have hScard : S.card ≤ 2 :=
      (Finset.card_union_le (pick a) (pick b)).trans (Nat.add_le_add (hpick_card a) (hpick_card b))
    let T : Finset (ℕ × ℕ) := S.image fun z => (z, c z)
    have hTimg_sub : T.image Prod.snd ⊆ {a, b} := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hp with ⟨z, _, rfl⟩
      rcases hc z with hza | hzb
      · simp [hza]
      · simp [hzb]
    have hTimg_card : (T.image Prod.snd).card ≤ 2 :=
      (Finset.card_le_card hTimg_sub).trans Finset.card_le_two
    have hmem_of (v : ℕ) (hv : pick v ⊆ S) {x : ℕ} (hxU : x ∈ U) (hxv : c x = v) :
        c x ∈ T.image Prod.snd := by
      have hex : ∃ z ∈ U, c z = v := ⟨x, hxU, hxv⟩
      have hmemS : hex.choose ∈ S := hv (by simp [pick, hex])
      exact Finset.mem_image.mpr ⟨(hex.choose, c hex.choose),
        Finset.mem_image.mpr ⟨hex.choose, hmemS, rfl⟩, hex.choose_spec.2.trans hxv.symm⟩
    refine ⟨S, 0, Finset.union_subset (hpick_sub a) (hpick_sub b), hScard, fun x hxU => ?_⟩
    change c x ∈ if (T.image Prod.snd).card ≤ 2 then T.image Prod.snd else ∅
    simp only [hTimg_card, ↓reduceIte]
    rcases hc x with hxa | hxb
    · exact hmem_of a Finset.subset_union_left hxU hxa
    · exact hmem_of b Finset.subset_union_right hxU hxb

-- `natTwoLabelClass` genuinely `3`-DS-shatters `{0, 1}` while `listCompression_ds_bound` rules
-- out `3`-DS-shattering any `7`-element set (such as `Finset.range 7`).
example :
    ListDSShatters 3 natTwoLabelClass {0, 1} ∧
      ¬ ListDSShatters 3 natTwoLabelClass (Finset.range 7) := by
  classical
  constructor
  · let W : Finset ℕ := {0, 1}
    let lift (g : W → Fin 4) : W → ℕ := fun x => (g x).val
    have hlift_inj : Function.Injective lift := fun g₁ g₂ h =>
      funext fun x => Fin.ext (congrFun h x)
    let P : Finset (W → ℕ) := Finset.univ.image lift
    refine ⟨P, ⟨Finset.univ_nonempty.image _, fun f hf i => ?_⟩, fun f hf => ?_⟩
    · rcases Finset.mem_image.mp hf with ⟨g, _, rfl⟩
      let fib : Finset (W → ℕ) :=
        Finset.univ.image fun y : Fin 4 => lift (Function.update g i y)
      have hfib_inj : Function.Injective fun y : Fin 4 => lift (Function.update g i y) :=
        fun y₁ y₂ h => by
          have h' := hlift_inj h
          simpa using congrFun h' i
      refine ⟨fib, ?_, ?_, fun h hh j hji => ?_⟩
      · intro h hh
        rcases Finset.mem_image.mp hh with ⟨y, _, rfl⟩
        exact Finset.mem_image.mpr ⟨Function.update g i y, Finset.mem_univ _, rfl⟩
      · rw [Finset.card_image_of_injective _ hfib_inj, Finset.card_univ, Fintype.card_fin]
      · rcases Finset.mem_image.mp hh with ⟨y, _, rfl⟩
        simp [lift, Function.update_of_ne hji]
    · rcases Finset.mem_image.mp hf with ⟨g, _, rfl⟩
      let a : ℕ := (g ⟨0, by simp [W]⟩).val
      let b : ℕ := (g ⟨1, by simp [W]⟩).val
      refine ⟨fun x => if x = 0 then a else b,
        ⟨a, b, fun x => by
          by_cases hx0 : x = 0
          · exact Or.inl (by simp [hx0])
          · exact Or.inr (by simp [hx0])⟩,
        fun x => ?_⟩
      have hx := x.property
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h0 | h1
      · have hx0 : x = ⟨0, by simp⟩ := Subtype.ext h0
        subst hx0
        simp [a, lift]
      · have hx1 : x = ⟨1, by simp⟩ := Subtype.ext h1
        subst hx1
        simp [b, lift]
  · intro hsh
    have hb := listCompression_ds_bound natTwoLabelUnordered hsh
    rw [Finset.card_range] at hb
    have hch : Nat.choose 7 2 = 21 := by decide
    norm_num [Finset.sum_range_succ, hch] at hb

end ListCompression

end CslibFrontierTests.SampleCompression
