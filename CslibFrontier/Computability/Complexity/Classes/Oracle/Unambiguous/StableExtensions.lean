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
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Observations
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.TrialStability
import Mathlib.Tactic.Linarith

/-!
# Rejecting arrays with large extension probability

For each array in the exceptional set, independent trials yield many stable successful
terms with probability at least one half. For each fixed sample the observation count
bounds the number of such arrays by twice the number of rejecting arrays with no small
cover. Averaging over samples gives a factor of four in the cardinality bound.

## Main results

* `Cslib.Complexity.HiddenValues.card_large_extension_le` bounds the exceptional fraction
  by `4 * (1 / 2) ^ H`.
-/

public section

namespace Cslib.Complexity.HiddenValues

open Finset Combinatorics.BernoulliSubset

variable {A : Type*} {V : A → Type*} {ι : Type*} [DecidableEq ι]

/-- Every sample admitting an accepting extension has a witness term chosen from that
sample alone. The values of the selection function on unsuccessful samples are immaterial. -/
private theorem manyStable_of_large_extension (F : Finset (Term V)) (R T : Finset ι)
    (hT : T ⊆ R) (X : ∀ a, V a) (enable : Finset ι → A → Bool) (test : Finset ι → Bool)
    (L d m : ℕ) (hL : 0 < L) (hw : ∀ t ∈ F, #t.pos + #t.neg ≤ d)
    (hTest : ∀ Y, T ⊆ Y → Y ⊆ R → (test Y = true ↔ ∃ t ∈ F, t.Holds X (enable Y)))
    (hG : ∀ t ∈ F, ∀ a ∈ t.addresses, ∃ q : DecisionTree ι Bool,
      q.depth ≤ m ∧ q.Computes (fun x => enable (R.filter fun i => x i) a))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hcross : (8 * L : ℝ) ^ 2 * (d * m : ℝ) * p ≤ 1 / 8)
    (ha : 1 / 2 ≤ bernProb R p (fun S => ∃ D ⊆ S \ T, test (T ∪ D) = true)) :
    1 / 2 ≤ bernProb ((univ : Finset (Fin (8 * L))) ×ˢ R) p (fun W =>
      ManyStable F X enable T L (trial R W)) := by
  classical
  let E (S : Finset ι) := ∃ D ⊆ S \ T, test (T ∪ D) = true
  have hwit (S : Finset ι) : ∃ t : Term V, S ⊆ R → E S →
      t ∈ F ∧ ∃ D ⊆ S \ T, t.Holds X (enable (T ∪ D)) := by
    by_cases h : S ⊆ R ∧ E S
    · obtain ⟨hS, D, hD, hacc⟩ := h
      obtain ⟨t, ht, hh⟩ := (hTest _ subset_union_left
        (union_subset hT (hD.trans (sdiff_subset.trans hS)))).mp hacc
      exact ⟨t, fun _ _ => ⟨ht, D, hD, hh⟩⟩
    · exact ⟨⟨∅, ∅⟩, fun hS he => (h ⟨hS, he⟩).elim⟩
  choose select hs using hwit
  refine (bernProb_many_stable_trials F R T hT enable L d m hL hw hG E select
    (fun S hS he => (hs S hS he).1) hp0 hp1 ha hcross).trans (bernProb_mono hp0 hp1 ?_)
  rintro W _ ⟨hnum, hstable⟩
  let : DecidablePred (fun i => E (trial R W i)) := fun i => Classical.propDecidable _
  refine ⟨_, fun i => select (trial R W i), hnum, ?_, ?_⟩
  · intro i hi
    exact hs (trial R W i) (filter_subset _ R) (mem_filter.mp hi).2
  · intro i j hij hi
    exact hstable i j hij (mem_filter.mp hi).2

variable [Fintype A] [DecidableEq A] [∀ a, Fintype (V a)]

/-- Bound the number of arrays for which all relevant enablement trees have depth at most
`m`, the test rejects at `T`, and the chance of an accepting extension is at least one half.
The update and rejection hypotheses apply to all arrays, including those outside `B`. -/
theorem card_large_extension_le (F : Finset (Term V)) (R T : Finset ι) (hT : T ⊆ R)
    (enable : (∀ a, V a) → Finset ι → A → Bool) (test : (∀ a, V a) → Finset ι → Bool)
    (d m H : ℕ) (hH : 0 < H) (hw : ∀ t ∈ F, #t.pos + #t.neg ≤ d)
    (hc : ∀ t ∈ F, Disjoint t.pos t.neg)
    (hTest : ∀ X Y, T ⊆ Y → Y ⊆ R →
      (test X Y = true ↔ ∃ t ∈ F, t.Holds X (enable X Y)))
    (hReject : ∀ X, test X T = false → ∀ t ∈ F, t.Active X → (t.hits X).Nonempty)
    (hfix : ∀ X Y, Y ⊆ R → ∀ a v, enable X Y a = false →
      enable (Function.update X a v) Y = enable X Y ∧
      test (Function.update X a v) Y = test X Y)
    (hsmall : 2 * (d : ℝ) * (∑ a, (Fintype.card (V a) : ℝ)⁻¹) ≤ 1 / 4)
    {ε : ℝ} (hcard : ∀ a, 1 ≤ ε * (Fintype.card (V a) : ℝ))
    (hguess : 8 * ((d + 1) * H : ℝ) * d * ε ≤ 1 / 2)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hcross : (8 * ((d + 1) * H) : ℝ) ^ 2 * (d * m : ℝ) * p ≤ 1 / 8)
    (B : Finset (∀ a, V a))
    (hB : ∀ X ∈ B, (∀ t ∈ F, ∀ a ∈ t.addresses, ∃ q : DecisionTree ι Bool,
        q.depth ≤ m ∧ q.Computes (fun x => enable X (R.filter fun i => x i) a)) ∧
      test X T = false ∧ 1 / 2 ≤ bernProb R p (fun S => ∃ D ⊆ S \ T, test X (T ∪ D) = true)) :
    (#B : ℝ) ≤ Fintype.card (∀ a, V a) * (4 * (1 / 2 : ℝ) ^ H) := by
  classical
  let L := (d + 1) * H
  let U := univ.filter fun X => test X T = false ∧ ¬ Covered F L X
  have hU : (#U : ℝ) ≤ Fintype.card (∀ a, V a) * (1 / 2 : ℝ) ^ H :=
    card_uncovered_le U hw hc
      (fun X hx => hReject X (mem_filter.mp hx).2.1) (fun _ hx => (mem_filter.mp hx).2.2) hsmall
  let J (X : ∀ a, V a) (W : Finset (Fin (8 * L) × ι)) :=
    test X T = false ∧ ManyStable F X (enable X) T L (trial R W)
  suffices (#B : ℝ) ≤ 2 * (2 * (#U : ℝ)) by linarith
  refine card_le_of_bernProb_ge_half (univ ×ˢ R) B J hp0 hp1 ?_ ?_
  · intro X hX
    obtain ⟨hG, hno, ha⟩ := hB X hX
    refine (manyStable_of_large_extension F R T hT X (enable X) (test X)
      L d m (Nat.mul_pos (Nat.succ_pos d) hH) hw (hTest X) hG hp0 hp1 ?_ ha).trans
      (bernProb_mono hp0 hp1 fun _ _ h => ⟨hno, h⟩)
    simpa only [L, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hcross
  · intro W _ C hC
    refine card_manyStable_le F R T hT enable test L d (trial R W) (fun _ => filter_subset _ R)
      hw hfix hcard ?_ C hC U (fun X htest hcov =>
        mem_filter.mpr ⟨mem_univ X, htest, hcov⟩)
    simpa only [L, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hguess

end Cslib.Complexity.HiddenValues
