/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.IndependentTrials
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.TermCertificates

/-!
# Stability of the addresses of selected terms

At a fixed array, a successful trial chooses one term using only its own sample. Each address
of this term has a decision tree of depth at most `m`. The base paths of all its addresses
therefore use at most `d * m` rows, where `d` bounds the width of the term.

## Main results

* `Cslib.Complexity.HiddenValues.bernProb_many_stable_trials` gives the simultaneous trial
  estimate for independent trials.
-/

public section

namespace Cslib.Complexity.HiddenValues

open Finset Combinatorics.BernoulliSubset

variable {A : Type*} {V : A → Type*} {ι : Type*}

open Classical in
/-- With probability at least one half, more than `L` trials succeed and each address
of each selected term keeps its base enablement throughout every other trial. The selection
on unsuccessful trials can be arbitrary. -/
theorem bernProb_many_stable_trials [DecidableEq ι] (F : Finset (Term V))
    (R T : Finset ι) (hT : T ⊆ R) (enable : Finset ι → A → Bool)
    (L d m : ℕ) (hL : 0 < L) (hw : ∀ t ∈ F, #t.pos + #t.neg ≤ d)
    (hG : ∀ t ∈ F, ∀ a ∈ t.addresses, ∃ q : DecisionTree ι Bool,
      q.depth ≤ m ∧ q.Computes (fun x => enable (R.filter fun i => x i) a))
    (E : Finset ι → Prop) (select : Finset ι → Term V)
    (hs : ∀ S ⊆ R, E S → select S ∈ F) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : 1 / 2 ≤ bernProb R p E) (hsmall : (8 * L : ℝ) ^ 2 * (d * m : ℝ) * p ≤ 1 / 8) :
    1 / 2 ≤ bernProb ((univ : Finset (Fin (8 * L))) ×ˢ R) p (fun W =>
      L < #{i | E (trial R W i)} ∧
        ∀ i j, i ≠ j → E (trial R W i) → ∀ D ⊆ trial R W j \ T,
          ∀ a ∈ (select (trial R W i)).addresses, enable (T ∪ D) a = enable T a) := by
  have cert (S : Finset ι) : ∃ C : Finset ι, #C ≤ d * m ∧
      (S ⊆ R → E S → ∀ Z ⊆ R, (∀ i ∈ C, i ∈ Z ↔ i ∈ T) →
        ∀ a ∈ (select S).addresses, enable Z a = enable T a) := by
    by_cases h : S ⊆ R ∧ E S
    · have ht := hs S h.1 h.2
      obtain ⟨C, hC, hfix⟩ := exists_enablement_certificate R enable (select S).addresses
        (hG _ ht) T hT
      exact ⟨C, hC.trans (Nat.mul_le_mul_right _ ((select S).card_addresses_le.trans (hw _ ht))),
        fun _ _ => hfix⟩
    · exact ⟨∅, Nat.zero_le _, fun hS he => (h ⟨hS, he⟩).elim⟩
  choose watch hwatch hfix using cert
  refine (bernProb_many_trials R L (d * m) hL E watch (fun S _ => hwatch S) hp0 hp1 ha
    (by simpa only [Nat.cast_mul] using hsmall)).trans ?_
  refine bernProb_mono hp0 hp1 ?_
  rintro W _ ⟨hnum, hsafe⟩
  refine ⟨hnum, fun i j hij he D hD => ?_⟩
  have hsub : D ⊆ trial R W j := hD.trans sdiff_subset
  refine hfix _ (filter_subset _ R) he _ (union_subset hT (hsub.trans (filter_subset _ R))) ?_
  intro x hx
  rw [mem_union]
  exact or_iff_left fun hd => disjoint_left.mp (hsafe i j hij) hx (hsub hd)

end Cslib.Complexity.HiddenValues
