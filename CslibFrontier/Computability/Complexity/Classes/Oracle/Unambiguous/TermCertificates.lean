/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.HiddenValues
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Certificates for signed terms with enabled addresses

At a fixed array the only dependence on an erasure set is through address enablement.
Combining the paths of the enablement trees along a satisfied term certifies acceptance.
-/

public section

namespace Cslib.Complexity.HiddenValues

open Finset

variable {A : Type*} {V : A → Type*} {ι : Type*}

/-- Present pairs must match the array at an enabled address. Negative pairs forbid this. -/
@[expose] def Term.Holds (t : Term V) (X : ∀ a, V a) (enabled : A → Bool) : Prop :=
  (∀ p ∈ t.pos, enabled p.1 = true ∧ X p.1 = p.2) ∧
  (∀ p ∈ t.neg, ¬ (enabled p.1 = true ∧ X p.1 = p.2))

open Classical in
/-- The addresses queried in either sign. -/
@[expose] noncomputable def Term.addresses (t : Term V) : Finset A :=
  t.pos.image Sigma.fst ∪ t.neg.image Sigma.fst

variable {t : Term V} {X : ∀ a, V a} {enabled : A → Bool}

open Classical in
theorem Term.card_addresses_le (t : Term V) : #t.addresses ≤ #t.pos + #t.neg :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem Term.Holds.active (h : t.Holds X enabled) : t.Active X :=
  fun p hp => (h.1 p hp).2

theorem Term.Holds.disabled_of_mem_hits (h : t.Holds X enabled) {a : A} (ha : a ∈ t.hits X) :
    enabled a = false :=
  Bool.eq_false_iff.mpr fun he => h.2 ⟨a, X a⟩ (Term.mem_hits.mp ha) ⟨he, rfl⟩

theorem Term.Holds.of_agree {e : A → Bool} (h : t.Holds X enabled)
    (he : ∀ a ∈ t.addresses, e a = enabled a) : t.Holds X e := by
  classical
  constructor
  · intro p hp
    rw [he _ (mem_union_left _ (mem_image_of_mem Sigma.fst hp))]
    exact h.1 p hp
  · intro p hp
    rw [he _ (mem_union_right _ (mem_image_of_mem Sigma.fst hp))]
    exact h.2 p hp

/-- The paths of all enablement trees on `Y` jointly certify the enablement of `U`. -/
theorem exists_enablement_certificate (R : Finset ι)
    (enable : Finset ι → A → Bool) (U : Finset A) {m : ℕ}
    (hG : ∀ a ∈ U, ∃ q : DecisionTree ι Bool,
      q.depth ≤ m ∧ q.Computes (fun x => enable (R.filter fun i => x i) a))
    (Y : Finset ι) (hY : Y ⊆ R) :
    ∃ C : Finset ι, #C ≤ #U * m ∧ ∀ Z ⊆ R, (∀ i ∈ C, i ∈ Z ↔ i ∈ Y) →
      ∀ a ∈ U, enable Z a = enable Y a := by
  classical
  choose q hdepth heval using fun a : U => hG a a.property
  let bits (D : Finset ι) (i : ι) := decide (i ∈ D)
  have read (a : U) (D) (hD : D ⊆ R) :
      (q a).eval (bits D) = enable D a := by
    have hu : (R.filter fun i => bits D i) = D := by
      ext i
      simp [bits, and_iff_right_of_imp (show i ∈ D → i ∈ R from fun h => hD h)]
    simpa only [hu] using heval a (bits D)
  let path (a : U) := (q a).queries (bits Y)
  refine ⟨U.attach.biUnion path, ?_, ?_⟩
  · refine (card_biUnion_le_card_mul _ _ m (fun a _ =>
      ((q a).card_queries_le_depth _).trans (hdepth a))).trans ?_
    rw [card_attach]
  intro Z hZ hagree a ha
  let j : U := ⟨a, ha⟩
  rw [← read j Z hZ, ← read j Y hY]
  refine (q j).eval_eq_of_forall_mem_queries fun i hi => ?_
  simp [bits, hagree i (mem_biUnion.mpr ⟨j, mem_attach _ j, hi⟩)]

/-- For an OR of signed terms of width `d`, a depth-`m` tree for each relevant address
gives certificates of size at most `d * m` on all accepting inputs. -/
theorem exists_certificate_of_enablement_trees (F : Finset (Term V))
    (X : ∀ a, V a) (R : Finset ι) (enable : Finset ι → A → Bool) (f : Finset ι → Bool)
    {d m : ℕ} (hw : ∀ t ∈ F, #t.pos + #t.neg ≤ d)
    (hf : ∀ Y ⊆ R, f Y = true ↔ ∃ t ∈ F, t.Holds X (enable Y))
    (hG : ∀ t ∈ F, ∀ a ∈ t.addresses, ∃ q : DecisionTree ι Bool,
      q.depth ≤ m ∧ q.Computes (fun x => enable (R.filter fun i => x i) a)) :
    ∀ Y ⊆ R, f Y = true → ∃ C : Finset ι, #C ≤ d * m ∧
      ∀ Z ⊆ R, (∀ i ∈ C, i ∈ Z ↔ i ∈ Y) → f Z = true := by
  intro Y hY ha
  obtain ⟨t, ht, hh⟩ := (hf Y hY).mp ha
  obtain ⟨C, hsize, hagree⟩ :=
    exists_enablement_certificate R enable t.addresses (hG t ht) Y hY
  refine ⟨C, hsize.trans (Nat.mul_le_mul_right _ (t.card_addresses_le.trans (hw t ht))), ?_⟩
  intro Z hZ hC
  exact (hf Z hZ).mpr ⟨t, ht, hh.of_agree (hagree Z hZ hC)⟩

end Cslib.Complexity.HiddenValues
