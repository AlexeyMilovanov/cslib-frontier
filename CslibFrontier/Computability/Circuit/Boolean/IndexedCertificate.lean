/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.IndexedAction
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Foundations.Data.Hamming

/-!
# How many continuation answers certify a hard word?

A deterministic selector sees a continuation only through its queries. Any
completion agreeing on the transcript must preserve the hardness of its answer.
Fill all other entries with the target bit at that address. An action that always
resumes then makes errors only at queried entries. If it has enough spare gates,
it can also repair some of those errors.

## Main results

* `Cslib.Circuits.Boolean.lt_card_indexed_disagreements` bounds the number of
  observed disagreements for each action that always resumes.
* `Cslib.Circuits.Boolean.two_columns_of_indexed_certificate` finds two distinct
  local actions that must each have many such answers. The bound holds on each
  successful transcript, even with adaptive queries.
* `Cslib.Circuits.Boolean.card_indexed_family_certificate` counts the distinct
  queries required across the whole family.

The resource is access to an arbitrary continuation. There is no restriction on
local computation. This is a finite oracle lower bound.
-/

public section

namespace Cslib.Circuits.Boolean

open Finset

variable {ι : Type*} [Fintype ι] {w m s e r : ℕ} (code : ι ↪ BitString w)
  (halt value : BitString m) (resume : ι → BooleanFunction m → Bool)
  (asked : ι → BooleanFunction m → Prop) [∀ i, DecidablePred (asked i)] (y : ι → Bool)

/-- Every completion of the observed answers must leave the selected word hard.
An action with enough budget to repair `r` bits must already have more than `r + e`
observed disagreements if it always resumes. -/
theorem lt_card_indexed_disagreements (hne : halt ≠ value)
    (hcert : ∀ other : ι → BooleanFunction m → Bool,
      (∀ i a, asked i a → other i a = resume i a) →
      ∀ g, complexity interpretation (single g) ≤ s →
        e < hammingDist (runIndexedAction code halt value other g) y)
    (f : BooleanFunction (w + m)) (hf : ∀ i, f (Fin.append (code i) halt) = false)
    (hcost : complexity interpretation (single f) + indexedRepairCost w r ≤ s) :
    r + e < #{i | let a := fun z => f (Fin.append (code i) z)
                  asked i a ∧ resume i a ≠ y i} := by
  let other := fun i a => if asked i a then resume i a else y i
  have hother (i a) (h : asked i a) : other i a = resume i a := by simp [other, h]
  by_contra! h
  have hd : hammingDist (runIndexedAction code halt value other f) y ≤ r + e := by
    refine (card_le_card ?_).trans h
    intro i hi
    have hh := (mem_filter.mp hi).2
    simp only [runIndexedAction, hf, Bool.false_eq_true, ite_false, other] at hh
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    split at hh
    · exact ⟨by assumption, hh⟩
    · exact (hh rfl).elim
  obtain ⟨z, hz, he⟩ := exists_hammingDist_le_and_hammingDist_le hd
  obtain ⟨g, hg, hc⟩ := exists_runIndexedAction_eq code halt value other hne f z
  have hsize : complexity interpretation (single g) ≤ s := by
    exact hc.trans ((Nat.add_le_add_left (indexedRepairCost_mono w hz) _).trans hcost)
  exact (hcert other hother g hsize).not_ge (hg.symm ▸ he)

/-- Two different columns of the continuation must each contain more than
`r + e` queried disagreements. A constant and a suffix literal access the two
columns with at most one gate each. -/
theorem two_columns_of_indexed_certificate (hne : halt ≠ value)
    (hcert : ∀ other : ι → BooleanFunction m → Bool,
      (∀ i a, asked i a → other i a = resume i a) →
      ∀ g, complexity interpretation (single g) ≤ s →
        e < hammingDist (runIndexedAction code halt value other g) y)
    (hcost : 1 + indexedRepairCost w r ≤ s) :
    ∃ a b : BooleanFunction m, a ≠ b ∧
      r + e < #{i | asked i a ∧ resume i a ≠ y i} ∧
      r + e < #{i | asked i b ∧ resume i b ≠ y i} := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  let f : BooleanFunction (w + m) := fun x => decide (x (Fin.natAdd w k) = value k)
  have cheap : Synthesis interpretation (inputs _) {f} 1 :=
    Synthesis.literal (s := inputs (w + m)) (f := fun x => x (Fin.natAdd w k))
      ⟨Fin.natAdd w k, rfl⟩ (value k)
  have bound := lt_card_indexed_disagreements (s := s) (e := e) (r := r)
    code halt value resume asked y hne hcert
  refine ⟨fun _ => false, fun z => decide (z k = value k), ?_, ?_, ?_⟩
  · intro h
    simpa using congrFun h value
  · exact bound (fun _ => false) (fun _ => rfl)
      ((Nat.add_le_add_right (Synthesis.const false).complexity_le _).trans hcost)
  · simpa [f] using bound f (fun _ => by simp [f, hk])
      ((Nat.add_le_add_right cheap.complexity_le _).trans hcost)

/-- A transcript certifying one word for a whole family needs two sets of
`r + e + 1` different queries per member. The continuations can vary independently.
For a deterministic oracle algorithm correct on every input, all completions of
its transcript lead to the same answer, giving the hypothesis `hcert`. -/
theorem card_indexed_family_certificate {δ : Type*} [Fintype δ]
    (code : δ → ι ↪ BitString w) (halt value : δ → BitString m)
    (resume : δ → ι → BooleanFunction m → Bool)
    (Q : Finset (δ × ι × BooleanFunction m)) (y : ι → Bool)
    (hne : ∀ j, halt j ≠ value j)
    (hcert : ∀ other : δ → ι → BooleanFunction m → Bool,
      (∀ j i a, (j, i, a) ∈ Q → other j i a = resume j i a) →
      ∀ j g, complexity interpretation (single g) ≤ s →
        e < hammingDist (runIndexedAction (code j) (halt j) (value j) (other j) g) y)
    (hcost : 1 + indexedRepairCost w r ≤ s) :
    Fintype.card δ * (2 * (r + e + 1)) ≤ #Q := by
  classical
  have cols (j : δ) : ∃ p : Bool → BooleanFunction m, Function.Injective p ∧
      ∀ b, r + e < #{i | (j, i, p b) ∈ Q} := by
    have cert := two_columns_of_indexed_certificate (s := s) (e := e) (r := r)
      (code j) (halt j) (value j) (resume j) (fun i a => (j, i, a) ∈ Q) y (hne j)
    have extend (alt : ι → BooleanFunction m → Bool)
        (ha : ∀ i a, (j, i, a) ∈ Q → alt i a = resume j i a) :=
      hcert (Function.update resume j alt) (by
        intro l i a h
        by_cases hl : l = j
        · subst l
          simpa using ha i a h
        · simp [hl]) j
    obtain ⟨a, b, hab, ha, hb⟩ := cert (fun alt h => by simpa using extend alt h) hcost
    have sub (c : BooleanFunction m) :
        #{i | (j, i, c) ∈ Q ∧ resume j i c ≠ y i} ≤ #{i | (j, i, c) ∈ Q} :=
      card_le_card (monotone_filter_right _ fun _ _ h => h.1)
    refine ⟨fun x => if x then a else b, ?_, ?_⟩
    · intro x z
      cases x <;> cases z <;> simp [hab, Ne.symm hab]
    · rintro (_ | _)
      · exact hb.trans_le (sub b)
      · exact ha.trans_le (sub a)
  choose p hp hc using cols
  let obs (j : δ) (b : Bool) := univ.filter fun i => (j, i, p j b) ∈ Q
  have emb (j : δ) (b : Bool) : Nonempty (Fin (r + e + 1) ↪ ↥(obs j b)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact hc j b)
  let u (j : δ) (b : Bool) := Classical.choice (emb j b)
  let f : δ × Bool × Fin (r + e + 1) → δ × ι × BooleanFunction m :=
    fun ⟨j, b, k⟩ => (j, (u j b k).val, p j b)
  have hinj : Function.Injective f := by
    rintro ⟨j, b, k⟩ ⟨j', b', k'⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨rfl, h₁, h₂⟩ := h
    obtain rfl := hp j h₂
    obtain rfl := (u j b).injective (Subtype.ext h₁)
    rfl
  have hsub : univ.image f ⊆ Q := image_subset_iff.mpr fun ⟨j, b, k⟩ _ =>
    (mem_filter.mp (u j b k).property).2
  simpa only [card_image_of_injective _ hinj, card_univ, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin] using card_le_card hsub

-- With the shared half-address tables a one-gate action can still repair
-- 183,614 answers. Each member therefore costs at least 2,867,230 queries.
private example {δ : Type*} [Fintype δ] (code : δ → ι ↪ BitString 24)
    (halt value : δ → BitString 1) (resume : δ → ι → BooleanFunction 1 → Bool)
    (Q : Finset (δ × ι × BooleanFunction 1)) (y : ι → Bool)
    (hne : ∀ j, halt j ≠ value j)
    (hcert : ∀ other : δ → ι → BooleanFunction 1 → Bool,
      (∀ j i a, (j, i, a) ∈ Q → other j i a = resume j i a) →
      ∀ j g, complexity interpretation (single g) ≤ 400000 →
        1250000 < hammingDist (runIndexedAction (code j) (halt j) (value j) (other j) g) y) :
    Fintype.card δ * 2867230 ≤ #Q :=
  card_indexed_family_certificate (r := 183614) code halt value resume Q y hne hcert (by decide)

end Cslib.Circuits.Boolean
