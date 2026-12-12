/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.WordsOfLength

/-!
# Grouping rows by a fixed prefix

Rows are partitioned by a fixed-length prefix. The remaining suffixes index the
columns of a group, including when only a subset of the rows survives.
-/

public section

namespace Cslib.Complexity.PasswordOracle

open Finset BitString

/-- The Boolean words of length `r`. -/
abbrev Rows (r : ℕ) := ↥(wordsOfLength r)

/-- Suffixes of length `c` whose concatenation with `w` belongs to `S`. -/
@[expose] noncomputable def children (S : Finset (List Bool)) (w : List Bool) (c : ℕ) :
    Finset (List Bool) :=
  (wordsOfLength c).filter fun z => w ++ z ∈ S

/-- Rows with prefix `w` and suffix of length `c`. -/
@[expose] noncomputable def group {r : ℕ} (w : List Bool) (c : ℕ) : Finset (Rows r) :=
  open Classical in
  univ.filter fun a => ∃ z : List Bool, z.length = c ∧ a.val = w ++ z

/-- The count of suffixes equals the count of selected rows in their prefix group. -/
theorem card_children_eq_card_inter {r : ℕ} (w : List Bool) (c : ℕ)
    (h : w.length + c = r) (S : Finset (Rows r)) :
    #(children (S.image Subtype.val) w c) = #(S ∩ group w c) := by
  classical
  have length_eq {z : List Bool} (hz : z ∈ children (S.image Subtype.val) w c) :
      (w ++ z).length = r := by
    rw [List.length_append, mem_wordsOfLength.mp (mem_filter.mp hz).1, h]
  refine card_bij (fun z hz => ⟨w ++ z, mem_wordsOfLength.mpr (length_eq hz)⟩) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hzlen, hzS⟩ := mem_filter.mp hz
    obtain ⟨row, hrow, hval⟩ := mem_image.mp hzS
    have he : row = ⟨w ++ z, mem_wordsOfLength.mpr (length_eq hz)⟩ := Subtype.ext hval
    exact mem_inter.mpr ⟨he ▸ hrow,
      mem_filter.mpr ⟨mem_univ _, z, mem_wordsOfLength.mp hzlen, rfl⟩⟩
  · intro z _ z' _ hz
    exact (List.append_inj (congrArg Subtype.val hz) rfl).2
  · intro row hrow
    obtain ⟨z, hzlen, hz⟩ := (mem_filter.mp (mem_inter.mp hrow).2).2
    have hzS : w ++ z ∈ S.image Subtype.val :=
      mem_image.mpr ⟨row, (mem_inter.mp hrow).1, hz⟩
    exact ⟨z, mem_filter.mpr ⟨mem_wordsOfLength.mpr hzlen, hzS⟩, Subtype.ext hz.symm⟩

/-- The complete set of rows gives every suffix of the prescribed length. -/
private theorem children_wordsOfLength (w : List Bool) (c : ℕ) :
    children (wordsOfLength (w.length + c)) w c = wordsOfLength c := by
  ext z
  simp only [children, mem_filter, mem_wordsOfLength, List.length_append, Nat.add_left_cancel_iff,
    and_self]

/-- Every prefix group contains exactly `2^c` rows. -/
theorem card_group {r : ℕ} (w : List Bool) (c : ℕ) (h : w.length + c = r) :
    #(group (r := r) w c) = 2 ^ c := by
  classical
  have himage : (univ : Finset (Rows r)).image Subtype.val = wordsOfLength r := by
    ext z
    constructor
    · rintro hz
      obtain ⟨row, _, rfl⟩ := mem_image.mp hz
      exact row.property
    · intro hz
      exact mem_image.mpr ⟨⟨z, hz⟩, mem_univ _, rfl⟩
  rw [← univ_inter (group (r := r) w c), ← card_children_eq_card_inter w c h,
    himage, ← h, children_wordsOfLength, card_wordsOfLength]

/-- Each prefix group keeps at least a `2⁻ˡ` fraction of its original suffixes. -/
@[expose] def Dense (S : Finset (List Bool)) (a c l : ℕ) : Prop :=
  ∀ w ∈ wordsOfLength a, 2 ^ c ≤ 2 ^ l * #(children S w c)

/-- The surviving suffixes in the group indexed by `i`. -/
abbrev Columns (S : Finset (List Bool)) {a : ℕ} (c : ℕ) (i : Rows a) :=
  ↥(children S i.val c)

/-- Concatenate a group prefix with one of its surviving suffixes. -/
@[expose] def layout (S : Finset (List Bool)) (a c : ℕ) :
    (Σ i : Rows a, Columns S c i) → List Bool :=
  fun p => p.1.val ++ p.2.val

/-- Prefix and suffix are uniquely determined by the concatenated word. -/
theorem layout_injective (S : Finset (List Bool)) (a c : ℕ) :
    Function.Injective (layout S a c) := by
  rintro ⟨i, z⟩ ⟨j, t⟩ he
  have hl := (mem_wordsOfLength.mp i.property).trans (mem_wordsOfLength.mp j.property).symm
  obtain ⟨hi, hz⟩ := List.append_inj he hl
  obtain rfl : i = j := Subtype.ext hi
  obtain rfl : z = t := Subtype.ext hz
  rfl

/-- Concatenation has the total length of its prefix and suffix. -/
theorem length_layout (S : Finset (List Bool)) (a c : ℕ) (p : Σ i : Rows a, Columns S c i) :
    (layout S a c p).length = a + c := by
  rw [layout, List.length_append, mem_wordsOfLength.mp p.1.property,
    mem_wordsOfLength.mp (mem_filter.mp p.2.property).1]

/-- The full set of rows is dense for every loss exponent. -/
theorem dense_wordsOfLength (a c l : ℕ) : Dense (wordsOfLength (a + c)) a c l := by
  intro w hw
  rw [← mem_wordsOfLength.mp hw, children_wordsOfLength, card_wordsOfLength]
  exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

end Cslib.Complexity.PasswordOracle
