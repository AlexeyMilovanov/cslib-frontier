/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair

/-!
# The positions of the bits of an encoded structure

The encoding `encStructure ⟨n, tables⟩` of an input is the framed cardinality in unary followed by
the framed truth tables (`Cslib.Logic.encStructure_eq`). This file locates its bits: the markers of
the unary cardinality, and for each table its start (`Cslib.Logic.tableStart`), its markers, its
bits and its terminator. Past the last table there is nothing to read. These are the facts an
algorithm with random access to the encoding needs, such as the logarithmic-space model checker
`Cslib.Logic.Vocabulary.modelChecker`.

## Main definitions

* `Cslib.Logic.tableStart`: the position of a truth table in the encoding of an input.
* `Cslib.Logic.Vocabulary.encStructurePrefix`: the framed cardinality followed by the framed
  tables of the first `m` symbols of a vocabulary.

## Main results

* `Cslib.Logic.encStructure_eq`: the encoding of an input as a concatenation of frames.
* `Cslib.Logic.drop_tableStart`: the encoding from the start of a table on.
* `Cslib.Logic.getElem?_encStructure_two_mul`, `Cslib.Logic.getElem?_encStructure_two_mul_card`:
  the markers of the cardinality.
* `Cslib.Logic.getElem?_encStructure_tableStart_two_mul`,
  `Cslib.Logic.getElem?_encStructure_tableStart_two_mul_add_one`,
  `Cslib.Logic.getElem?_encStructure_tableStart_two_mul_length`: the markers, bits and terminator
  of a table.
* `Cslib.Logic.getElem?_encStructure_tableStart_length_add`: nothing follows the last table.
* `Cslib.Logic.Vocabulary.encStructurePrefix_count`,
  `Cslib.Logic.Vocabulary.length_encStructurePrefix`: the full prefix is the encoding, and each
  prefix ends at a table start.

## References

* [N. Immerman, *Descriptive Complexity*, Section 2.1][Immerman1999]
-/

@[expose] public section

namespace Cslib.Logic

open Turing.MultiTapeTM

/-- The encoding of an input: its framed cardinality in unary, then its framed tables. -/
theorem encStructure_eq (a : EncodedStructure) :
    encStructure a = delimit (List.replicate a.card true) ++ a.tables.flatMap delimit := by
  simp only [encStructure_apply, encStructureFields, encList, encProd_apply, encUnary_apply,
    encBits]
  rfl

/-- The position of the `i`-th truth table in the encoding of an input; past the last table, the
length of the encoding. -/
def tableStart (a : EncodedStructure) (i : ℕ) : ℕ :=
  2 * a.card + 1 + ((a.tables.take i).map fun t => 2 * t.length + 1).sum

/-- The encoding from the `i`-th table on. -/
theorem drop_tableStart (a : EncodedStructure) (i : ℕ) :
    (encStructure a).drop (tableStart a i) = (a.tables.drop i).flatMap delimit := by
  have h : a.tables.flatMap delimit =
      (a.tables.take i).flatMap delimit ++ (a.tables.drop i).flatMap delimit := by
    rw [← List.flatMap_append, List.take_append_drop]
  rw [encStructure_eq, tableStart, ← List.drop_drop, List.drop_left' (by simp [length_delimit]), h]
  exact List.drop_left' (length_flatMap_delimit _)

/-- Indexing `encStructure a` at `tableStart a i + q` reads position `q` in the framed tables
starting at index `i`. -/
theorem getElem?_encStructure_tableStart_add (a : EncodedStructure) (i q : ℕ) :
    (encStructure a)[tableStart a i + q]? = ((a.tables.drop i).flatMap delimit)[q]? := by
  rw [← drop_tableStart, List.getElem?_drop]

/-- The total length of `encStructure a` equals `tableStart a a.tables.length`. -/
theorem length_encStructure (a : EncodedStructure) :
    (encStructure a).length = tableStart a a.tables.length := by
  rw [encStructure_eq, tableStart, List.take_length, List.length_append, length_delimit,
    length_flatMap_delimit, List.length_replicate]

/-- For `i < a.tables.length`, `tableStart a (i + 1)` advances past the framed `i`-th table of
length `2 * a.tables[i].length + 1`. -/
theorem tableStart_succ {a : EncodedStructure} {i : ℕ} (hi : i < a.tables.length) :
    tableStart a (i + 1) = tableStart a i + 2 * a.tables[i].length + 1 := by
  simp only [tableStart, List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]
  omega

/-- `tableStart a` is monotone in the table index. -/
theorem tableStart_mono (a : EncodedStructure) {i j : ℕ} (h : i ≤ j) :
    tableStart a i ≤ tableStart a j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rcases lt_or_ge j a.tables.length with hj | hj
    · rw [tableStart_succ hj]; omega
    · simpa only [tableStart, List.take_of_length_le hj,
        List.take_of_length_le (Nat.le_succ_of_le hj)] using ih

/-- Every table start position is at most `(encStructure a).length`. -/
theorem tableStart_le_length (a : EncodedStructure) (i : ℕ) :
    tableStart a i ≤ (encStructure a).length := by
  rcases le_or_gt i a.tables.length with h | h
  · rw [length_encStructure]
    exact tableStart_mono a h
  · simp only [tableStart, List.take_of_length_le h.le]
    rw [length_encStructure, tableStart, List.take_length]

/-- The framed unary cardinality prefix of length `2 * a.card + 1` fits within
`encStructure a`. -/
theorem two_mul_card_add_one_le_length (a : EncodedStructure) :
    2 * a.card + 1 ≤ (encStructure a).length :=
  (Nat.le_add_right _ _).trans (tableStart_le_length a 0)

/-! ### The bits -/

/-- The markers of the cardinality. -/
theorem getElem?_encStructure_two_mul {a : EncodedStructure} {k : ℕ} (hk : k < a.card) :
    (encStructure a)[2 * k]? = some true := by
  rw [encStructure_eq, List.getElem?_append_left
      (by simp only [length_delimit, List.length_replicate]; omega),
    getElem?_delimit_two_mul (by simpa using hk)]

/-- The terminator of the cardinality. -/
theorem getElem?_encStructure_two_mul_card (a : EncodedStructure) :
    (encStructure a)[2 * a.card]? = some false := by
  rw [encStructure_eq, List.getElem?_append_left (by simp [length_delimit])]
  simpa using getElem?_delimit_two_mul_length (List.replicate a.card true)

private theorem flatMap_delimit_drop {a : EncodedStructure} {i : ℕ} (hi : i < a.tables.length) :
    (a.tables.drop i).flatMap delimit =
      delimit a.tables[i] ++ (a.tables.drop (i + 1)).flatMap delimit := by
  rw [List.drop_eq_getElem_cons hi, List.flatMap_cons]

/-- The markers of a table. -/
theorem getElem?_encStructure_tableStart_two_mul {a : EncodedStructure} {i j : ℕ}
    (hi : i < a.tables.length) (hj : j < a.tables[i].length) :
    (encStructure a)[tableStart a i + 2 * j]? = some true := by
  rw [getElem?_encStructure_tableStart_add, flatMap_delimit_drop hi,
    List.getElem?_append_left (by simp only [length_delimit]; omega), getElem?_delimit_two_mul hj]

/-- The bits of a table. -/
theorem getElem?_encStructure_tableStart_two_mul_add_one {a : EncodedStructure} {i j : ℕ}
    (hi : i < a.tables.length) (hj : j < a.tables[i].length) :
    (encStructure a)[tableStart a i + 2 * j + 1]? = some a.tables[i][j] := by
  rw [Nat.add_assoc, getElem?_encStructure_tableStart_add, flatMap_delimit_drop hi,
    List.getElem?_append_left (by simp only [length_delimit]; omega),
    getElem?_delimit_two_mul_add_one hj, List.getElem?_eq_getElem hj]

/-- The terminator of a table. -/
theorem getElem?_encStructure_tableStart_two_mul_length {a : EncodedStructure} {i : ℕ}
    (hi : i < a.tables.length) :
    (encStructure a)[tableStart a i + 2 * a.tables[i].length]? = some false := by
  rw [getElem?_encStructure_tableStart_add, flatMap_delimit_drop hi,
    List.getElem?_append_left (by simp [length_delimit]), getElem?_delimit_two_mul_length]

/-- Nothing follows the last table. -/
theorem getElem?_encStructure_tableStart_length_add (a : EncodedStructure) (q : ℕ) :
    (encStructure a)[tableStart a a.tables.length + q]? = none :=
  List.getElem?_eq_none (by rw [length_encStructure]; omega)

/-- There is a bit at the start of every table. -/
theorem getElem?_encStructure_tableStart_isSome {a : EncodedStructure} {i : ℕ}
    (hi : i < a.tables.length) : ((encStructure a)[tableStart a i]?).isSome := by
  rw [← Nat.add_zero (tableStart a i), getElem?_encStructure_tableStart_add,
    flatMap_delimit_drop hi]
  simp [length_delimit]

/-! ### Prefixes through the first tables -/

namespace Vocabulary

variable {L : FirstOrder.Language} (v : Vocabulary L)

/-- The prefix of `encStructure a` consisting of `delimit (encUnary a.card)` followed by the framed
truth tables of the first `m` relation symbols of `v`. -/
def encStructurePrefix (a : EncodedStructure) (m : ℕ) : List Bool :=
  delimit (encUnary a.card) ++
    (((List.ofFn fun i : Fin v.count => v.table a (v.symbol i)).take m).flatMap delimit)

@[simp]
theorem encStructurePrefix_zero (a : EncodedStructure) :
    v.encStructurePrefix a 0 = delimit (encUnary a.card) := by
  simp [encStructurePrefix]

theorem encStructurePrefix_succ (a : EncodedStructure) (i : Fin v.count) :
    v.encStructurePrefix a (i.val + 1) =
      v.encStructurePrefix a i.val ++ delimit (v.table a (v.symbol i)) := by
  simp [encStructurePrefix, List.take_add_one, i.isLt, List.append_assoc]

theorem encStructurePrefix_count {a : EncodedStructure} (ha : v.WellFormed a) :
    v.encStructurePrefix a v.count = encStructure a := by
  simp only [encStructurePrefix, encStructure_apply, encStructureFields, encProd_apply, encList]
  congr 1
  have htables : (List.ofFn fun i : Fin v.count => v.table a (v.symbol i)) = a.tables := by
    refine List.ext_getElem (by simp [ha.1]) fun i hi hi' => ?_
    simp only [List.getElem_ofFn, table, index, Equiv.symm_apply_apply]
    exact List.getD_eq_getElem a.tables [] hi'
  rw [List.take_of_length_le (by simp), htables]
  rfl

/-- The prefix through the first `m` tables ends where the table at position `m` starts
(`Cslib.Logic.tableStart`). -/
theorem length_encStructurePrefix {a : EncodedStructure} {m : ℕ} (hm : m ≤ a.tables.length)
    (hmc : m ≤ v.count) : (v.encStructurePrefix a m).length = tableStart a m := by
  have htake :
      (List.ofFn fun i : Fin v.count => v.table a (v.symbol i)).take m = a.tables.take m := by
    refine List.ext_getElem (by simp only [List.length_take, List.length_ofFn]; omega)
      fun i hi hi' => ?_
    simp only [List.getElem_take, List.getElem_ofFn, table, index, Equiv.symm_apply_apply]
    exact List.getD_eq_getElem a.tables [] (by simp only [List.length_take] at hi'; omega)
  rw [encStructurePrefix, htake, List.length_append, length_delimit, length_flatMap_delimit,
    tableStart, encUnary_apply, List.length_replicate]

end Vocabulary

end Cslib.Logic
