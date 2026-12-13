/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
import CslibFrontier.Foundations.Data.List.FlatMapPositions

/-!
# Binary search for an entry of a flattened list

To locate an entry at offset `j`, use `lowerBound` to test whether each block ends at
or before `j`. Empty blocks create repeated prefix lengths, but for in-range positions
the selected block contains the entry. Only prefixes of the given list matter.

These original results concern functional correctness. They do not charge for computing
prefix lengths or retrieving the selected block.

## Main results

* `Cslib.Algorithms.Lean.lowerBound_bracket` finds a true-to-false transition between
  given endpoints, even if the predicate changes direction elsewhere.
* `List.getElem?_flatMap_lowerBound` reduces lookup to one block using its prefix offset.
-/

public section

namespace Cslib.Algorithms.Lean

/-- Given opposite truth values at `lo` and `hi + 1`, search the intervening positions.
The result is the index of a true value followed by a false value. Without monotonicity
this need not be the first such transition. -/
theorem lowerBound_bracket (P : ℕ → Prop) [DecidablePred P] {lo hi : ℕ}
    (hle : lo ≤ hi) (hl : P lo) (hr : ¬ P (hi + 1)) :
    let i := lowerBound (fun j => decide (P (j + 1))) lo hi
    lo ≤ i ∧ i ≤ hi ∧ P i ∧ ¬ P (i + 1) := by
  have hb := lowerBound_bounds (fun j => decide (P (j + 1))) lo hi
  rw [max_eq_right hle] at hb
  refine ⟨hb.1, hb.2, ?_⟩
  clear hb
  fun_induction lowerBound (fun j => decide (P (j + 1))) lo hi with
  | case1 lo hi hlt hp ih => exact ih (by omega) (of_decide_eq_true hp) hr
  | case2 lo hi hlt hp ih => exact ih (by omega) hl (fun h => hp (decide_eq_true h))
  | case3 lo hi h => exact ⟨hl, (show lo = hi by omega) ▸ hr⟩

end Cslib.Algorithms.Lean

open Cslib.Algorithms.Lean

/-- Given the prefix lengths `S` of a list of blocks, find the block containing position
`j` by binary search. A position beyond the last block yields `none`. -/
theorem List.getElem?_flatMap_lowerBound {α β : Type*} (l : List α) (f : α → List β)
    (S : ℕ → ℕ) (hS : ∀ i ≤ l.length, S i = ((l.take i).flatMap f).length) (j : ℕ) :
    let i := lowerBound (fun t => decide (S (t + 1) ≤ j)) 0 (l.length - 1)
    (l.flatMap f)[j]? =
      if j < S l.length then l[i]?.bind (fun x => (f x)[j - S i]?) else none := by
  intro i
  have hlen : S l.length = (l.flatMap f).length := by simpa using hS l.length le_rfl
  split_ifs with hj
  · have h0 : S 0 ≤ j := by simp [hS 0 (Nat.zero_le _)]
    have hpos : 0 < l.length := Nat.pos_of_ne_zero fun he => by rw [he] at hj; omega
    have hb : i ≤ l.length - 1 ∧ S i ≤ j ∧ ¬ S (i + 1) ≤ j :=
      (lowerBound_bracket (fun k => S k ≤ j) (Nat.zero_le (l.length - 1)) h0
        (by simpa [Nat.sub_add_cancel hpos] using hj)).2
    obtain ⟨hi, hlo, hhi⟩ := hb
    have hi' : i < l.length := by omega
    rw [hS (i + 1) hi', List.take_succ_eq_append_getElem hi', List.flatMap_append,
      List.flatMap_singleton, List.length_append, ← hS i hi'.le] at hhi
    have hlocal : j - S i < (f l[i]).length := by omega
    rw [List.getElem?_eq_getElem hi', Option.bind_some, List.getElem?_eq_getElem hlocal,
      List.getElem?_eq_getElem (hlen ▸ hj)]
    congr 1
    refine Eq.trans ?_ (List.getElem_flatMap_prefix_add l f hi' hlocal)
    congr 1
    rw [← hS i hi'.le]
    omega
  · exact List.getElem?_eq_none (by omega)

-- The transition skips empty blocks between two nonempty blocks.
private example :
    lowerBound (fun t => decide (([1, 0, 0, 2].take (t + 1)).sum ≤ 1)) 0 3 = 3 := by
  rw [lowerBound, dite_eq_left (by decide), ite_eq_left (by decide),
    lowerBound, dite_eq_left (by decide), ite_eq_left (by decide),
    lowerBound_of_le _ (by decide)]
