/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.StridedColumn
public import CslibFrontier.Computability.WordRAM.ReadOnlyTests
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors

/-!
# Checking the payload widths of a selector stream

The header consists of fixed-width binary selectors. Each selector describes one row of a
row-major table of widths, and summing the selected rows gives the expected payload widths.
The program tests the claims one column at a time and rejects out-of-range selectors.
The same program works for any layout with the given number of columns.

## Main results

* `exec_anchor_columns` identifies the program's verdict with successful header decoding
  and equality of the payload widths.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeWidth

open Cslib.WordRAM Cslib.WordRAM.StridedColumn

/-- The fixed program for the given public number of declared width columns. -/
def columnsCode (columns : ℕ) : Code .exact (columns * 13 + 1) :=
  ReadOnlyTests.code columns code verdict

/-- All column scans read one shared selector stream and the same row-major width table. -/
@[expose] def columnsInitial {columns : ℕ} (start length table N : ℕ)
    (claim : Fin columns → ℕ) (mem : ℕ → ℕ) : Data (columns * 13 + 1) :=
  ReadOnlyTests.initial (fun j =>
    (initialStride columns start length table j.val N (claim j) mem).regs) mem

/-- Test all payload widths against one packed header. Columns cover the label set and may
repeat labels. Each scan charges ten steps per selector and checks the selector range, so
at least one physical column is required. Only the actual column sums must fit a word. -/
theorem exec_anchor_columns {E : Type*} {w N u s columns : ℕ} (width : Fin N → E → ℕ)
    (order : Fin columns → E) (covers : Function.Surjective order)
    (table start : ℕ) (claim : E → ℕ) (mem : ℕ → ℕ) (header : Fin u → BitString s)
    (hPos : 0 < columns) (hTable : Fits w (table + columns * N)) (hStream : Fits w (start + u))
    (hBudget : ∀ e, Fits w (widthSum (fun i => width i e) mem start u)) (hOne : Fits w 1)
    (hRead : ∀ (i : Fin N) (j : Fin columns), mem (table + columns * i.val + j.val) =
      width i (order j))
    (hPack : ∀ i : Fin u, mem (start + i.val) = (BitString.equivFin s (header i)).val) :
    ∃ y, ExecWithin w (columnsCode columns) (columnsInitial start u table N (claim ∘ order) mem) y
        ((10 * u + 6) * columns + 1) ∧
      y.mem = mem ∧ y.regs (ReadOnlyTests.verdict columns 13) ≤ 1 ∧
      (y.regs (ReadOnlyTests.verdict columns 13) = 1 ↔
        ∃ selector, decodeSelectors N header = some selector ∧
          payloadWidth width selector = claim) := by
  let P (j : Fin columns) := (∀ i < u, mem (start + i) < N) ∧
    widthSum (fun i => width i (order j)) mem start u = claim (order j)
  let base (j : Fin columns) := initialStride columns start u table j.val N (claim (order j)) mem
  obtain ⟨y, hy, hm, hb, hv⟩ := ReadOnlyTests.exec code verdict base P mem (fun _ => rfl)
    (fun j => exec_stride (fun i => width i (order j)) table j.val start u
      (claim (order j)) mem j.isLt hTable hStream (hBudget _) (fun i => hRead i j)) hOne
  refine ⟨y, hy, hm, hb, hv.trans ?_⟩
  by_cases acceptable : ∀ i : Fin u, (BitString.equivFin s (header i)).val < N
  · let selector : Fin u → Fin N := fun i => ⟨_, acceptable i⟩
    have decode : decodeSelectors N header = some selector := by
      rw [decodeSelectors, dite_eq_left acceptable]
    have valid i (hi : i < u) : mem (start + i) < N := by
      rw [hPack ⟨i, hi⟩]
      exact acceptable ⟨i, hi⟩
    have eval (e : E) : widthSum (fun i => width i e) mem start u =
        payloadWidth width selector e := by
      unfold widthSum payloadWidth
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hPack, dite_eq_left (acceptable i)]
    simp only [P, decode, Option.some.injEq, eval]
    constructor
    · intro h
      refine ⟨selector, rfl, funext fun e => ?_⟩
      obtain ⟨j, rfl⟩ := covers e
      exact (h j).2
    · rintro ⟨v, rfl, hv⟩ j
      exact ⟨valid, congrFun hv _⟩
  · rw [decodeSelectors, dite_eq_right acceptable]
    simp only [reduceCtorEq, false_and, exists_false, iff_false]
    intro h
    exact acceptable fun i => (hPack i) ▸ (h ⟨0, hPos⟩).1 i.val i.isLt

end Cslib.Circuits.Frontier.SixPartyLayout.NativeWidth
