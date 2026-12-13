/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Checking a sum of entries in a strided column

Read a stream of row indices, reject indices outside the table and compare the sum
of the selected entries in one column with an advertised value. The scan preserves
memory. Its cost is linear in the stream length.
-/

public section

namespace Cslib.WordRAM.StridedColumn

private abbrev src : Fin 13 := 0
private abbrev lengthReg : Fin 13 := 1
private abbrev zero : Fin 13 := 2
private abbrev one : Fin 13 := 3
private abbrev strideReg : Fin 13 := 4
private abbrev column : Fin 13 := 5
private abbrev terms : Fin 13 := 6
private abbrev claimed : Fin 13 := 7
private abbrev sumReg : Fin 13 := 8

/-- The Boolean verdict is one after every range and width check. -/
abbrev verdict : Fin 13 := 9

private abbrev selectorReg : Fin 13 := 10
private abbrev address : Fin 13 := 11
private abbrev cell : Fin 13 := 12

private def selectedWidth : Code .exact 13 := ram_exact[
  address ← selectorReg * strideReg; address ← column + address;
  cell ← *address; sumReg ← sumReg + cell]
private def lookup : Code .exact 13 :=
  .branch (.lt selectorReg terms) selectedWidth (.op (.const verdict 0))
private def advance : Code .exact 13 := ram_exact[src ← src + one; lengthReg ← lengthReg - one]
private def body : Code .exact 13 := .seq (.op (.load selectorReg src)) (.seq lookup advance)
private def loop : Code .exact 13 := .loop (.lt zero lengthReg) body
private def compare : Code .exact 13 :=
  .branch (.eq sumReg claimed) (.op (.copy verdict verdict)) (.op (.const verdict 0))

/-- Fixed loop over the selector words, followed by a literal width comparison. -/
def code : Code .exact 13 := .seq loop compare

/-- Initialize a column scan with the supplied physical row stride. -/
@[expose] def initialStride (stride start length table col N advertised : ℕ)
    (mem : ℕ → ℕ) : Data 13 :=
  ⟨![start, length, 0, 1, stride, table + col, N, advertised, 0, 1, 0, 0, 0], mem⟩

/-- Sum one column over the selected rows. Invalid indices contribute zero to this sum
and cause the separate range check to fail. -/
@[expose] def widthSum {N : ℕ} (width : Fin N → ℕ) (mem : ℕ → ℕ) (start length : ℕ) : ℕ :=
  ∑ i ∈ Finset.range length, if h : mem (start + i) < N then width ⟨_, h⟩ else 0

-- With no available rows, a masked sum of zero cannot certify that the stream is valid.
private example : widthSum (N := 0) Fin.elim0 (fun _ => 0) 0 1 = 0 ∧
    ¬ (∀ i < 1, (fun _ : ℕ => 0 : ℕ → ℕ) (0 + i) < 0) := by
  simp [widthSum]

/-- Check an actual column of the fixed selector-width table. Every invalid selector is rejected,
and on well-formed selectors the verdict exactly compares the sum with the announced width. -/
theorem exec_stride {w N stride : ℕ} (width : Fin N → ℕ)
    (table col start n advertised : ℕ)
    (mem : ℕ → ℕ) (hCol : col < stride) (hTable : Fits w (table + stride * N))
    (hStream : Fits w (start + n)) (hBudget : Fits w (widthSum width mem start n))
    (hRead : ∀ i : Fin N, mem (table + stride * i.val + col) = width i) :
    ∃ y, ExecWithin w code (initialStride stride start n table col N advertised mem) y
        (10 * n + 5) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ (∀ i < n, mem (start + i) < N) ∧
        widthSum width mem start n = advertised) := by
  let I (x : Data 13) := ∃ k ≤ n, x.mem = mem ∧ x.regs src = start + k ∧
    x.regs lengthReg = n - k ∧ x.regs sumReg = widthSum width mem start k ∧
    x.regs verdict ≤ 1 ∧ (x.regs verdict = 1 ↔ ∀ i < k, mem (start + i) < N)
  have init : I (initialStride stride start n table col N advertised mem) :=
    ⟨0, Nat.zero_le _, rfl, rfl, rfl, by simp [widthSum, initialStride, sumReg], le_rfl,
      by simp [initialStride, verdict]⟩
  unfold code loop
  wram_loop_invariant I measure (fun x => x.regs lengthReg) cost 8
    [initialStride, zero, Matrix.cons_val]
  · rintro v m ⟨k, hk, hm, hs, hl, hv, hb, hok⟩ go
    have hkn : k < n := by omega
    have hfit : Fits w (widthSum width mem start (k + 1)) :=
      hBudget.of_le (Finset.sum_le_sum_of_subset (Finset.range_mono hkn))
    have add : Fits w (start + k + 1) := hStream.of_le (by omega)
    have sub : Fits w (n - k - 1) := hStream.of_le (by omega)
    have addr (h : mem (start + k) < N) :
        Fits w (table + col + mem (start + k) * stride) := by
      have ht := Nat.mul_le_mul_left stride h
      rw [Nat.mul_succ, Nat.mul_comm stride (mem _)] at ht
      exact hTable.of_le (by omega)
    have mul (h : mem (start + k) < N) : Fits w (mem (start + k) * stride) :=
      (addr h).of_le (Nat.le_add_left ..)
    have next (h : mem (start + k) < N) :
        widthSum width mem start k + mem (table + col + mem (start + k) * stride) =
          widthSum width mem start (k + 1) := by
      have ha : table + col + mem (start + k) * stride =
          table + stride * mem (start + k) + col := by ac_rfl
      rw [ha, hRead ⟨_, h⟩]
      simp only [widthSum, Finset.sum_range_succ, dite_eq_left h]
    wram_exec [body, lookup, selectedWidth, advance, initialStride, one, strideReg, column,
      terms, Matrix.cons_val, hm, hs, hl, hv, mul, addr, next, hfit, add, sub]
    case pos =>
      have h : mem (start + k) < N := by assumption
      wram_simp [hm, hv, hb, hok, hl, next h]
      refine ⟨⟨k + 1, hkn, ?_⟩, by omega⟩
      rw [Nat.forall_lt_succ_right]
      simp [Nat.add_assoc, Nat.sub_add_eq, h]
    case neg =>
      have h : ¬mem (start + k) < N := by assumption
      wram_simp [hm, hv, hl]
      refine ⟨⟨k + 1, hkn, ?_⟩, by omega⟩
      rw [Nat.forall_lt_succ_right]
      simp [widthSum, Finset.sum_range_succ, h, Nat.sub_add_eq, Nat.add_assoc]
  · rintro v m ⟨k, hk, hm, _, hl, hv, hb, hok⟩ stop
    obtain rfl : k = n := by omega
    wram_exec [compare, initialStride, claimed, Matrix.cons_val, hv]
    case pos =>
      have h : widthSum width mem start k = advertised := by assumption
      wram_simp [hm, hb, hok, h]
    case neg =>
      have h : widthSum width mem start k ≠ advertised := by assumption
      wram_simp [hm, h, and_false]

end Cslib.WordRAM.StridedColumn

end
