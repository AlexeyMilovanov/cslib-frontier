/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Algebra.BigOperators.Fin

/-!
# Count keys smaller than a selected key in one fixed-stride group

Only the group is visited. There are five instructions per key, plus loop
control, independently of the magnitudes of the keys.
-/

public section

namespace Cslib.WordRAM.StridedComparisonCount


private abbrev ptr : Fin 7 := 0
private abbrev stop : Fin 7 := 1
private abbrev stride : Fin 7 := 2
private abbrev one : Fin 7 := 3
private abbrev needle : Fin 7 := 4
private abbrev value : Fin 7 := 5

/-- The result is the number of stored keys strictly below the query. -/
abbrev result : Fin 7 := 6

private def visit : Code .exact 7 :=
  ram_exact[value ← *ptr; if value < needle then [result ← result + one] else [result ← result];
    ptr ← ptr + stride]

/-- Scan the selected physical group in its existing order. -/
def code : Code .exact 7 := .loop (.lt ptr stop) visit

/-- Only the cursor, comparison scratch word and result can be written by the scan. -/
theorem preserves (i : Fin 7) (hi : i ≠ 0 ∧ i ≠ 5 ∧ i ≠ 6) : code.Preserves i :=
  (by decide : ∀ j : Fin 7, j ≠ 0 ∧ j ≠ 5 ∧ j ≠ 6 → code.Preserves j) i hi

/-- The two cursor addresses delimit one fixed-stride group of stored keys. -/
@[expose] def initial (base step len query : ℕ) (mem : ℕ → ℕ) : Data 7 :=
  ⟨![base, base + step * len, step, 1, query, 0, 0], mem⟩

/-- Initialize every input register except the loaded comparison scratch word. -/
@[expose] def Ready (base step len query : ℕ) (x : Data 7) : Prop :=
  ∀ i : Fin 7, i ≠ 5 → x.regs i = (initial base step len query x.mem).regs i

/-- Run the fixed comparison loop with exact memory framing and a linear instruction bound. -/
theorem exec {w base step len query : ℕ} (x : Data 7) (ready : Ready base step len query x)
    (stepPos : 0 < step) (fits : Fits w (base + step * len)) :
    ∃ y, ExecWithin w code x y (7 * len + 2) ∧ y.mem = x.mem ∧
      y.regs result = ∑ i : Fin len, if x.mem (base + step * i.val) < query then 1 else 0 := by
  let small (i : ℕ) := ∑ h ∈ Finset.range i, if x.mem (base + step * h) < query then 1 else 0
  have smallLe (i : ℕ) : small i ≤ i := by
    induction i with
    | zero => simp [small]
    | succ i ih =>
      rw [show small (i + 1) = small i +
        (if x.mem (base + step * i) < query then 1 else 0) by simp only [small,
        Finset.sum_range_succ]]
      split <;> omega
  let state (i : ℕ) (z : Data 7) :=
    z.mem = x.mem ∧ z.regs ptr = base + step * i ∧ z.regs stop = base + step * len ∧
      z.regs stride = step ∧ z.regs one = 1 ∧ z.regs needle = query ∧ z.regs result = small i
  let I (i : ℕ) (z : Data 7) := i ≤ len ∧ state i z
  have start : state 0 x := by
    refine ⟨rfl, ?_, ready stop (by decide), ready stride (by decide), ready one (by decide),
      ready needle (by decide), ?_⟩
    · rw [Nat.mul_zero, Nat.add_zero]
      exact ready ptr (by decide)
    · simp only [small, Finset.range_zero, Finset.sum_empty]
      exact ready result (by decide)
  have body (i : ℕ) (z : Data 7) (hz : I i z) (cond : (Cond.lt ptr stop).Holds z) :
      ∃ j y, ExecWithin w visit z y 5 ∧ I j y ∧ len - j < len - i := by
    obtain ⟨hle, inv⟩ := hz
    obtain ⟨mem, atPtr, atStop, atStep, atOne, atKey, atResult⟩ := inv
    have hi : i < len := by
      refine lt_of_le_of_ne hle ?_
      intro eq
      change z.regs ptr < z.regs stop at cond
      rw [atPtr, atStop, eq] at cond
      exact (Nat.lt_irrefl _) cond
    have greater := Nat.mul_le_mul_left step (Nat.succ_le_of_lt hi)
    have haddr : Fits w (base + step * i + step) := fits.of_le (by
      rw [Nat.mul_succ] at greater
      omega)
    have limit : len ≤ base + step * len := by
      have := Nat.mul_le_mul_right len (Nat.succ_le_of_lt stepPos)
      simp only [Nat.one_mul] at this
      omega
    have hcount : Fits w (small i + 1) := fits.of_le (by have := smallLe i; omega)
    have read : z.mem (base + step * i) = x.mem (base + step * i) := congrFun mem _
    obtain ⟨y, run, after⟩ : ∃ y, ExecWithin w visit z y 5 ∧ state (i + 1) y := by
      apply WP.exists_execWithin
      wram_exec [visit, atPtr, atStep, atOne, atKey, atResult, read, haddr, hcount]
      case pos =>
        refine ⟨mem, ?_, atStop, atStep, atOne, atKey, ?_⟩
        · change base + step * i + step = base + step * (i + 1)
          rw [Nat.mul_succ, Nat.add_assoc]
        · have hc : x.mem (base + step * i) < query := by assumption
          change small i + 1 = small (i + 1)
          simp only [small, Finset.sum_range_succ, ite_eq_left hc]
      case neg =>
        refine ⟨mem, ?_, atStop, atStep, atOne, atKey, ?_⟩
        · change base + step * i + step = base + step * (i + 1)
          rw [Nat.mul_succ, Nat.add_assoc]
        · have hc : ¬x.mem (base + step * i) < query := by assumption
          change small i = small (i + 1)
          simp only [small, Finset.sum_range_succ, ite_eq_right hc, Nat.add_zero]
    exact ⟨i + 1, y, run, ⟨hi, after⟩, by omega⟩
  obtain ⟨i, y, run, ⟨hi, st⟩, done⟩ :=
    ExecWithin.loop_invariant_state I (fun j => len - j) body (s := 0) (x := x)
      ⟨Nat.zero_le _, start⟩
  obtain ⟨kept, ptrAt, stopAt, _, _, _, resultAt⟩ := st
  have last : i = len := by
    refine le_antisymm hi (Nat.le_of_not_gt ?_)
    intro lt
    apply done
    change y.regs ptr < y.regs stop
    rw [ptrAt, stopAt]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left lt stepPos) _
  simp only [Nat.sub_zero, Nat.mul_comm len] at run
  subst i
  refine ⟨y, run, kept, resultAt.trans ?_⟩
  exact (Fin.sum_univ_eq_sum_range _ _).symm

end Cslib.WordRAM.StridedComparisonCount
