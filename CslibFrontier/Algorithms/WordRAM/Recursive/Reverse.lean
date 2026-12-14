/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Procedure.Compile
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.WordRAM.Procedure.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Bounded

/-!
# Reversing a memory interval by tail calls

With inclusive endpoints in registers, the procedure swaps the endpoint words and tail-calls
itself on the smaller interval. The result specifies every memory cell, including cells
outside the interval. A tail call does not suspend a frame.

## Main definitions

* `RecursiveReverse.body` reverses an inclusive interval in place. `RecursiveReverse.program`
  applies it to a length-prefixed array.

## Main results

* `RecursiveReverse.eval` specifies the final value at every address and proves frame depth zero.
* `RecursiveReverse.executesList` returns the reversed list in at most
  `104 * (xs.length / 2) + 41` native instructions when the input and array endpoint fit.
-/

public section

namespace Cslib.Algorithms.WordRAM.RecursiveReverse

open Cslib.WordRAM Cslib.WordRAM.Procedure

/-- First address in the remaining interval. -/
abbrev lo : Fin 5 := 0
/-- Last address in the remaining interval. -/
abbrev hi : Fin 5 := 1
/-- Constant one. -/
abbrev one : Fin 5 := 2
/-- Scratch register for the word at the left endpoint. -/
abbrev lval : Fin 5 := 3
/-- Scratch register for the right endpoint word, initially holding the stack base. -/
abbrev rval : Fin 5 := 4

/-- Swap the endpoint words and move both endpoints towards the center. -/
@[expose] def swapEnds : Code .standard 5 := ram[
  lval ← *lo; rval ← *hi; *lo ← rval; *hi ← lval; lo ← lo + one; hi ← hi - one ]

/-- Reverse the inclusive interval in place. If the endpoints cross, return immediately. -/
@[expose] def body : Body 5 := proc[ if lo < hi then [ recur [⟪swapEnds⟫] ] else [ return ] ]

private theorem swapEnds_exec {w base a b : ℕ} (x : Data 5)
    (ha : x.regs lo = a) (hb : x.regs hi = b) (h₁ : x.regs one = 1)
    (hlt : a < b) (hbound : b < base) (hfit : Fits w b) :
    ∃ y, ExecBounded w base swapEnds x y 6 ∧ y.regs lo = a + 1 ∧ y.regs hi = b - 1 ∧
      y.regs one = 1 ∧ y.mem = Function.update (Function.update x.mem a (x.mem b)) b (x.mem a) := by
  wram_exec bounded [ha, hb, h₁]

/-- Reverse the words from `a` through `b` using zero saved frames. Every other cell keeps its
value. An empty interval or singleton returns after the entry test. -/
theorem eval {w base a b : ℕ} (x : Data 5) (ha : x.regs lo = a) (hb : x.regs hi = b)
    (h₁ : x.regs one = 1) (hbound : b < base) (hfit : Fits w b) :
    ∃ y t, body.Eval w base (Fin.castLEEmb (by decide : 0 ≤ 5)) body x y t 0 ∧
      t = 8 * ((b + 1 - a) / 2) + 2 ∧
      ∀ i, y.mem i = if a ≤ i ∧ i ≤ b then x.mem (a + (b - i)) else x.mem i := by
  by_cases hlt : a < b
  · obtain ⟨s, hr, hsa, hsb, ho, hmem⟩ := swapEnds_exec x ha hb h₁ hlt hbound hfit
    obtain ⟨y, t, rec, cost, result⟩ := eval (w := w) (base := base) (a := a + 1) (b := b - 1)
      s hsa hsb ho (by lia) (hfit.of_le (Nat.sub_le b 1))
    refine ⟨y, _, Body.EvalWith.branch_pos (by simpa [Cond.Holds, ha, hb] using hlt)
      (.exec hr (.tail rec)), ?_, ?_⟩
    · simp only [ControlCosts.source]; lia
    · intro i
      rw [result, hmem]
      by_cases leftEnd : i = a <;> by_cases rightEnd : i = b <;>
        simp only [Function.update_apply] <;> split_ifs <;> congr 1 <;> lia
  · have ht : ¬(Cond.lt lo hi).Holds x := by simpa [Cond.Holds, ha, hb] using hlt
    refine ⟨x, 2, .branch_neg ht .ret, by lia, fun i => ?_⟩
    split_ifs <;> congr 1
    lia
termination_by b - a

/-- The flat program reverses its length-prefixed input in place and returns the header
address zero. Its stack starts just beyond the array. -/
@[expose] def program : Program .standard 13 :=
  let o := userReg one
  let l := userReg lo
  let h := userReg hi
  let endAddr := userReg rval
  (Code.seq (ram[ o ← #1; l ← o; h ← *h; endAddr ← h + o ])
    (body.compile (Fin.castLEEmb (by decide : 0 ≤ 5)) rval)).program (zeroReg (r := 5))

/-- The compiled tail recursion reverses every admissible input (`InputFits w xs`) with room for
the stack base (`Fits w (xs.length + 1)`) in at most `104 * (xs.length / 2) + 41` instructions,
including initialization and the final halt. -/
theorem executesList {w : ℕ} (xs : List ℕ) (hfit : InputFits w xs)
    (hroom : Fits w (xs.length + 1)) :
    ∃ steps ≤ 104 * (xs.length / 2) + 41, ExecutesList w program (.init xs) xs.reverse steps := by
  let a : Data 13 := .init xs
  let u := (((a.set (userReg one) 1).set (userReg lo) 1).set (userReg hi) xs.length).set
    (userReg rval) (xs.length + 1)
  let o := userReg one
  let l := userReg lo
  let h := userReg hi
  let endAddr := userReg rval
  have init : Exec w (ram[ o ← #1; l ← o; h ← *h; endAddr ← h + o ] : Code .standard 13) a u 4 := by
    wram_exec [a, u, o, l, h, endAddr, Data.init, hroom]
  have hbase : u.regs (userReg rval) = xs.length + 1 := by simp [u]
  have ha : (u.comap userReg).regs lo = 1 := by simp +decide [u, Data.comap]
  have hb : (u.comap userReg).regs hi = xs.length := by simp +decide [u, Data.comap]
  have ho : (u.comap userReg).regs one = 1 := by simp +decide [u, Data.comap]
  obtain ⟨y, t, he, cost, rev⟩ := eval (w := w) (base := u.regs (userReg rval))
    (u.comap userReg) ha hb ho (by lia) hfit.1
  have hone : Fits w 1 := hroom.of_le (by lia)
  obtain ⟨z, ⟨m, hm, run⟩, ready⟩ := he.execWithin rval hone
    (show Fits w body.blocks.length from hone) (by simpa [hbase] using hroom)
  have output : outputList z.mem (z.regs (zeroReg (r := 5))) = xs.reverse := by
    rw [ready.zero_eq, outputList_eq_iff]
    constructor
    · rw [ready.mem 0 (by lia), rev]
      simp [u, Data.comap, a]
    · intro i
      have idx : i.val < xs.length := by simpa using i.isLt
      change z.mem (0 + 1 + i.val) = xs.reverse[i.val]
      rw [ready.mem _ (by lia), rev]
      rw [ite_eq_left (by constructor <;> lia)]
      change (Data.init xs : Data 13).mem (1 + (xs.length - (0 + 1 + i.val))) = xs.reverse[i.val]
      rw [Nat.add_comm 1, Data.init_mem_succ, List.getElem_reverse, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by lia), Option.getD_some]
      congr 1
      lia
  refine ⟨4 + m + 1, ?_, ?_⟩
  · change m ≤ 13 * t + 10 at hm
    lia
  · rw [← output]
    apply (init.seq run).executesList
    rw [output, ready.zero_eq, List.length_reverse, Nat.zero_add]
    exact hfit.1

end Cslib.Algorithms.WordRAM.RecursiveReverse
