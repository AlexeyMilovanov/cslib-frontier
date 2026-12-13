/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordWords
public import CslibFrontier.Computability.WordRAM.Structured

/-!
# Native test for a coefficient record

The Section 16 evaluator tests one record against the pending gate and degree. A leaf
uses its input index and zero padding. A split supplies the degree, cut and ordered children.
The fixed RAM program uses only comparisons and a single verdict write.

## Main definitions

* `recordCode` reads a record preloaded as specified by `recordInput`.

## Main results

* `recordCode_exec` checks one record, without charging for loading or traversal.

## References

* [OpenAI2026HamiltonianPermanent], Section 16, `build/parse.tex` lines 96–103.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords

open Cslib.WordRAM

private def check {r : ℕ} (out : Fin r) (cs : List (Cond r)) : Code .exact r :=
  match cs with
  | [] => .op (.const out 1)
  | c :: tail => .branch c (check out tail) (.op (.const out 0))

private theorem check_exec {r w : ℕ} (out : Fin r) (cs : List (Cond r)) (x : Data r)
    (hw : Fits w 1) : ExecWithin w (check out cs) x
      (x.set out (if ∀ c ∈ cs, c.Holds x then 1 else 0)) (cs.length + 2) := by
  induction cs with
  | nil =>
    simp only [check, List.not_mem_nil, false_implies, implies_true, ↓reduceIte]
    exact (ExecWithin.const hw).mono (by simp)
  | cons c cs ih =>
    by_cases h : c.Holds x
    · simp only [check, List.forall_mem_cons, h, true_and]
      exact ExecWithin.branch_pos h ih
    · simp only [check, List.forall_mem_cons, h, false_and, ↓reduceIte]
      exact (ExecWithin.branch_neg (pos := check out cs) h
        (ExecWithin.const (fits_zero w))).mono (by simp)

private def leafTests : List (Cond 14) :=
  [.eq 1 12, .lt 1 7, .lt 2 6, .eq 3 9, .eq 4 9, .eq 5 9, .eq 11 10]

private def splitTests : List (Cond 14) :=
  [.eq 0 10, .eq 1 12, .lt 1 7, .eq 2 11, .lt 2 8, .lt 3 8, .lt 4 7, .lt 5 7, .lt 9 3, .lt 3 2]

/-- A single verification of a six-word record against the pending degree and gate. -/
def recordCode : Code .exact 14 :=
  .branch (.eq 0 9) (check 13 leafTests) (check 13 splitTests)

/-- The first six registers hold the record. The next three bound input, slot and degree
indices, followed by zero, one, the pending degree and gate, and the verdict register. -/
@[expose] def recordInput (z : Fin 6 → ℕ) (m s n d g : ℕ) (mem : ℕ → ℕ) : Data 14 :=
  ⟨![z 0, z 1, z 2, z 3, z 4, z 5, m, s + 1, n + 1, 0, 1, d, g, 0], mem⟩

/-- The fixed record test implements the preorder scanner's exact one-record verdict in
at most fourteen ticks. Every word outside its output register is preserved. -/
theorem recordCode_exec {m s n w : ℕ} (d : ℕ) (g : Fin (s + 1)) (z : Fin 6 → ℕ)
    (mem : ℕ → ℕ) (hw : Fits w 1) :
    let x := recordInput z m s n d g mem
    let verdict := ((decode m s n z).bind (fun a => scan [⟨d, g⟩] [a])).isSome
    ExecWithin w recordCode x (x.set 13 verdict.toNat) 14 := by
  let x := recordInput z m s n d g mem
  by_cases h : z 0 = 0
  case' pos =>
    have ht : (Cond.eq (r := 14) 0 9).Holds x := h
    refine (ExecWithin.branch_pos (neg := check 13 splitTests) ht ?_).mono
      (by decide : leafTests.length + 2 + 1 ≤ 14)
    convert check_exec 13 leafTests x hw using 2
    unfold leafTests
  case' neg =>
    have ht : ¬(Cond.eq (r := 14) 0 9).Holds x := h
    refine (ExecWithin.branch_neg (pos := check 13 leafTests) ht ?_).mono
      (by decide : splitTests.length + 2 + 2 ≤ 14)
    convert check_exec 13 splitTests x hw using 2
    unfold splitTests
  all_goals
    simp only [decode, Fin.isValue, Order.lt_add_one_iff, h, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false, Cond.Holds, recordInput, forall_eq_or_imp, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val, forall_eq, x]
    split_ifs <;> simp_all [scan, Fin.ext_iff] <;> grind

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords
