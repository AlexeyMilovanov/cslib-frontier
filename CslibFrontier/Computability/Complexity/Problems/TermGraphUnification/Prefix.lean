/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Unification.FixedSignature
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.UnaryHeader

/-!
# Locating a subterm in a binary prefix traversal

The first symbol occupies the root slot. Each pair opens two child slots, and each
symbol fills one slot. Thus a term ends when the number of symbols first exceeds
twice the number of pairs. This locates the right child from the left child's
prefix traversal without storing the tree.

## Main results

* `prefixSize_append` recovers the number of symbols of a term before any suffix.
* `prefixSize_logSpace` computes this number in unary from framed binary symbols.
-/

public section

open Turing.MultiTapeTM

namespace Cslib.Complexity.TermGraphUnification

open Unification

/-- The length of the first term, counting symbol `0` as a pair and all others as leaves.
If the term is incomplete, return one more than the input length. -/
def prefixSize (xs : List ℕ) : ℕ :=
  (List.range (xs.length + 1)).findIdx fun i => decide (2 * (xs.take i).count 0 < i)

private theorem prefix_balance (t : Term) :
    let xs := termCode symbolCode t
    xs.length = 2 * xs.count 0 + 1 ∧ ∀ i < xs.length, i ≤ 2 * (xs.take i).count 0 := by
  induction t with
  | var v => simp [termCode_var]
  | @func n f args ih =>
    cases f with
    | zero | one => simp [termCode_zero, termCode_one]
    | pair =>
      obtain ⟨hl, hleft⟩ := ih 0
      obtain ⟨hr, hright⟩ := ih 1
      simp only [termCode_pair, List.length_cons, List.length_append, List.count_cons_self,
        List.count_append]
      refine ⟨by omega, ?_⟩
      rintro (_ | i) hi
      · exact Nat.zero_le _
      rw [List.take_succ_cons, List.count_cons_self]
      by_cases h : i < (termCode symbolCode (args 0)).length
      · rw [List.take_append_of_le_length h.le]
        have := hleft i h
        omega
      · rw [List.take_append, List.take_of_length_le (Nat.le_of_not_gt h), List.count_append]
        have := hright (i - (termCode symbolCode (args 0)).length) (by omega)
        omega

/-- The first complete term ends at its own last symbol regardless of what follows. -/
theorem prefixSize_append (t : Term) (rest : List ℕ) :
    prefixSize (termCode symbolCode t ++ rest) = (termCode symbolCode t).length := by
  obtain ⟨hlen, hproper⟩ := prefix_balance t
  unfold prefixSize
  apply (List.findIdx_eq (by simp)).2
  constructor
  · rw [List.getElem_range, List.take_left, decide_eq_true_eq]
    omega
  · intro i hi
    rw [List.getElem_range, List.take_append_of_le_length hi.le, decide_eq_false_iff_not]
    exact not_lt.mpr (hproper i hi)

/-- Search for the first complete prefix in logarithmic space, testing binary symbols
for equality with zero and keeping the counts in unary. -/
theorem prefixSize_logSpace : ComputableInLogSpace prefixSize (encList encNat) encUnary := by
  have hlen : ComputableInLogSpace List.length (encList encNat) encUnary := .listLength
  have hxs := ComputableInLogSpace.fst (encList encNat) encUnary
  have hi := ComputableInLogSpace.snd (encList encNat) encUnary
  have hzero : ComputableInLogSpace (fun xs : List ℕ => xs.map fun x => decide (x = 0))
      (encList encNat) encBits := by
    apply ComputableInLogSpace.listToBits.comp'
    fun_prop
  have hcount := (ComputableInLogSpace.bitsCount true).comp' ((hzero.comp' hxs).bitsTake' hi)
  have htest := (ComputableInLogSpace.unaryMul (.const 2) hcount).unaryLt hi
  refine ((ComputableInLogSpace.bitsFindIdx id).comp'
    ((hlen.unaryAdd (.const 1)).mapToBits_range htest)).congr_fun fun xs => ?_
  simp [prefixSize, ← List.map_take, List.count_eq_countP, Function.comp_def, Bool.beq_eq_decide_eq]

end Cslib.Complexity.TermGraphUnification
