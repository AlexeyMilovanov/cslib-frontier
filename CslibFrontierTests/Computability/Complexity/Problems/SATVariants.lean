/-
Copyright (c) 2026 vhalan anandarajah. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vhalan anandarajah
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.WidthThree
import CslibFrontier.Computability.Complexity.Problems.SAT.SingleTape

/-!
# Quantified Width-Three SAT and Single-Tape SAT Witnesses

Consolidated concrete `decide` tests for width-3 QSAT and single-tape SAT lower-bound checks.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.WidthThree

open Cslib.Complexity Cslib.Complexity.QuantifiedSAT.WidthThree
open Cslib.Logic.PL

example : SigmaPComplete 1 encoding (SigmaWidthThree 1) := sigmaWidthThree_complete (by decide)
example : SigmaPComplete 2 encoding (SigmaWidthThree 2) := sigmaWidthThree_complete (by decide)
example : SigmaPComplete 3 encoding (SigmaWidthThree 3) := sigmaWidthThree_complete (by decide)
example : PiPComplete 3 encoding (PiWidthThree 3) := piWidthThree_complete (by decide)
example : PiPComplete 4 encoding (PiWidthThree 4) := piWidthThree_complete (by decide)

-- These checks distinguish the signs without allowing quantifier choices to mask a reversal.
example : (prenexAt true ⟨[[0]], [[(0, true)]]⟩).matrix.eval (fun _ => true) = true := by decide
example : (prenexAt true ⟨[[0]], [[(0, false)]]⟩).matrix.eval (fun _ => true) = false := by decide
example : (prenexAt false ⟨[[0]], [[(0, true)]]⟩).matrix.eval (fun _ => true) = true := by decide
example : (prenexAt false ⟨[[0]], [[(0, false)]]⟩).matrix.eval (fun _ => true) = false := by decide

-- A unit literal is existentially satisfiable. Two opposite unit clauses are inconsistent.
example : (⟨[[0]], [[(0, true)]]⟩ : Instance) ∈ SigmaWidthThree 1 := by decide
example : (⟨[[0]], [[(0, true)], [(0, false)]]⟩ : Instance) ∉ SigmaWidthThree 1 := by decide

-- The disjunction of opposite signs is universally true. A single literal is not.
example : (⟨[[0]], [[(0, true)], [(0, false)]]⟩ : Instance) ∈ PiWidthThree 1 := by decide
example : (⟨[[0]], [[(0, true)]]⟩ : Instance) ∉ PiWidthThree 1 := by decide

-- CNF and DNF have opposite truth values on empty matrices and empty rows.
example : (⟨[[]], []⟩ : Instance) ∈ SigmaWidthThree 1 := by decide
example : (⟨[[]], [[]]⟩ : Instance) ∉ SigmaWidthThree 1 := by decide
example : (⟨[[], []], []⟩ : Instance) ∉ SigmaWidthThree 2 := by decide
example : (⟨[[], []], [[]]⟩ : Instance) ∈ SigmaWidthThree 2 := by decide

-- Out-of-range widths, an unbound variable and the wrong number of blocks are rejected.
example : (⟨[[0]], [[(0, true), (0, true), (0, true), (0, true)]]⟩ : Instance) ∉
    SigmaWidthThree 1 := by decide
example : (⟨[[0]], [[], [(0, true), (0, true), (0, true), (0, true)]]⟩ : Instance) ∉
    PiWidthThree 1 := by decide
example : (⟨[[0]], [[(1, true)]]⟩ : Instance) ∉ SigmaWidthThree 1 := by decide
example : (⟨[[], []], []⟩ : Instance) ∉ SigmaWidthThree 1 := by decide

end CslibFrontierTests.WidthThree

namespace CslibFrontierTests.SingleTape

open Cslib.Complexity Cslib.Turing

example : satEqualityFamilyLength 0 = 0 := by
  simpa only [Nat.mul_zero, zero_mul, Nat.le_zero] using satEqualityFamilyLength_le 0

example {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    (tm : SingleTapeTM Symbol) {ι : Bool → Symbol} {yes : Symbol} :
    ¬ tm.DecidesByHeadInTime ι (encCNF '' SAT) yes (fun n => n + 1) := by
  simpa only [one_mul] using
    (singleTape_sat_no_linear (tm := tm) (ι := ι) (yes := yes) (C := 1))

/-- At family width `13376 * ⌈log₂ (|Q| + 2)⌉ + 1`, the quadratic-over-logarithmic lower bound
excludes a one-step clock for any single-tape SAT decider, even if its clock is unrestricted at
all other input lengths. -/
example {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    (tm : SingleTapeTM Symbol) {ι : Bool → Symbol} {yes : Symbol} {T : ℕ → ℕ}
    (decides : tm.DecidesByHeadInTime ι (encCNF '' SAT) yes T) :
    1 < T (satEqualityFamilyLength (13376 * Nat.clog 2 (Fintype.card tm.State + 2) + 1)) := by
  let d := Nat.clog 2 (Fintype.card tm.State + 2)
  let k := 13376 * d + 1
  let N := satEqualityFamilyLength k
  have hN : k ≤ N := le_satEqualityFamilyLength k
  have bound := singleTape_sat_quadratic_log_lower decides k (by omega)
  change N ^ 2 ≤ 6688 * d * (Nat.log2 N + 1) * T N at bound
  by_contra! time
  have hlog : Nat.log2 N + 1 ≤ 2 * N := by
    have := Nat.log2_le_self N
    omega
  have hsmall : N ^ 2 ≤ 6688 * d * 2 * N := by
    calc
      _ ≤ 6688 * d * (Nat.log2 N + 1) * T N := bound
      _ ≤ 6688 * d * (2 * N) * 1 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hlog) time
      _ = 6688 * d * 2 * N := by rw [mul_one, ← mul_assoc]
  rw [pow_two] at hsmall
  have := Nat.le_of_mul_le_mul_right hsmall (by omega)
  omega

end CslibFrontierTests.SingleTape
