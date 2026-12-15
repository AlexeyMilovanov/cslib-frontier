/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context

/-!
# Counter programs with calls: a usability client

No library module runs a counter program with calls yet, so these programs check the interface
of `Turing.CounterProgram.WithCalls`: runs built rule by rule, and space bounds from
`Turing.CounterProgram.WithCalls.computableInSpace`.

* `firstBit`: a procedure stores a global register and calls a second one, which reads the first
  bit of the input.
* `nested`: two nested calls, each caller keeping a nonzero local register across its call and
  using it afterwards; the budget is exactly what the calls charge.
* `length`: the length of the input, by a primitive.
* A call of a procedure that the program does not have returns its first argument.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CounterProgramWithCalls

open Turing CounterProgram WithCalls MultiTapeTM

/-! ### Reading the first bit -/

/-- Procedure `0` stores `1` in global register `0` and calls procedure `1` on the argument `0`;
procedure `1` reads the input at the position in its local register `0`. -/
private def firstBit : WithCalls where
  procs := [.seq (.store 0 (.const 1)) (.call 0 1 [.const 0]), .read 0 (.reg 0)]

private theorem width_readCode (b : Option Bool) : width [readCode b] ≤ 10 := by
  rcases b with _ | _ | _ <;> decide

example : ComputableInSpace (fun w : List Bool => readCode w[0]?) encBits encNat
    fun w => 0 + 10 + 10 + 20 + Nat.log2 (encBits w).length := by
  refine firstBit.computableInSpace 0 (glob := fun _ => []) (args := fun _ => [])
    (S := fun _ => 0) (W := fun _ => 10) (G := fun _ => 10) (B := fun _ => 20)
    (ComputableInSpace.budget_const []) (ComputableInSpace.budget_const []) fun w =>
    ⟨([1], [readCode (encBits w)[0]?]), ?_, rfl⟩
  have hread : firstBit.Runs (encBits w) 10 10 (firstBit.body 1) ([1], [0]) 0
      ([1], [readCode (encBits w)[0]?]) :=
    .read ⟨by decide, by decide⟩ ⟨(by decide : width [1] ≤ 10), width_readCode _⟩
  have hcall : firstBit.Runs (encBits w) 10 10 (.call 0 1 [.const 0]) ([1], []) 20
      ([1], write [] 0 ([readCode (encBits w)[0]?].getD 0 0)) :=
    .call ⟨by decide, by decide⟩ hread ⟨(by decide : width [1] ≤ 10), width_readCode _⟩
      (by decide)
  exact .seq (.store ⟨by decide, by decide⟩ ⟨by decide, by decide⟩) hcall

/-! ### Registers kept across nested calls -/

/-- Procedure `0` keeps `5` in its local register `1` across a call of procedure `1`, which keeps
`2` in its local register `1` across a call of procedure `2`, which adds one to its argument. Each
caller adds its kept register to the value of its call, so procedure `0` returns `1 + 2 + 5`. -/
private def nested : WithCalls where
  procs :=
    [.seq (.assign 1 (.const 5)) (.seq (.call 0 1 [.const 0]) (.assign 0 (.add (.reg 0) (.reg 1)))),
      .seq (.assign 1 (.const 2)) (.seq (.call 0 2 [.reg 0]) (.assign 0 (.add (.reg 0) (.reg 1)))),
      .assign 0 (.add (.reg 0) (.const 1))]

/-- The inner call charges the width `6` of the registers `[0, 2]` of procedure `1` plus one, and
the outer call the width `8` of the registers `[0, 5]` of procedure `0` plus one plus the budget
`7` of procedure `1`: the budget `16` is exactly enough. -/
private theorem nested_returns (w : List Bool) : nested.Returns w 16 0 0 [] [] 16 8 := by
  have h₂ : nested.Runs w 16 0 (nested.body 2) ([], [0]) 0 ([], [1]) :=
    .assign ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  have h₁ : nested.Runs w 16 0 (nested.body 1) ([], [0]) 7 ([], [3, 2]) :=
    .seq (.assign ⟨by decide, by decide⟩ ⟨by decide, by decide⟩)
      (.seq (.call ⟨by decide, by decide⟩ h₂ ⟨by decide, by decide⟩ (by decide))
        (.assign ⟨by decide, by decide⟩ ⟨by decide, by decide⟩))
  exact ⟨_, .seq (.assign ⟨by decide, by decide⟩ ⟨by decide, by decide⟩)
    (.seq (.call ⟨by decide, by decide⟩ h₁ ⟨by decide, by decide⟩ (by decide))
      (.assign ⟨by decide, by decide⟩ ⟨by decide, by decide⟩)), rfl⟩

example : ComputableInSpace (fun _ : List Bool => 8) encBits encNat
    fun w => 0 + 16 + 0 + 16 + Nat.log2 (encBits w).length :=
  nested.computableInSpace 0 (glob := fun _ => []) (args := fun _ => []) (S := fun _ => 0)
    (ComputableInSpace.budget_const []) (ComputableInSpace.budget_const []) fun w =>
    nested_returns (encBits w)

/-! ### The length of the input -/

/-- The length of the input word, as a primitive. -/
private def inputLength : Prim :=
  ⟨fun x => x.2.length, ComputableInSpace.budget_inputLength (encA := encBits) (.refl _)⟩

/-- Procedure `0` stores the length of the input in its local register `0`. -/
private def length : WithCalls where
  procs := [.prim 0 0 []]
  prims := [inputLength]

example : ComputableInSpace (fun w : List Bool => w.length) encBits encNat
    fun w => 0 + width [w.length] + 0 + 0 + Nat.log2 (encBits w).length :=
  length.computableInSpace 0 (glob := fun _ => []) (args := fun _ => []) (S := fun _ => 0)
    (ComputableInSpace.budget_const []) (ComputableInSpace.budget_const []) fun w =>
    ⟨([], [w.length]), .prim ⟨le_rfl, Nat.zero_le _⟩ ⟨le_rfl, le_rfl⟩, rfl⟩

/-! ### A call of a missing procedure -/

/-- The program has no procedure `7`, so the call runs `skip` and returns its first argument. -/
example (w : List Bool) :
    (⟨[.call 0 7 [.const 3, .const 4]], []⟩ : WithCalls).Returns w 20 0 0 [] [] 1 3 :=
  ⟨_, .call ⟨by decide, by decide⟩ (.skip (n := 0) ⟨by decide, by decide⟩) ⟨by decide, by decide⟩
    (by decide), rfl⟩

end CslibFrontierTests.CounterProgramWithCalls
