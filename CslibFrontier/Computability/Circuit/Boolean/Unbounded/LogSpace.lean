/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Generating input negations in logarithmic space

Both the DNF and acceptance circuit constructions start with a negation of each input wire.

## Main results

* `computableInLogSpace_inputNegations` produces this first layer in input order.
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInLogSpace

/-- Given the number of inputs in unary, write one negation gate per input with its
wire index in binary. -/
theorem computableInLogSpace_inputNegations :
    ComputableInLogSpace (fun n => List.ofFn fun i : Fin n => (Op.not, [i.val]))
      encUnary (encList (Circuit.encGate encOp)) := by
  apply (map_range ComputableInLogSpace.id (pair (const Op.not)
    (listSingleton.comp' (unaryToBinary (snd encUnary encUnary))))).congr_fun
  intro n
  rw [List.map_range_eq_ofFn]

end Cslib.Circuits.Boolean.Unbounded
