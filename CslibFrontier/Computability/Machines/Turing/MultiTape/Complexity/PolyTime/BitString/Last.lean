/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import Cslib.Computability.Encoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative

/-!
# Polynomial-time last-bit lookup

`Turing.MultiTapeTM.ComputableInPolyTime.bitsGetLastD` uses the streaming last-bit
primitive and returns the supplied default on an empty raw bit list.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Read the last bit of a raw bit list, using `fallback` when the list is empty. -/
@[fun_prop]
theorem bitsGetLastD (fallback : Bool) :
    ComputableInPolyTime (List.getLastD · fallback) encBits encBool :=
  (ComputableInDegree.bitsGetLast?.computableInPolyTime.optionGetDWithInput
    (const fallback)).of_enc_eq fun _ => by simp [List.getLastD_eq_getLast?]

end Turing.MultiTapeTM.ComputableInPolyTime
