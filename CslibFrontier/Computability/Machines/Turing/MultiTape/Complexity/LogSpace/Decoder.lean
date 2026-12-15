/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Logspace decoding of pairs and framed lists

A `Decoder` certifies polynomial time. These lemmas give the stronger logspace
guarantee for the pair and list combinators when it holds for the components.

## Main results

* `Decoder.pair_logSpace` splits the first frame from the remaining word.
* `Decoder.list_logSpace` streams the decoded elements of a framed list.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInLogSpace

variable {α β : Type} {e : α ↪ List Bool} {e' : β ↪ List Bool}

/-- Decode the two parts of a pair independently. -/
theorem Decoder.pair_logSpace {D : Decoder e} {D' : Decoder e'}
    (h : ComputableInLogSpace D.decode encBits e)
    (h' : ComputableInLogSpace D'.decode encBits e') :
    ComputableInLogSpace (D.pair D').decode encBits (encProd e e') :=
  (h.comp' ComputableInLogSpace.undelimit).pair (h'.comp' (of_dropDelimited fun _ => rfl))

/-- Decode successive frames, recomputing each requested field from the input word. -/
theorem Decoder.list_logSpace {D : Decoder e} (h : ComputableInLogSpace D.decode encBits e) :
    ComputableInLogSpace D.list.decode encBits (encList e) := by
  have split : ComputableInLogSpace frames encBits (encList encBits) :=
    framesT.computableInLogSpace fun w => (framesT_run w).symm
  exact split.mapWithInput (f := fun _ => D.decode) (h.comp' (snd encBits encBits))

end Turing.MultiTapeTM
