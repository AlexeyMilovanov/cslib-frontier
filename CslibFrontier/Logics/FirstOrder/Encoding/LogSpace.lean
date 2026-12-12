/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
public import CslibFrontier.Logics.FirstOrder.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Reading and building encoded structures in logarithmic space

Logarithmic-space projection and constructor rules for `Cslib.Logic.encStructure`, kept separate
from `CslibFrontier.Logics.FirstOrder.Encoding` so structure-encoding clients do not pull the
logarithmic-space machine stack.

## Main results

* `Cslib.Logic.encStructure_card_logSpace`: reading `EncodedStructure.card` is logspace.
* `Cslib.Logic.encStructure_tables_logSpace`: reading `EncodedStructure.tables` is logspace.
* `Cslib.Logic.encStructure_mk_logSpace`: constructing an `EncodedStructure` is logspace.
-/

public section

namespace Cslib.Logic

open Turing.MultiTapeTM

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- Reading the cardinality of a logspace-computed encoded structure is logspace. -/
@[scoped fun_prop]
theorem encStructure_card_logSpace {g : γ → EncodedStructure}
    (hg : ComputableInLogSpace g encIn encStructure) :
    ComputableInLogSpace (fun x => (g x).card) encIn encUnary :=
  ComputableInLogSpace.fst'
    (hg.congr (g := fun x => ((g x).card, (g x).tables)) (encOut := encStructureFields)
      fun _ => rfl)

/-- Reading the relation truth tables of a logspace-computed encoded structure is logspace. -/
@[scoped fun_prop]
theorem encStructure_tables_logSpace {g : γ → EncodedStructure}
    (hg : ComputableInLogSpace g encIn encStructure) :
    ComputableInLogSpace (fun x => (g x).tables) encIn (encList encBits) :=
  ComputableInLogSpace.snd'
    (hg.congr (g := fun x => ((g x).card, (g x).tables)) (encOut := encStructureFields)
      fun _ => rfl)

/-- Constructing an encoded structure from logspace-computed cardinality and truth tables is
logspace. -/
@[scoped fun_prop]
theorem encStructure_mk_logSpace {card : γ → ℕ} {tables : γ → List (List Bool)}
    (hcard : ComputableInLogSpace card encIn encUnary)
    (htables : ComputableInLogSpace tables encIn (encList encBits)) :
    ComputableInLogSpace (fun x => EncodedStructure.mk (card x) (tables x)) encIn encStructure :=
  ComputableInLogSpace.congr (ComputableInLogSpace.pair hcard htables) fun _ => rfl

end Cslib.Logic
