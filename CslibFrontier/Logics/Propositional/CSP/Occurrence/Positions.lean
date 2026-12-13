/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Occurrence
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Extensionality and cyclic argument succession in occurrence positions

The two original constraint and argument indices identify an occurrence; its variable is
read from the original scope. No variable-label equality or injectivity premise is needed.
This module also defines the purely positional cyclic successor `argumentSuccessor` within
each constraint's ordered scope, without pulling in incidence graphs or rotation systems.

## Main definitions

* `Cslib.Complexity.CSP.argumentSuccessor`: next argument in the same ordered scope.
-/

public section

namespace Cslib.Logic.PL.CSP.Occurrence

/-- Constraint and argument position values determine an actual dependent occurrence. -/
theorem eq_of_positions {Rel V : Type} {F : CSP Rel V} {o p : F.Occurrence}
    (hc : o.constraint.val = p.constraint.val) (ha : o.pos.val = p.pos.val) : o = p := by
  rcases o with ⟨i, j⟩
  rcases p with ⟨k, l⟩
  obtain rfl : i = k := Fin.ext hc
  exact congrArg (Occurrence.mk i) (Fin.ext ha)

end Cslib.Logic.PL.CSP.Occurrence

namespace Cslib.Complexity.CSP

open Cslib.Logic.PL

variable {Rel V : Type} {F : CSP Rel V}

/-- Next position in the same scope, with last-to-first wraparound. -/
@[expose] def argumentSuccessor (o : F.Occurrence) : F.Occurrence :=
  ⟨o.constraint, finRotate _ o.pos⟩

/-- The next argument belongs to the same constraint position. -/
@[simp] theorem argumentSuccessor_constraint (o : F.Occurrence) :
    (argumentSuccessor o).constraint = o.constraint := rfl

/-- The scope's cyclic permutation makes argument succession injective. -/
theorem argumentSuccessor_injective : Function.Injective (argumentSuccessor (F := F)) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  have hi : i = k := congrArg CSP.Occurrence.constraint h
  subst k
  exact congrArg (CSP.Occurrence.mk i)
    ((finRotate _).injective (eq_of_heq (CSP.Occurrence.mk.inj h).2))

end Cslib.Complexity.CSP
