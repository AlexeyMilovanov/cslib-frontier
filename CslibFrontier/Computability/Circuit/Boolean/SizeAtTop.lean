/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Synthesis
public import CslibFrontier.Computability.Languages.Slice
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Eventual circuit size

`SIZE s` (`Cslib.Circuits.Boolean.SIZE`) bounds the circuit size of a language at every input
length. Magnification statements such as [Atserias and Müller, Theorem 12][AtseriasMuller2025]
bound it only at every sufficiently large length; `SizeAtTop s` is that class.

## Main definitions

* `Cslib.Circuits.Boolean.SizeAtTop`: the languages with circuits of size at most `s n` at every
  sufficiently large length `n`.

## References

* [A. Atserias, M. Müller, *Simple general magnification of circuit lower bounds*,
  Theorem 12][AtseriasMuller2025]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

/-- The languages over `Bool` with a circuit of size at most `s n` at every sufficiently large
length `n`. -/
def SizeAtTop (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∀ᶠ n in Filter.atTop, complexity interpretation (single (L.slice n)) ≤ s n}

end Cslib.Circuits.Boolean
