/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Init

/-!
# Shared encodings for hitting-set generators

Common binary encodings for lists of natural-number evaluation points shared across multiple
hitting-set generators, including the unknown-order ROABP generator
(`CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/ROABPGenerator.lean`).

## Main definitions

* `Cslib.Circuits.Arithmetic.encNatPointList`: framed binary encoding of a list of
  natural-number evaluation points (`encList (encList encNat)`).
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM

/-- Binary encoding of a list of `ℕ`-valued evaluation points as a framed list (`encList`) of
framed binary-encoded (`encNat`) coordinate lists. -/
abbrev encNatPointList : List (List ℕ) ↪ List Bool :=
  encList (encList encNat)

end Cslib.Circuits.Arithmetic
