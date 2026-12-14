/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.ZModTwo

/-!
# Little-endian indexing of words over `ZMod 2`

`Cslib.BitString.zmodEquivFin` indexes field-valued words by reading their bits
with `Cslib.BitString.equivFin`. Coordinate zero is the least significant bit.
-/

public section

namespace Cslib.BitString

/-- Index a word over `ZMod 2` by the number represented by its little-endian bits. -/
abbrev zmodEquivFin (n : ℕ) : (Fin n → ZMod 2) ≃ Fin (2 ^ n) :=
  (Equiv.piCongrRight fun _ : Fin n => bitEquiv.toEquiv).trans (equivFin n)

end Cslib.BitString
