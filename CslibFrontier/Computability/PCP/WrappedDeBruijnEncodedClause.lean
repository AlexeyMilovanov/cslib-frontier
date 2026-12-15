/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.WrappedDeBruijnCNF

/-!
# Encoded clauses on the wrapped de Bruijn graph

A compiled clause stores its anchor word as a bit list, its layer in unary, and its polarity
as a three-entry table. The clause compiler and affine verifier use the same record.

## Main definitions

* `Cslib.PCP.WrappedDeBruijnEncodedClause` stores the anchor and polarity.
* `Cslib.PCP.wrappedDeBruijnEncodedClauseOf` serializes the anchor of a typed clause.
-/

public section

namespace Cslib.PCP

open Turing.MultiTapeTM

/-- A successor-triple clause in the form the compiled callback reads.

The encoding is the framed tuple of the fields in this order. `anchorWord` is an unframed bit
list (`encBits`), least-significant bit first; its length is `width + 1`, one more than the
word width, and that length is not stored separately. `anchorLayer` is unary (`encUnary`).
`polarity` is indexed by `Fin 3` via `encPi encBool`. -/
structure WrappedDeBruijnEncodedClause where
  /-- Anchor bits, least-significant bit first. -/
  anchorWord : List Bool
  /-- Anchor layer, in unary. -/
  anchorLayer : ℕ
  /-- Satisfying color of slots 0, 1, and 2. -/
  polarity : Fin 3 → Bool

namespace WrappedDeBruijnEncodedClause

noncomputable section

/-- Delimit the unframed anchor bits, the unary layer, and the polarity table, in that order.
The anchor bits are `encBits`. The layer is `encUnary`. The polarity table is indexed by
`Fin 3` via `encPi encBool`. -/
enc_structure enc : WrappedDeBruijnEncodedClause where
  anchorWord : encBits, anchorLayer : encUnary, polarity : (encPi (Index := Fin 3) encBool)

end

end WrappedDeBruijnEncodedClause

/-- The encoded clause of a typed successor triple. The word is `k + 1` bits and the layer is
the vertex layer of a graph with `m + 1` layers. -/
@[expose]
def wrappedDeBruijnEncodedClauseOf {k m : ℕ} (cl : WrappedDeBruijnClause k m) :
    WrappedDeBruijnEncodedClause where
  anchorWord := List.ofFn fun j => BitString.bitEquiv (cl.anchor.word j)
  anchorLayer := cl.anchor.layer.val
  polarity := cl.polarity

/-- The anchor bits are the vertex word, least-significant bit first. -/
theorem wrappedDeBruijnEncodedClauseOf_anchorWord {k m : ℕ}
    (cl : WrappedDeBruijnClause k m) :
    (wrappedDeBruijnEncodedClauseOf cl).anchorWord =
      List.ofFn fun j => BitString.bitEquiv (cl.anchor.word j) := rfl

/-- The anchor layer is the vertex layer. -/
@[simp] theorem wrappedDeBruijnEncodedClauseOf_anchorLayer {k m : ℕ}
    (cl : WrappedDeBruijnClause k m) :
    (wrappedDeBruijnEncodedClauseOf cl).anchorLayer = cl.anchor.layer.val := rfl

/-- The polarity is copied unchanged. -/
@[simp] theorem wrappedDeBruijnEncodedClauseOf_polarity {k m : ℕ}
    (cl : WrappedDeBruijnClause k m) :
    (wrappedDeBruijnEncodedClauseOf cl).polarity = cl.polarity := rfl

/-- The anchor word of a typed clause has length `k + 1`, one more than the word width `k`. -/
@[simp] theorem length_wrappedDeBruijnEncodedClauseOf {k m : ℕ}
    (cl : WrappedDeBruijnClause k m) :
    (wrappedDeBruijnEncodedClauseOf cl).anchorWord.length = k + 1 := by
  rw [wrappedDeBruijnEncodedClauseOf_anchorWord, List.length_ofFn]

end Cslib.PCP
