/-
Copyright (c) 2026 Samuel Schlesinger, Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Edward Lockhart
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/Digraph/Finite.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Finite incoming neighborhoods and in-degrees in digraphs

Decidable finite incoming neighborhoods `Digraph.inNeighbors` and in-degrees `Digraph.inDegree`
for finite directed graphs `G : Digraph V` equipped with `[Fintype V]` and `[DecidableRel G.Adj]`.

## Main definitions

* `Digraph.inNeighbors`: finite set `{u | G.Adj u v}` of incoming neighbors of a vertex `v`.
* `Digraph.inDegree`: number of incoming neighbors of a vertex `v`.
-/

public section

namespace Digraph

variable {V : Type*} [Fintype V]

/-- Incoming neighbors `{u | G.Adj u v}` of vertex `v` in a finite digraph `G`. -/
def inNeighbors (G : Digraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (G.Adj · v)

@[simp]
theorem mem_inNeighbors {G : Digraph V} [DecidableRel G.Adj] {u v : V} :
    u ∈ G.inNeighbors v ↔ G.Adj u v := by
  simp [inNeighbors]

/-- The in-degree `(G.inNeighbors v).card` of vertex `v` in a finite digraph `G`. -/
def inDegree (G : Digraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (G.inNeighbors v).card

@[simp]
theorem card_inNeighbors (G : Digraph V) [DecidableRel G.Adj] (v : V) :
    (G.inNeighbors v).card = G.inDegree v := by
  rfl

end Digraph
