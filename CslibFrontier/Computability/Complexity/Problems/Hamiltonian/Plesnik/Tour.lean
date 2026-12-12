/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Rooted tours and directed routes through gadget vertices

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/GraphNormalization.lean.
-/

public section

namespace Cslib.Complexity.Plesnik.Tour

variable {V : Type}

/-- The remaining vertices of a directed walk, including its endpoint. -/
inductive Route {V : Type} (D : V → V → Prop) (stop : V) : V → List V → Prop where
  | done : Route D stop stop []
  | move {u v : V} {xs : List V} : D u v → Route D stop v xs → Route D stop u (v :: xs)

/-- A directed path from `s` to `t` that visits every vertex exactly once. -/
@[expose] def SpanningRoute {V : Type} (D : V → V → Prop) (s t : V) : Prop :=
  ∃ xs, Route D t s xs ∧ (s :: xs).Nodup ∧ ∀ v, v ∈ s :: xs

/-- One tour starting at a distinguished root, traversing the listed other
vertices and taking one final arc back to the root. -/
inductive TourSteps {V : Type} (D : V → V → Prop) (r : V) : V → List V → Prop where
  | close {v : V} : D v r → TourSteps D r v []
  | hop {v w : V} {xs : List V} : D v w → TourSteps D r w xs → TourSteps D r v (w :: xs)

/-- A directed cycle based at `root` that visits every vertex exactly once before returning. -/
@[expose] def HamiltonianCycle {V : Type} (D : V → V → Prop) (root : V) : Prop :=
  ∃ xs, TourSteps D root root xs ∧ (root :: xs).Nodup ∧ ∀ v, v ∈ root :: xs

end Cslib.Complexity.Plesnik.Tour
