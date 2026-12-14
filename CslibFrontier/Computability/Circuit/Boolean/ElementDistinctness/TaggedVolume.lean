/-
Copyright (c) 2026 OpenAI, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.RoutingNetwork
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Volume lower bound for tagged-permutation verifiers

This defines the eventual volume lower-bound property used by the transfer to
element-distinctness batches and by the dictionary lookup construction.
-/

namespace Cslib.Circuits.Boolean.ElementDistinctness

open Frontier

open scoped Classical in
/-- Single tagged-permutation verification requires a factor `w ^ σ` above the exterior
width scale `2 ^ w * w` for some `σ > 0` and every sufficiently large `w`.
The cost counts vertices, internal wires and exterior wires of exact trivalent networks. -/
@[expose] public def TaggedPermutationHard (R : Type) [CommSemiring R] : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ h : ℕ in Filter.atTop,
      ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E]
        (M : OpenBitNetwork R (RoutingBit h) V E), M.Trivalent →
        (∀ z, M.contraction z = if TaggedPermutation z then 1 else 0) →
        (2 ^ h * h : ℕ) * (h : ℝ) ^ σ ≤ M.volume

end Cslib.Circuits.Boolean.ElementDistinctness
