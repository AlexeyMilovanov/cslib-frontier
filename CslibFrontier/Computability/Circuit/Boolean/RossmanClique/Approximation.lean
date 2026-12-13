/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Approximation.LayerExpect
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Approximation.State
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Approximation.ShrinkBatch
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Approximation.MultiStep

/-!
# Bottom-up constant-depth `SignedPairDNF` circuit approximation

This umbrella module re-exports the four submodules implementing the bottom-up constant-depth
circuit approximation engine for Rossman's `k`-clique lower bound [Rossman2008], assembling
`CleanDiff` and `GateStep` across `d` nested vertex-subsampling layers
`U_d ⊆ ... ⊆ U_0 = Finset.univ`:

* `Approximation.LayerExpect`: `layerExpect` and its exact unplanted, planted, and vertex-only
  marginal identities (`layerExpect_unplanted`, `layerExpect_planted`, `layerExpect_vertexOnly`).
* `Approximation.State`: width schedules (`widthAt`, `rRaw`, `rPosMax`), parameter bundle
  (`ApproxParams`, `ParamsStepOK`), approximator state transition (`ApproxState`,
  `baseApproxState`, `stepApproxState`), `Prop`-valued invariants (`StateValid`, `StepGood`,
  `AllAgree`, `AllSmall`), and deterministic single-step preservation outside bad events.
* `Approximation.ShrinkBatch`: uniform per-layer budget (`ParamsLayerBudget`), vertex-size
  threshold bounds (`half_rpow_le_sizeThresh`), shrinkage and Chebyshev tail bounds for `StepGood`,
  and `CleanBatch` failure probability bounds.
* `Approximation.MultiStep`: unified subadditive `EventMeasure` DNF bounds, combined error
  predicates (`BadUnplanted`, `BadPlanted`), and `d`-layer inductive error accumulation
  (`multiStep_unplanted_le`, `multiStep_planted_le`).

## Implementation notes

Downstream modules such as `LowerBound.lean` import this umbrella module to access the full
approximation API, while internal proofs depend only on the minimal submodule they need.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/
