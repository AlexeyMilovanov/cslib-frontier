/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Online.PrimalDualCoveringAndSetCover.FractionalCovering
public import CslibFrontier.Algorithms.Online.PrimalDualCoveringAndSetCover.FractionalLowerBound
public import CslibFrontier.Algorithms.Online.PrimalDualCoveringAndSetCover.RandomizedSetCover
public import CslibFrontier.Algorithms.Online.PrimalDualCoveringAndSetCover.TreeCubeLowerBound

/-!
# Online Primal–Dual Fractional Covering and Online Set Cover Pincers

Umbrella module re-exporting two foundational online optimization frameworks in namespace
`Cslib.Algorithms.Online.PrimalDualCovering`:

1. **Online primal–dual fractional covering (`[BuchbinderNaor2009]`):**
   * `CslibFrontier.Algorithms.Online.PrimalDualCoveringAndSetCover.FractionalCovering`: covering
     LP duality (`primalCost`, `dualObj`, `IsPrimalFeasible`, `IsDualFeasible`,
     `dualObj_le_primalCost`), deterministic monotone online fractional covering (`ValidRow`,
     `validRow_indicator`, `bnUpdate`, `bnSolve`, `bnSolve_nil`, `bnSolve_append_singleton`,
     `bnSolve_mono_append`, `bnSolve_feasible_and_dual_bound`, `bnSolve_primalCost_le`), and the
     `aMin`-free truncated covering compiler (`bnSolveTruncated`, `bnSolveTruncated_primalCost_le`).
   * `CslibFrontier.Algorithms.Online.PrimalDualCoveringAndSetCover.FractionalLowerBound`:
     deterministic monotone online fractional covering interface (`OnlineFractionalSolver`) and
     matching exact `harmonic d` lower bound (`exists_fractional_harmonic_witness`).

2. **Online set cover pincer (`[AlonAwerbuchAzarBuchbinderNaor2009]`):**
   * `CslibFrontier.Algorithms.Online.PrimalDualCoveringAndSetCover.RandomizedSetCover`: online
     *randomized* integral set cover via `r` independent telescoping-coin rounding streams driven
     by `bnUpdate` (`integralCost`, `onlineSetCoverRound`, `onlineSetCoverRound_spec`,
     `onlineSetCoverRound_log_mul_log`). Note: `[AlonAwerbuchAzarBuchbinderNaor2009]` further
     derandomizes threshold rounding to obtain a deterministic `O(log m · log n)` algorithm; this
     development formalizes the online randomized rounding step rather than the derandomization.
   * `CslibFrontier.Algorithms.Online.PrimalDualCoveringAndSetCover.TreeCubeLowerBound`:
     deterministic online set cover interface (`IsDetOnlineSetCover`) and the tree–hypercube hard
     family (`TreeCubeElem`, `TreeCubeSet`, `treeCubeCovers`, `card_treeCube`,
     `exists_treeCube_lower_bound`, `exists_binaryTree_setCover_lower_bound`,
     `log_mul_log_le_treeCube_alg`).

## Implementation notes

* This file is a pure re-export facade with `public import` of the four submodules above so
  downstream callers importing `CslibFrontier.Algorithms.Online.PrimalDualCoveringAndSetCover`
  observe the full `Cslib.Algorithms.Online.PrimalDualCovering` API unchanged.

## References

* [N. Alon, B. Awerbuch, Y. Azar, N. Buchbinder, and J. Naor, *The Online Set Cover
  Problem*][AlonAwerbuchAzarBuchbinderNaor2009]
* [N. Buchbinder and J. Naor, *Online Primal-Dual Algorithms for Covering and
  Packing*][BuchbinderNaor2009]
-/
