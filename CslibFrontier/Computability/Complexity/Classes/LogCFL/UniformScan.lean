/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan.Compile

/-!
# Uniform `CountingAuxPDA` Min-Isolation Scan (Hoza / Pavan–Vinodchandran, Reinhardt–Allender)

Umbrella module re-exporting semantic correctness and native `CountingAuxPDA` compilation of the
uniform min-isolation double-counting scan ([Hoza2026NLUL]; [PavanVinodchandran2026], building on
the non-uniform double-counting framework of [ReinhardtAllender2000]).

## Main results

* `Cslib.Complexity.LogCFL.UniformScan.exists_unambiguous_countingAuxPDA`: compiles any
  logarithmic-space, polynomial-time `AuxPDA` deciding `A` into a single native `CountingAuxPDA`
  deciding either `A` (`targetAccept = true`) or `Aᶜ` (`targetAccept = false`) unambiguously in
  logarithmic work space and a polynomial all-branches clock.

## Implementation notes

The proof is organized into six cohesive submodules under
`CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan`:

* `Defs`: `RunsTo`, bit-stack encoding helpers, fixed-input circuit shorthands, `ScanPhase.isDet`,
  `LayerCtx`, and local circuit/machine query correspondence lemmas.
* `Dfs`: push/pop bit-stack lifting, OR-child guessing, `ProofTree` decomposition equivalences,
  and continuation-passing DFS correctness (`dfs_lift`).
* `OrScan`: prefix-accumulator invariant `ScanPrefixInv` and double-counting OR-gate scan
  correctness (`scanOr_then_det`).
* `OuterLoop`: tie-check sweep, next-layer summary sweep, layer/seed loops, and end-to-end exact
  accepting-branch count (`scanMachine_haltsIn_and_countAccept`).
* `StateBound`: pushdown stack-potential invariant `dfsStackInv` and uniform polynomial-magnitude
  reachability invariant `StateBound` (`reachable_stateBound`).
* `Compile`: `CircuitParamBounds`, uniform polynomial abstract clock, `O(log n)` state-encoding
  bound, and native `CountingAuxPDA` compilation (`exists_unambiguous_countingAuxPDA`).

## References

* [W. M. Hoza, *NL = UL*, ECCC TR26-323][Hoza2026NLUL]
* [A. Pavan, N. V. Vinodchandran, *LogCFL = UAux(O(log n), poly(n))*, ECCC
  TR26-340][PavanVinodchandran2026]
* [K. Reinhardt, E. Allender, *Making Nondeterminism Unambiguous*, SIAM J. Comput. 29(4),
  Theorem 4.1][ReinhardtAllender2000]
-/
