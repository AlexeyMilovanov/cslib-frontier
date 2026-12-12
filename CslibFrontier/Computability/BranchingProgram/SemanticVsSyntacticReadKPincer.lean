/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.SemanticReadK
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.PermMatrixUpper
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.PermMatrixLower
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.MatchingIPGraph
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.MatchingIPUpper
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.BalancedRectangleCover
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.MatchingCrossEdges
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.MatchingIPLower
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.HamPathIPUpper
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.HamPathIPLower

/-!
# Semantic vs. syntactic read-`k` branching programs: read-`1` collapse and all-`k` explosion

Umbrella module re-exporting the deterministic and nondeterministic semantic-vs.-syntactic
read-`k` pincer:

1. **Exact deterministic `k = 1` collapse vs. `k = 2` break** (after I. Wegener, *Branching Programs
   and Binary Decision Diagrams*, SIAM 2000): computable `BranchingProgram.queryTrace` and
   `Decidable` all-input `BranchingProgram.IsSemanticReadK k`, proving the unconditional equivalence
   `P.IsSemanticReadK 1 ↔ P.IsReadK 1` over arbitrary `ι, α`, contrasted with a concrete `5`-node
   counterexample at `k = 2`.
2. **Pure-`ℕ` permutation-matrix (`isPermMatrix n`) read-`1` vs. read-`2` separation** (after
   M. Krause, C. Meinel, and S. Waack, *Theor. Comput. Sci.* 1991; S. Jukna, 1988): linear-size
   (`≤ 4 * n ^ 2 + 2`) oblivious syntactic `IsReadK 2` deterministic `BP` vs.
   `9 ^ (n / 12) ≤ 8 ^ (n / 12) * P.wireCount` (`2 ^ (n / 72) ≤ P.wireCount`, `∀ n ≥ 16`) for every
   syntactic read-`1` `NBP` computing `isPermMatrix n` and every all-input semantic read-`1`
   deterministic `BP` computing `isPermMatrix n` or `!isPermMatrix n`.
3. **All-`k` exponential separation (`matchingIP m` and `hamPathIP m`)** (after A. Borodin,
   A. Razborov, and R. Smolensky, *Comput. Complexity* 1993; S. Jukna, *RAIRO Theor. Inform. Appl.*
   1995; P. Savický and S. Žák, *Theor. Comput. Sci.* 2000): a single `k`-independent Boolean
   function `matchingIP m` computable in linear size `≤ 12 * m * (2 * m - 1) + 2` and linear time
   `≤ 4 * m ^ 2` by an all-input deterministic `IsSemanticReadK 2` program, yet forcing
   `2 ^ (m / (2176 * 4 ^ k) - 1) ≤ (P.wireCount + 1) ^ (4 * k ^ 2)` on every syntactic `IsReadK k`
   `NBP` computing `matchingIP m` or `!matchingIP m` for all `k ≥ 1`, alongside the analogous
   `NBP.IsSemanticReadK 1` (`≤ 96 * m ^ 4 + 7`) vs. all-`k` syntactic `IsReadK k` `NBP ∪ coNBP`
   separation for `hamPathIP m`.

## Submodules

* `SemanticReadK`: computable `queryTrace`, `Decidable` `IsSemanticReadK`, deterministic `k = 1`
  collapse, `k = 2` counterexample, and `NBP.IsSemanticReadK` compilation lifts.
* `PermMatrixUpper`: `isPermMatrix n`, `pmCell`, and the linear-size oblivious syntactic read-`2`
  deterministic branching program `exists_oblivious_readTwo_bp_isPermMatrix`.
* `PermMatrixLower`: pure-`ℕ` permutation counting (`permCount_le_pow_mul_factorial`) and
  exponential read-`1` `NBP` / semantic read-`1` `BP` lower bounds for `isPermMatrix n`.
* `MatchingIPGraph`: `matchingEdgeIdx`, `matchingIP`, XOR-fold parity helpers, and the ranked
  edge-scanning graph `matchingGraph` with per-edge query count `≤ 2`.
* `MatchingIPUpper`: payload query bound (`≤ 1`) and evaluation proof yielding
  `exists_semanticReadTwo_bp_matchingIP`.
* `BalancedRectangleCover`: right-coordinate balanced-rectangle cover
  `NBP.exists_right_balancedRectangle_cover_of_isReadK_two_pow` for syntactic read-`k` `NBP`s.
* `MatchingCrossEdges`: probabilistic existence of a perfect matching with many crossing edges
  against every foot pair (`exists_perfectMatching_crossEdges_ge`).
* `MatchingIPLower`: Lindsey's lemma, `permIP` discrepancy cover bound, and the all-`k` exponential
  lower bounds `matchingIP_readK_nbp_coNbp_lower_bound` and
  `matchingIP_readK_nbp_coNbp_log_lower_bound`.
* `HamPathIPUpper`: `hamPathIP m` and its polynomial-size semantic read-once `NBP` upper bound
  `hamPathIP_upper_bound`.
* `HamPathIPLower`: boundary-pinned matching embedding into Hamiltonian paths and the all-`k`
  separation `hamPathIP_semanticReadOne_nbp_vs_readK_nbp`.

## Implementation notes

* This umbrella module contains only `public import`s so downstream importers retain the full public
  API while each mathematical stage compiles independently with minimal Mathlib dependencies.
-/
