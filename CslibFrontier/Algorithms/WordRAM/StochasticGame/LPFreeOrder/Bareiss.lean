/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Bareiss.Elim
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Phase2Attractor
import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Bareiss.ActiveReach
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Ring

/-!
# LP-Free SSG Phase 3: Active Reachability and No-Pivot Sign-Magnitude Bareiss

Realizes Phase 3 (`runActiveReachAndBareiss`) of the LP-free permutation-order Simple Stochastic
Game solver over `Cslib.WordRAM.Basis.exact`: builds the sign-magnitude matrix `[2I - A | b]` for
the current random-vertex permutation, computes active reachability via `r` relaxation passes,
zeros inactive rows/columns, and executes `r` columns of no-pivot fraction-free Bareiss
elimination in `O((r + 1) ^ 3)` Word-RAM operations.

## Main definitions and results

* `runActiveReachAndBareiss`, `RunBareissSafe`, `BareissResultIntact`,
  `BareissResultIntact.of_modifies`.
* `realizes_runActiveReachAndBareiss`: `Basis.exact` realization certificate with zero local work.
* `runActiveReachAndBareiss_spec`: functional correctness against `permBareissState` and
  `28 * (r + 1) ^ 3` memory-cost bound.

## Implementation notes

* Phase 3 is decomposed into three cohesive submodules under `LPFreeOrder/Bareiss/`:
  `Bareiss.MatrixInit` (shared sign-magnitude invariant `IsCanonSM` / `MatCanonSM` and Stage 1
  matrix initialization `buildMatProg`), `Bareiss.ActiveReach` (Stages 2–3 active reachability
  relaxation and inactive-entry zeroing `activeReachAndZeroProg`), and `Bareiss.Elim` (Stage 4
  no-pivot sign-magnitude Bareiss elimination `bareissElimProg` and the `BareissResultIntact`
  postcondition re-exported here).
* `Bareiss.ActiveReach` is imported privately because `runActiveReachAndBareiss` and
  `RunBareissSafe` are opaque; `Bareiss.Elim` (which publicly imports `Bareiss.MatrixInit`) and
  `Phase2Attractor` provide the public API surface.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

attribute [local wram_arith] ssgScratch memEnd metaBase nextMagBase nextSignBase matMagBase
  matSignBase escBase reachBase queueBase degBase stratBase rankBase permBase revEdgeBase
  revCurBase revOffBase randBase inEnd avgRAddr avgLAddr edgeAddr offAddr vtypeAddr

/-- Phase 3 Word-RAM subroutine: builds `[2I - A | b]`, propagates active reachability,
zeros inactive rows/columns, and runs `r` columns of no-pivot sign-magnitude Bareiss elimination,
returning the final positive pivot determinant. -/
def runActiveReachAndBareiss (p : SSGParams) : Memory.Prog ℕ := do
  let _ ← buildMatProg p
  let _ ← activeReachAndZeroProg p
  bareissElimProg p

private structure RunBareissSafeRep (w : ℕ) (p : SSGParams) (s : Memory.State) : Prop where
  build_safe : BuildMatSafe w p s
  reach_zero_safe :
    ActiveReachAndZeroSafe w p ((Memory.spec 0).clientState s (buildMatProg p))
  elim_safe :
    let s1 := (Memory.spec 0).clientState s (buildMatProg p)
    BareissElimSafe w p ((Memory.spec 0).clientState s1 (activeReachAndZeroProg p))

/-- Safety precondition for `runActiveReachAndBareiss`. -/
def RunBareissSafe (w : ℕ) (p : SSGParams) (s : Memory.State) : Prop :=
  RunBareissSafeRep w p s

/-- `Basis.exact` realization certificate for `runActiveReachAndBareiss`. -/
theorem realizes_runActiveReachAndBareiss :
    Realizes .exact runActiveReachAndBareiss WordEncoding.encode WordEncoding.encode
      RunBareissSafe (fun _ _ => 0) := by
  unfold runActiveReachAndBareiss
  realize [realizes_buildMatProg, realizes_activeReachAndZeroProg, realizes_bareissElimProg]
  all_goals
    obtain ⟨hbuild, hreach, helim⟩ := h
    first
    | exact hbuild
    | exact hreach
    | exact helim

/-- Functional and `O((r + 1) ^ 3)` cost specification for `runActiveReachAndBareiss`. -/
theorem runActiveReachAndBareiss_spec {inst : SSGInstance} {w : ℕ} {l : List ℕ}
    {s₀ : Memory.State} (hin : InputIntact inst s₀) (hrand : RandListIntact inst s₀)
    (hperm : PermIntact inst l s₀) (hbase : ssgBaseSafe w (pInst inst) s₀)
    (hattr : AttrResultIntact inst (permOfList hperm.1) s₀) :
    RunBareissSafe w (pInst inst) s₀ ∧
      Memory.FramedTriple w s₀ (runActiveReachAndBareiss (pInst inst))
        (28 * (inst.game.r + 1) ^ 3)
        (Set.Ico (reachBase (pInst inst)) (metaBase (pInst inst)))
        fun det t => BareissResultIntact inst (permOfList hperm.1) det t := by
  set p := pInst inst
  have hBuild := buildMatProg_spec hin hrand hperm hbase hattr
  obtain ⟨_, s1, _, hs1_st, hft_b, hs1_mod, hs1_mat, hs1_reach⟩ := hBuild.2.exists_eq
  have hs1_base := ssgBaseSafe_of_modifies hbase hs1_mod
  have hReachZero := activeReachAndZeroProg_spec hs1_base hs1_mat hs1_reach
  obtain ⟨_, s2, _, hs2_st, hft_rz, hs2_mod, hs2_mat⟩ := hReachZero.2.exists_eq
  have hs2_base := ssgBaseSafe_of_modifies hs1_base hs2_mod
  have hBareiss := bareissElimProg_spec hs2_base hs2_mat
  obtain ⟨det, t_fin, _, _, hft_ba, -, hba_post⟩ := hBareiss.2.exists_eq
  refine ⟨?_, ?_⟩
  · refine ⟨hBuild.1, ?_, ?_⟩
    · rw [hs1_st]
      exact hReachZero.1
    · dsimp only
      rw [hs1_st, hs2_st]
      exact hBareiss.1
  · unfold runActiveReachAndBareiss
    framed_triple
    dsimp only [p]
    ring_nf
    omega

end Cslib.Algorithms.WordRAM.StochasticGame
