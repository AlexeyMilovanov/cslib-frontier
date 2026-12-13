/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.CommunityDetection.PolyTime
import Mathlib.Tactic.NormNum
meta import CslibFrontier.Algorithms.CommunityDetection.Program

/-!
# Clients of the native community-recovery program

The execution cases recover two communities from two disjoint edges on four vertices and check
the zero-dimensional empty-input path. The small execution case runs the complete matrix
construction, power search, sign rounding, and cleanup.

The ordinary-import clients check unconditional native efficiency and instantiate the full
native recovery theorem `exists_recoverInput_ppt_tendsto_failure` at nondegenerate probabilities
under uniform hidden labels.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CommunityDetectionProgram

open Cslib Cslib.Algorithms.CommunityDetection Cslib.Probability
open Cslib.Probability.StochasticBlockModel Filter Turing.MultiTapeTM
open scoped unitInterval Topology

private def twoEdges : DenseGraphInput where
  vertexCount := 4
  adjacencyBits := [false, true, false, false, true, false, false, false,
    false, false, false, true, false, false, true, false]

example (params : PowerParameters) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool => recoverInput params ⟨x.1, x.2⟩)
      (encProd encUnary encBits) (encList encBool) := by
  apply (computableInPolyTime_recoverInput params).comp
  fun_prop

open scoped Classical in
example : ∃ params : PowerParameters,
    IsPPTOn encDenseGraphInput (encList encBool) (fun x => pure (recoverInput params x)) ∧
    Tendsto (fun n => (searchProblem ⟨3 / 4, by constructor <;> norm_num⟩
        ⟨1 / 4, by constructor <;> norm_num⟩
        (PMF.pi fun _ => PMF.coin ⟨1 / 2, by constructor <;> norm_num⟩)).experiment
      (fun G => PMF.pure (fun i : Fin n =>
        (recoverInput params (DenseGraphInput.ofGraph G)).getD i.val false)) false)
      atTop (𝓝 0) := by
  obtain ⟨params, hprogram, hsuccess⟩ := exists_recoverInput_ppt_tendsto_failure
    ⟨3 / 4, by constructor <;> norm_num⟩ ⟨1 / 4, by constructor <;> norm_num⟩ (by norm_num)
  exact ⟨params, hprogram, hsuccess _⟩

set_option linter.hashCommand false

#guard recoverInput ⟨4, 8⟩ twoEdges == [false, false, true, true]

#guard recoverInput ⟨4, 8⟩ ⟨0, [true, false, true]⟩ == []

end CslibFrontierTests.CommunityDetectionProgram
