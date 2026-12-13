/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.Unification.Hardness

/-!
# Collected results: logspace P-hardness of first-order unifiability
-/

register_result "explicit-finite-unification-logspace-p-hard" where
  title := "Explicit finite first-order unifiability is P-hard under logspace reductions"
  topic := "structural complexity"
  sources := [
    { paper := DworkKanellakisMitchell1984, theorem := "Theorem 2, hardness argument",
      locator := "Section 4, printed p. 45 (PDF p. 11)" }
  ]
  theorems := [Cslib.Complexity.Unification.logSpaceHard]
  corollaries := [
    Cslib.Complexity.Unification.mcvToUnification_mem_unifiable_iff,
    Cslib.Complexity.Unification.computableInLogSpace_mcvToUnification,
    Cslib.Complexity.Unification.logSpaceReducible_compl_monotoneCircuitValue
  ]
  scope := "Logspace many-one P-hardness of unifiability for explicit pairs of finite terms over \
    one binary constructor and two constants. Each prefix symbol is a framed binary number. \
    The reduction adapts the argument from false monotone circuit value."
  review := .recorded
  reviewNote := "The source states P-completeness for finite and unrestricted unification on \
    simple DAGs. This entry records the lower bound for explicit finite terms. \
    The remaining cases and membership in P are tracked in #16337."
