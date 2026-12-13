/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.StateComplexity

/-! # Collected results: state complexity of regular languages and Boolean operations -/

register_result "state-complexity-boolean-operations" where
  title := "State complexity: minimal-DFA characterization and tight mn bounds for ∩ and ∪"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "§5.1 (definition of state complexity and the listed tight bounds mn for \
        L1 ∩ L2 and L1 ∪ L2; the chapter states these bounds without proof)",
      locator := "Vol. 1, Ch. 2, §5.1, pp. 96–97" }
  ]
  theorems := [
    Language.stateComplexity_eq_iInf,
    Language.stateComplexity_inf_le,
    Language.stateComplexity_sup_le,
    Language.exists_stateComplexity_inf_eq_mul,
    Language.exists_stateComplexity_sup_eq_mul
  ]
  corollaries := [
    Language.stateComplexity_lt_top_iff,
    Language.stateComplexity_compl,
    Language.stateComplexity_accepts_le_card
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by reviewer-codex-edemaine at \
    b591ccc1, which read Yu1997 §5.1 (printed pp. 96–97) directly, opened DFA, accepts, \
    leftQuotient and toDFA together with the Lean statements, and found that they match the \
    chapter's definition and its listed mn bounds for intersection and union: \
    https://github.com/cslib-community/cslib-frontier/pull/16543#issuecomment-7671073923."
  scope := "Defines the state complexity of a language as the number of its distinct left \
    quotients, valued in ℕ∞ (⊤ exactly for nonregular languages), and proves it equals the \
    infimum of state counts of complete Mathlib DFAs accepting the language, attained by \
    Language.toDFA; this matches Yu's definition (minimal number of states of a complete DFA). \
    The intersection and union bounds hold for arbitrary languages with no regularity \
    hypothesis. Tightness is proved for all m, n ≥ 1 over any alphabet with two distinct \
    letters, which is the worst-case formulation used in the chapter (operands of state \
    complexity exactly m and n). The chapter only lists these two bounds; the witnesses (count \
    of a divisible by m, count of b divisible by n, and their complements for union) are ours."
