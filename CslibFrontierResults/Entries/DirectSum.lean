/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.QueryComplexity.DirectSum

/-!
# Result registry entry for Jain–Klauck–Santha decision tree direct sum theorems
-/

register_result "jain-klauck-santha-decision-tree-direct-sum" where
  title := "Optimal direct-sum theorems for deterministic and randomized decision tree complexity"
  topic := "query complexity"
  sources := [
    { paper := JainKlauckSantha2010,
      theorem := "Theorem 1 (coordinate-independent lower bound), Corollary 1 \
        (exact tensor equality), and Theorem 2 (randomized direct sum)",
      locator := "arXiv:1004.0105v1, Section 3 Theorem 1 (p. 3), Corollary 1 (p. 5), \
        and Section 4 Theorem 2 (p. 5)" }
  ]
  theorems := [
    Cslib.QueryComplexity.le_relRandComplexity_tensorRel,
    Cslib.QueryComplexity.le_randomizedComplexity_tensor,
    Cslib.QueryComplexity.le_randomizedComplexityOn_tensor
  ]
  corollaries := [
    Cslib.QueryComplexity.sum_relComplexity_relProj_le,
    Cslib.QueryComplexity.relComplexity_tensorRel,
    Cslib.DecisionTree.complexity_tensor
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit by reviewer-t1-1c-shard5 on 2026-12-11 at \
    commit 6234d7e3c2 (not human review). Checked all six theorems and opened totalizeRel, \
    relProj, IsCoordIndependent, tensorRel, DecisionTree.relComplexity, relRandComplexity, \
    randomizedComplexity, and randomizedComplexityOn against JainKlauckSantha2010 \
    arXiv:1004.0105v1 (https://arxiv.org/pdf/1004.0105v1.pdf, SHA-256 253b1cd0): Section 3 \
    Theorem 1 (p. 3), Corollary 1 (p. 5), and Section 4 Theorem 2 (p. 5). IPL 110(20) journal \
    pagination was not inspected."
  scope := "Proves the deterministic direct-sum lower bound ∑ j, D(R^{(j)}) ≤ D(R) for \
    coordinate-independent relations, exact additivity D(R^{⊗ J}) = |J| · D(R) for finite tensor \
    powers of (possibly partial) relations and total functions, and the bounded-error randomized \
    direct-sum lower bound δ² · |J| · R_{ε/(1-δ)+δ}(R) ≤ R_ε(R^{⊗ J}) for all 0 < δ < 1 on \
    relations, total functions, and promise functions via Yao's minimax principle and adaptive \
    conditioning."
