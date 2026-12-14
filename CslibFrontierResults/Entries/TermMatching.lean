/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.TermMatching

/-!
# Collected results on one-sided matching of shared terms
-/

register_result "term-dag-matching" where
  title := "Term DAG matching is in logspace-uniform NC² and in L on simple DAGs"
  topic := "structural complexity"
  sources := [
    { paper := DworkKanellakisMitchell1984,
      theorem := "Lemmas 1 and 2, Theorem 3 and its corollary on simple DAGs",
      locator := "Definitions in §§2.1–2.3, printed pp. 37–40 (PDF pp. 3–6). \
        Matching in §5, printed pp. 46–49 (PDF pp. 12–15)" }
  ]
  theorems := [
    Cslib.Complexity.TermMatching.nonmatching_mem_NL,
    Cslib.Complexity.TermMatching.simpleNonmatching_mem_L,
    Cslib.Complexity.TermMatching.simpleMatching_mem_L,
    Cslib.Complexity.TermMatching.matching_mem_logspaceUniformNC_two
  ]
  corollaries := [
    Cslib.Complexity.TermMatching.matching_mem_NL,
    Cslib.TermRewriting.TermGraph.Valid.matches_iff_homogeneous,
    Cslib.TermRewriting.TermGraph.WellFormed.aligned_iff,
    Cslib.TermRewriting.TermGraph.Valid.matches_iff,
    Cslib.TermRewriting.TermGraph.Valid.matches_iff_finite_support
  ]
  scope := "Finite first-order matching by substitution on the pattern alone. A word \
    encodes a pair of vertices and a table with unary indices. A function symbol is \
    a binary name paired with its arity. Both answers reject malformed words, invalid \
    DAGs and out-of-range vertices. In the simple case only leaves can be shared, \
    counting parallel arcs separately."
  review := .recorded
  reviewNote := "DKM use RAM conventions and assume a ground target in §5. The Lean \
    decision languages use binary multitape machines, keep target variables rigid and \
    use ordered pairs for Lemma 2. The simple case uses undirected connectivity. \
    The fan-in-two circuit bound is in the word length and does not measure PRAM time."
