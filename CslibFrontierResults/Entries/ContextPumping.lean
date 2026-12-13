/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextPumping

/-! # Collected results: pumping in context for regular languages -/

register_result "regular-pumping-in-context" where
  title := "Pumping in context: long factors of any word contain a pumpable nonempty piece"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Lemma 4.2",
      locator := "Vol. 1, Ch. 2, §4.1, p. 85" }
  ]
  theorems := [
    Language.IsRegular.exists_pumping_in_context
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by rev-ext-16623-4ec9b3 at commit \
    20450fb756 against Yu1997 §1, p. 43 and §4.1, pp. 83–85 (Lemma 4.2); \
    https://github.com/cslib-community/cslib-frontier/pull/16623#issuecomment-7674688031; agent \
    review is not human review."
  scope := "For a regular language L (Mathlib's Language.IsRegular, over any alphabet type) \
    there is k such that for all words u, v, w with |w| ≥ k there are x, y, z with w = xyz and y \
    ≠ [] such that u x yᵗ z v ∈ L iff u w v ∈ L for all t ≥ 0, where yᵗ is the t-fold catenation \
    (List.replicate t y).flatten. The chapter omits the proof (p. 83); ours is the standard DFA \
    state-repetition argument of its proofs of Lemmas 4.1 and 4.3, with k the number of states \
    of a DFA for L. The two examples after Lemma 4.2 on p. 85 (L_#, showing it is strictly \
    stronger than Lemma 4.1, and L_$ in Example 4.3, showing it does not imply regularity) are \
    not formalized here."
