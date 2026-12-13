/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.PumpingNotSufficient

/-! # Collected results: the classical pumping condition does not imply regularity -/

register_result "pumping-not-sufficient-hash-pad" where
  title := "L# = #⁺L ∪ Σ* satisfies the classical pumping condition and is regular only if L is"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Example 4.1 and the remark after Lemma 4.2",
      locator := "Vol. 1, Ch. 2, §4.1, pp. 83–85" }
  ]
  theorems := [
    Language.hasPumpingProperty_hashPad,
    Language.IsRegular.of_hashPad
  ]
  corollaries := [
    Language.not_pumping_in_context_hashPad_anbn
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by t5-rev-16631 at commit ac843c43e6 \
    against Yu1997 §1, p. 43 and §4.1, pp. 83–85 (Lemma 4.1, p. 83; Example 4.1, p. 84; \
    Lemma 4.2 and the remark after it, p. 85); \
    https://github.com/cslib-community/cslib-frontier/pull/16631#issuecomment-7675287117; \
    agent review is not human review."
  scope := "For any language L over an alphabet type α, L# is the language over Option α (with \
    none as the fresh letter #) of the words #ⁿ⁺¹ u with u ∈ L together with all #-free words. \
    Lemma 4.1's condition is Cslib.Language.HasPumpingProperty (some p ≥ 1 such that every \
    w ∈ L with |w| ≥ p is xyz with |xy| ≤ p, y ≠ [] and x yᵗ z ∈ L for all t ≥ 0); L# has it \
    with p = 1 (Lemma 4.1 p. 83, Example 4.1 p. 84). L# regular implies L regular, so a \
    nonregular L gives a nonregular L# with the pumping property. Yu derives the second part \
    from L = h(L# ∩ #⁺Σ*) for the #-erasing morphism; we instead build a DFA for L from one \
    for L# by starting after one #. For the remark after Lemma 4.2 (p. 85) we show that, for \
    L = {aⁿbⁿ} with letters a ≠ b, L# violates Lemma 4.2's pumping-in-context condition \
    (stated inline, with context u = #, v = bᵏ and factor w = aᵏ; Yu uses u = #, v = λ, \
    w = aᵏbᵏ). Example 4.3 (L_$) is not formalized here."
