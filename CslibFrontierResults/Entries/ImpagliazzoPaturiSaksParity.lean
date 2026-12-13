/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.Subcube
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.Process
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.MainLemma
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.WireBound
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.Parity

/-!
# Collected results: Impagliazzo–Paturi–Saks wire lower bounds for parity

Registers Corollary 2, Theorem 1, Lemma 3.1, Lemma 2.1 with Corollary 1, and Lemma 5.2 of
Impagliazzo, Paturi and Saks (1997). The variants of Corollary 4, the recursion of Theorem 3 and
the ratio form of Lemma 6.1 are steps and are not registered; the faithful Corollary 4 is open
(issue #16265).
-/

register_result "impagliazzo-paturi-saks-parity-wire-bound" where
  title := "Impagliazzo–Paturi–Saks superlinear wire lower bound for parity (Corollary 2)"
  topic := "circuit complexity"
  sources := [
    { paper := ImpagliazzoPaturiSaks1997,
      theorem := "Corollary 2",
      locator := "SIAM J. Comput. 26(3):693–707 (1997), §3, Corollary 2, p. 697" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.WeightedThreshold.sq_le_of_computes_parity,
    Cslib.Circuits.Boolean.WeightedThreshold.le_of_computes_parity_of_depth_le_two
  ]
  corollaries := [
    Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.parity_wire_bound
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet source check by rev-ext-16282-f57dea at \
    c25225d51834eba2acf374b46240f48a15589f14 against ImpagliazzoPaturiSaks1997 \
    §3 Corollary 2 (p. 697), author-hosted journal PDF; not human review: \
    https://github.com/cslib-community/cslib-frontier/pull/16282#issuecomment-7670349534"
  scope := "For every weighted threshold circuit c over WeightedThreshold.signature on n bits with \
    c.depth ≤ d computing parity n, and every integer K ≥ 1 with c.wireCount ≤ n * K, proves \
    n ^ 2 ≤ (6 * K ^ 2) ^ (3 ^ (d - 1) - 1); the same bound for leveled circuits with all \
    levels at most d and at most n * k wires; and n ≤ 6 * K ^ 2 in depth two with \
    c.wireCount ≤ n * K. \
    Deviations: active wires (distinct wires with nonzero combined weight) replace edges, which \
    only weakens the hypothesis; gates fire at ≥ threshold instead of > 0; the bound is stated \
    for an integer wire ratio K, so for E active wires it gives \
    E > n^(1 + 1/(3^(d-1) - 1)) / √6 - n instead of the source's \
    n^(1 + 1/(3^(d-1) - 1)) / (3√2) edges."

register_result "impagliazzo-paturi-saks-theorem-1" where
  title := "Impagliazzo–Paturi–Saks restriction theorem for leveled threshold circuits (Theorem 1)"
  topic := "circuit complexity"
  sources := [
    { paper := ImpagliazzoPaturiSaks1997,
      theorem := "Theorem 1",
      locator := "SIAM J. Comput. 26(3):693–707 (1997), §3, Theorem 1, pp. 696–697 \
        (proof p. 697)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.LeveledCircuit.exists_constOn_output
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet source check by rev-ext-16282-f57dea at \
    c25225d51834eba2acf374b46240f48a15589f14 against ImpagliazzoPaturiSaks1997 \
    §3 Theorem 1 (pp. 696–697), author-hosted journal PDF; not human review: \
    https://github.com/cslib-community/cslib-frontier/pull/16282#issuecomment-7670349534"
  scope := "For a leveled threshold circuit C over any linearly ordered additive group, of depth \
    at most d, and a subcube (ρ, F) with C.wires F ≤ |F| * k for an integer k ≥ 1, some \
    refinement (ρ', F') makes the output constant with |F| ≤ depthFactor d k * (2 |F'| + 1), \
    where depthFactor 1 k = 1 and depthFactor (d + 2) k = (4k² + 2) depthFactor (d + 1) \
    ((4k² + 2) k). Deviations: the source's bound is stated in the closed form for real \
    parameters; here the recursion is explicit with integer k, and the result is proved for the \
    leveled model, which the parity corollary transfers to CSLib circuits."

register_result "impagliazzo-paturi-saks-main-lemma" where
  title := "Impagliazzo–Paturi–Saks main lemma for generalized monotone functions (Lemma 3.1)"
  topic := "circuit complexity"
  sources := [
    { paper := ImpagliazzoPaturiSaks1997,
      theorem := "Lemma 3.1",
      locator := "SIAM J. Comput. 26(3):693–707 (1997), §3, Lemma 3.1, p. 697 \
        (proof §5, pp. 699–703)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.main_lemma,
    Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.exists_restriction_dependsOn_atMostOne
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet source check by rev-ext-16282-f57dea at \
    c25225d51834eba2acf374b46240f48a15589f14 against ImpagliazzoPaturiSaks1997 \
    §3 Lemma 3.1 (p. 697) and §5 (pp. 699–703), author-hosted journal PDF; not human review: \
    https://github.com/cslib-community/cslib-frontier/pull/16282#issuecomment-7670349534"
  scope := "For m generalized monotone functions f i on n bits (x ↦ f i (x + β i) \
    monotone) whose supports S i satisfy Σ |S i| ≤ n k for an integer k ≥ 1, some restriction \
    leaves at least n / (4k² + 2) variables free and makes every f i depend on at most one free \
    variable; exists_restriction_dependsOn_atMostOne states this for PartialAssignment and \
    restrictFn. Deviation: the source allows real δ in place of the integer k ≥ 1."

register_result "impagliazzo-paturi-saks-ordering-lemma" where
  title := "Impagliazzo–Paturi–Saks ordering lemma for generalized monotone functions \
    (Lemma 2.1, Corollary 1)"
  topic := "circuit complexity"
  sources := [
    { paper := ImpagliazzoPaturiSaks1997,
      theorem := "Lemma 2.1 and Corollary 1",
      locator := "SIAM J. Comput. 26(3):693–707 (1997), §2, Lemma 2.1 and Corollary 1, p. 696" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.exists_cut,
    Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.exists_isConstAfter
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet source check by rev-ext-16282-f57dea at \
    c25225d51834eba2acf374b46240f48a15589f14 against ImpagliazzoPaturiSaks1997 \
    §2 Lemma 2.1 and Corollary 1 (p. 696), author-hosted journal PDF; not human review: \
    https://github.com/cslib-community/cslib-frontier/pull/16282#issuecomment-7670349534"
  scope := "For a nonconstant f with orientation β (x ↦ f (x + β) monotone) and positions \
    pos : Fin n → ℕ below N, some cut 1 ≤ j ≤ N makes f false whenever the variables before j \
    agree with β and true whenever the variables from j - 1 on agree with the complement of β \
    (Lemma 2.1; positions need not be injective); and every such f is constant after a \
    restriction leaving at least ⌊n / 2⌋ variables free (Corollary 1)."

register_result "impagliazzo-paturi-saks-lemma-5-2" where
  title := "Impagliazzo–Paturi–Saks probability bound for the random restriction (Lemma 5.2)"
  topic := "circuit complexity"
  sources := [
    { paper := ImpagliazzoPaturiSaks1997,
      theorem := "Lemma 5.2",
      locator := "SIAM J. Comput. 26(3):693–707 (1997), §5, Lemma 5.2, p. 701 \
        (proof pp. 701–703)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.lemma_5_2
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet source check by rev-ext-16282-f57dea at \
    c25225d51834eba2acf374b46240f48a15589f14 against ImpagliazzoPaturiSaks1997 \
    §5 Lemma 5.2 (pp. 701–703), author-hosted journal PDF; not human review: \
    https://github.com/cslib-community/cslib-frontier/pull/16282#issuecomment-7670349534"
  scope := "For the random restriction process A(L) written as weighted outcomes (outcomes S with \
    weight L), every gate h and every q : ℕ → ℕ satisfy L · E[1{h nonconstant} · q(free support \
    of h)] ≤ E[q(free support of h + 1)], as an inequality of weighted sums. Deviations: \
    expectations are weighted counts over the outcomes rather than probabilities, and L and q are \
    natural-number valued."
