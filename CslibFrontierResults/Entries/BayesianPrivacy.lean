/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.BayesianPrivacy

/-!
# Collected results: Bayesian semantics of pure differential privacy
-/

register_result "vadhan-bayesian-characterization-pure-dp" where
  title := "Bayesian forward and converse characterizations of pure differential privacy"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 1.6 remark and Propositions 1.6–1.7 (Bayesian characterization of \
        pure differential privacy)",
      locator := "Tutorial manuscript, August 9, 2016, §1.6, pp. 8–11 (published in Tutorials \
        on the Foundations of Cryptography, Springer, 2017, pp. 347–450, DOI \
        10.1007/978-3-319-57048-8_7)" }
  ]
  theorems := [
    Cslib.Privacy.DifferentiallyPrivate.closeTo_conditionalSnd,
    Cslib.Privacy.apply_le_of_closeTo_conditionalSnd,
    Cslib.Privacy.differentiallyPrivate_of_closeTo_conditionalSnd
  ]
  corollaries := [
    Cslib.Privacy.DifferentiallyPrivate.closeTo,
    Cslib.Privacy.DifferentiallyPrivate.closeTo_conditionalSnd_prior
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent primary-source check by reviewer-a29a-15619-r1 \
    on PR #15619 \
    (https://github.com/cslib-community/cslib-frontier/pull/15619#issuecomment-7642972551) \
    against Salil Vadhan, The Complexity of Differential Privacy, August 9, 2016 manuscript \
    PDF (SHA-256 f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692, §1.6 \
    pp. 8–11, Propositions 1.6 and 1.7; Springer 2017 DOI 10.1007/978-3-319-57048-8_7); \
    secondary historical credit to KasiviswanathanSmith2014 (JPC 2014 printed pagination not \
    directly inspected); not human review."
  scope := "Information-theoretic discrete randomized mechanisms M : D → PMF R over arbitrary \
    (D, Adj) using exact PMF conditioning (Probability.PMF.conditionalSnd) and all-event \
    statistical closeness (Probability.CloseTo). Forward direction (Proposition 1.6, pp. \
    10–11; historical credit to KasiviswanathanSmith2014) assumes symmetric Adj and proves \
    the tighter statistical distance 1 - exp (-(2 * ε)) ≤ 2 * ε on observable outputs \
    y ∈ Supp(M X) = Supp(M X') for any Adj-supported coupling prior (omitting the unused \
    dataset quantifier in the printed proposition), specializing via \
    closeTo_conditionalSnd_prior to a fixed counterfactual x₀ and via \
    DifferentiallyPrivate.closeTo to 1 - exp (-ε) (p. 9 remark). Converse direction \
    (Proposition 1.7, p. 11) uses twoPointPrior x₀ x₁ without requiring reflexivity or \
    symmetry of Adj (round-tripping from a universal Proposition 1.6 bound uses reflexivity \
    of Adj), derives (M x₀).support ⊆ (M x₁).support rather than assuming equal support, \
    proves the exact pointwise factor (1 + 2 * ε) / (1 - 2 * ε) on 0 ≤ ε < 1 / 2, and fixes \
    the explicit O(ε) constant 8 giving (8 * ε, 0)-DP on 0 ≤ ε ≤ 1 / 4."
