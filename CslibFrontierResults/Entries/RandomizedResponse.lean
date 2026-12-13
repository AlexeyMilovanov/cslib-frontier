/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.RandomizedResponse

/-!
# Collected results: binary randomized response pure DP and accuracy
-/

register_result "vadhan-randomized-response" where
  title := "Binary randomized response pure differential privacy and Hoeffding accuracy"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 1.5 (Basic Mechanisms — Randomized Response, pure DP and additive \
        accuracy)",
      locator := "Tutorial manuscript, August 9, 2016, §1.5, p. 6 (published in Tutorials on the \
        Foundations of Cryptography, Springer, 2017, pp. 347–450, DOI \
        10.1007/978-3-319-57048-8_7)" }
  ]
  theorems := [
    Cslib.Privacy.differentiallyPrivate_randomizedResponseSurveyLaw_half_add,
    Cslib.Privacy.differentiallyPrivate_randomizedResponseSurveyLaw_half_add_linear,
    Cslib.Privacy.randomizedResponseSurveyLaw_half_add_toOuterMeasure_estimator_ge_sqrt
  ]
  corollaries := [
    Cslib.Privacy.differentiallyPrivate_randomizedResponseLaw,
    Cslib.Privacy.differentiallyPrivate_randomizedResponseLaw_iff,
    Cslib.Privacy.differentiallyPrivate_randomizedResponseSurveyLaw,
    Cslib.Privacy.sum_randomizedResponseSurveyLaw_mul_estimator,
    Cslib.Privacy.randomizedResponseSurveyLaw_toOuterMeasure_estimator_ge,
    Cslib.Privacy.randomizedResponseSurveyLaw_toOuterMeasure_estimator_ge_sqrt
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent primary-source check by reviewer-a29a-15625-r1 \
    on PR #15625 \
    (https://github.com/cslib-community/cslib-frontier/pull/15625#issuecomment-7642989623) \
    against Salil Vadhan, The Complexity of Differential Privacy, August 9, 2016 manuscript \
    PDF (SHA-256 f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692, §1.5 p. 6; \
    Springer 2017 DOI 10.1007/978-3-319-57048-8_7), with requested boundary guards \
    (β ≤ 2, p ≠ 1 / 2, n ≠ 0) incorporated; not human review."
  scope := "Information-theoretic n-respondent binary randomized response \
    randomizedResponseSurveyLaw p x := PMF.pi (fun i => randomizedResponseLaw p (x i)) over \
    binary datasets x : Fin n → Bool under HammingAdjacent (rather than a row predicate \
    q : X → {0, 1} on X^n, which follows immediately by mapping rows through q; sampling \
    complexity is not modelled). Under Vadhan §1.5's linear-bias parameterization \
    p = (1 + ε) / 2, differentiallyPrivate_randomizedResponseSurveyLaw_half_add proves exact \
    (ln ((1 + ε) / (1 - ε)), 0)-DP for 0 ≤ ε < 1, \
    differentiallyPrivate_randomizedResponseSurveyLaw_half_add_linear fixes the explicit \
    constant 4 for the source's O(ε) bound giving (4 * ε, 0)-DP on 0 ≤ ε ≤ 1 / 2, and \
    randomizedResponseSurveyLaw_half_add_toOuterMeasure_estimator_ge_sqrt fixes the explicit \
    Hoeffding constant giving additive error √(ln (2 / β) / (2 n)) / ε with failure \
    probability at most β for 0 < ε ≤ 1, n ≠ 0, and 0 < β ≤ 2. Corollaries record the \
    underlying general-bias p ∈ (0, 1) exact pure-DP characterization |ln (p / (1 - p))|, \
    unbiasedness, and Hoeffding concentration/accuracy bounds for p ≠ 1 / 2, n ≠ 0, and \
    0 < β ≤ 2."
