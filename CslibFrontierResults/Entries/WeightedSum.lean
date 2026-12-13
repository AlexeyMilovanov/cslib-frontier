/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.WeightedSum

register_result "tensor-weighted-price-sum-bound" where
  title := "Weighted price of a sum in a common tensor format"
  topic := "algebraic complexity"
  sources := [
    { paper := OpenAI2026HamiltonianPermanent,
      theorem := "Lemma 11.1, Equation (11.2)",
      locator := "openai/math 3344da5, build/packing.tex#L13-L44,L74-L83" }
  ]
  theorems := [
    Cslib.PartyTensor.PricedSpace.weightedPrice_sum_le
  ]
  review := .recorded
  reviewNote := "An independent Codex agent compared the statement and its definitions with \
    the November 2026 preprint at revision 3344da5. Pending upstream review."
  scope := "For a nonempty finite family of arrays with the same finite set of \
    parties, placement and letter weights, a common real upper bound on their weighted \
    prices increases by at most the placement scale times the logarithm of the number of \
    arrays under summation. The scale specializes to the diagonal rate in a spectral \
    space. The common-bound formulation also permits zero arrays."
