/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.WeightedProduct

register_result "tensor-weighted-price-product-bounds" where
  title := "Monotonicity and product bounds for weighted tensor prices"
  topic := "algebraic complexity"
  sources := [
    { paper := OpenAI2026HamiltonianPermanent,
      theorem := "Lemma 11.1, monotonicity and product clauses",
      locator := "openai/math 3344da5, build/packing.tex#L13-L72" }
  ]
  theorems := [
    Cslib.PartyTensor.PricedSpace.weightedPrice_mono,
    Cslib.PartyTensor.PricedSpace.add_le_weightedPrice_mul,
    Cslib.PartyTensor.PricedSpace.weightedPrice_mul_le
  ]
  review := .recorded
  reviewNote := "Independent Codex reviewer net8 compared the statement and definitions at \
    source digest f240e6b77831 with the 24 November 2026 preprint at openai/math \
    3344da5. Pending upstream review."
  scope := "Weight-preserving local restrictions do not increase the weighted price. When \
    letter weights add on products, the sum of the two extended prices is a lower \
    bound on the product price. Real upper bounds on the factors add to an upper \
    bound on the product. Together the bounds give equality for finite factor \
    prices. The other clauses of Lemma 11.1 are outside this entry."
