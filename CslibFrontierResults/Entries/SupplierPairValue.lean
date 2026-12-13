/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierPairValue

register_result "two-supplier-exterior-value" where
  title := "The exterior value of two suppliers of a line"
  topic := "algebraic complexity"
  sources := [
    { paper := OpenAI2026HamiltonianPermanent,
      theorem := "Two-supplier computation in Section 10.2 (unnumbered)",
      locator := "openai/math 3344da5, build/exterior.tex#L59-L85" }
  ]
  theorems := [Cslib.PartyTensor.SpectralSpace.supplierExteriorValue_pair]
  review := .externalAgentReviewed
  reviewNote := "Independent outside-fleet agent review by rev-cold-16707-ac2f8d at f557a48dae65 \
    (0 human reviews). The agent checked the sector identification, the positive and zero \
    distance cases, and the field and pseudometric generalizations against Section 10.2 of \
    openai/math 3344da5. See PR #16707, issuecomment-7677307583."
  scope := "At two sites of a spectral space over a field, each supplier gives the full \
    line over that field. For biases a and b and positive distance r, the supremum of \
    the actual sector scores is b + r log(1 + exp((a - b)/r)). At distance zero the \
    value is the maximum of the biases. The argument works for pseudometric spaces \
    and uses the spectral point normalization only at positive distance."
