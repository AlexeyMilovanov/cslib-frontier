/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Closed

register_result "tensor-price-sublevels-closed" where
  title := "Zariski closure of tensor price sublevels"
  topic := "algebraic complexity"
  sources := [
    { paper := OpenAI2026HamiltonianPermanent,
      theorem := "Lemmas 2.1 and 11.1, closedness clauses",
      locator := "openai/math 3344da5, build/prices.tex#L71-L104 and build/packing.tex#L13-L59" }
  ]
  theorems := [
    Cslib.PartyTensor.PricedSpace.price_le_of_vanish,
    Cslib.PartyTensor.PricedSpace.weightedPrice_le_of_vanish
  ]
  review := .recorded
  reviewNote := "Independent Codex reviewer net8 compared the statement and definitions at \
    original digest 18a96f0023d9 with the 24 November 2026 preprint at openai/math \
    3344da5. Later edits preserve both statements and change only proofs and visibility. \
    Pending upstream source review."
  scope := "At a fixed placement of a nonempty finite set of legs, polynomial vanishing \
    transfers every real price bound over an arbitrary field. For ordinary prices \
    the bound concerns nonzero arrays and the target is nonzero. For weighted \
    prices the supremum over nonzero sectors handles the zero array as well. This \
    gives the closedness clauses over the algebraically closed field of the \
    paper."
