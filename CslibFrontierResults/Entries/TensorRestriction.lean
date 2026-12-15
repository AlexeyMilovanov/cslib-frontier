/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Semiring
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.WireExponent

/-! # Diagonals and wire exponents in the restriction order -/

register_result "restriction-semiring-diagonal" where
  title := "Natural numbers in the restriction semiring are diagonal tensors"
  topic := "algebraic complexity"
  sources := [
    { paper := OpenAI2026EuclideanSpectrum, theorem := "Integer classes (unnumbered)",
      locator := "24 November 2026, §2.1, p. 7" }
  ]
  theorems := [Cslib.PartyTensor.toAntisymmetrization_unit]
  scope := "The paper identifies a natural number with the diagonal tensor of that size over \
    a field with at least two parties. Lean proves the identification for any commutative \
    semiring and any nonempty finite party set, including size zero for the diagonal. It \
    does not assert that distinct integers give distinct classes in this generality."
  review := .agentReviewed
  reviewNote := "Codex reviewer review_programs checked the paper at openai/math 3344da5, \
    §2.1, p. 7, in review of #17312."

register_result "spectral-wire-exponents" where
  title := "Unit tensors obey a power law and wire exponents form a bounded pseudometric"
  topic := "algebraic complexity"
  sources := [
    { paper := AnthropicVPVNP2026, theorem := "Lemma A.2",
      locator := "vp-vnp/paper.pdf, p. 19, Definition A.1 and Lemma A.2, and \
        vp-vnp/Paper/Tensors.lean, lem_exponents at 11b6c7e" }
  ]
  theorems := [Cslib.PartyTensor.SpectralPoint.unitExponent_nonneg,
    Cslib.PartyTensor.SpectralPoint.apply_push_unit,
    Cslib.PartyTensor.SpectralPoint.unitExponent_pair,
    Cslib.PartyTensor.SpectralPoint.wireExponent_self,
    Cslib.PartyTensor.SpectralPoint.wireExponent_comm,
    Cslib.PartyTensor.SpectralPoint.wireExponent_triangle,
    Cslib.PartyTensor.SpectralPoint.wireExponent_nonneg,
    Cslib.PartyTensor.SpectralPoint.wireExponent_le_one,
    Cslib.PartyTensor.SpectralPoint.unitExponent_le_sum_of_isTree]
  scope := "For a spectral point over a field on nonempty finite parties, take g(P) to \
    be unitExponent of the inclusion of the nonempty set P. The clauses give the power \
    law for every positive label count, agreement with wire exponents on pairs, the \
    pseudometric axioms, the unit interval bound and the spanning tree inequality. \
    The Lean proof extends these to commutative semirings. The power law allows arbitrary \
    placements, including repeated sites."
  review := .agentReviewed
  reviewNote := "Codex reviewer review_programs checked the pinned Anthropic paper, p. 19, \
    and the Lean formalization at anthropics/formal-math 11b6c7e in review of #17312."
