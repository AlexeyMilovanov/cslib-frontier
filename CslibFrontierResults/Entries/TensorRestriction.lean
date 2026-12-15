/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.Curvature
import CslibFrontier.Foundations.Algebra.Covering.Gauge
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Duality
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Extension
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Semiring
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.WireExponent

/-! # Tensor restriction, spectral points and price spaces -/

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

register_result "multiplicative-upper-functional" where
  title := "Multiplicative minorant preserving all respected comparisons"
  topic := "algebraic complexity"
  sources := [
    { paper := AnthropicVPVNP2026, theorem := "Proposition A.5 (monoid form)",
      locator := "Paper/Gauges.lean, prop_gauge_monoid, lines 367–369 at 11b6c7e" }
  ]
  theorems := [Cslib.Covering.IsUpperFunctional.exists_map_mul]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer formal_cat checked the monoid statement \
    against the pinned Lean source in #17330."
  scope := "On a commutative monoid with a covering relation, every upper functional \
    dominates a multiplicative one preserving all comparisons with nonnegative factor \
    valid after arbitrary multiplication. The tensor form specializes this to mutual \
    restriction classes."

register_result "spectral-point-below-upper-functional" where
  title := "A multiplicative spectral point preserving all respected comparisons"
  topic := "algebraic complexity"
  sources := [
    { paper := AnthropicVPVNP2026, theorem := "Proposition A.5",
      locator := "vp-vnp/paper.pdf, p. 20 and Paper/Gauges.lean at 11b6c7e" }
  ]
  theorems := [Cslib.PartyTensor.UpperFunctional.exists_spectralPoint_le]
  review := .agentReviewed
  reviewNote := "Codex reviewer simultaneous_audit checked the pinned PDF and Lean source \
    against the definitions and conclusions on 2026-12-14 for #17309."
  scope := "For an upper functional, the point below it preserves every inequality with \
    nonnegative factor valid after multiplication by any tensor. The proof applies the \
    commutative monoid theorem to mutual restriction classes. We extend the field result \
    to arbitrary commutative semirings."

register_result "spectral-point-simultaneous-extension" where
  title := "Extending a spectral point under a geometric mean bound"
  topic := "algebraic complexity"
  sources := [
    { paper := AnthropicVPVNP2026, theorem := "Proposition A.7",
      locator := "vp-vnp/paper.pdf, p. 21 and Paper/Extension.lean at 11b6c7e" }
  ]
  theorems := [Cslib.PartyTensor.SpectralPoint.exists_extend]
  review := .agentReviewed
  reviewNote := "Codex reviewer simultaneous_audit checked the pinned PDF and Lean source \
    against the definitions and conclusions on 2026-12-14 for #17309."
  scope := "Given a finite family of retractions of one inclusion with \
    nonnegative weights of sum one, an extension is bounded on every tensor by the \
    weighted geometric mean of the retracted values. The paper specifies one old tensor. \
    The new localization proof preserves all old values simultaneously, including zero. \
    The paper works over the reals, its Lean development over fields, and this proof over \
    commutative semirings."

register_result "complete-cat0-price-realization" where
  title := "Every wire price is a pullback from a complete CAT(0) price space"
  topic := "algebraic complexity"
  sources := [
    { paper := AnthropicVPVNP2026, theorem := "Proposition C.3",
      locator := "vp-vnp/paper.pdf, p. 28 and Paper/Curvature.lean, prop_space at 11b6c7e" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.Separation.Curvature.exists_completeCAT0Space_of_isPrice
  ]
  review := .agentReviewed
  reviewNote := "Codex reviewer simultaneous_audit checked the pinned PDF and Lean source \
    against the definitions and conclusions on 2026-12-14 for #17309."
  scope := "An arbitrary set with prices on all finite pullbacks maps to a complete \
    CAT(0) metric space whose distances are prices over the same field. The map recovers \
    the given distances and can identify points at zero distance. As in the source Lean \
    development the field is arbitrary, extending the printed real case."

register_result "curvature-of-spectral-spaces" where
  title := "Curvature and price-preserving completion of spectral spaces"
  topic := "algebraic complexity"
  sources := [
    { paper := OpenAI2026EuclideanSpectrum, theorem := "Theorem 4.3 (Curvature)",
      locator := "24 November 2026, pp. 21–22. Spectral points and placement in §§2.1–2.2, \
        pp. 7–9. Revision 3344da5, build/curvature.tex, lines 176–178." }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.Separation.Curvature.completeCAT0Space_of_isPrice_of_midpoints,
    Cslib.Circuits.Arithmetic.Separation.Curvature.exists_completeCAT0Space_of_spectralSpace
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex agent extension_audit compared the two clauses, \
    normalization, compatibility and CN definitions against the pinned PDF and TeX \
    sources on 2026-12-14 for #17309."
  scope := "Over any field. A complete metric price space with midpoints satisfies the \
    CN inequality. For the first clause exact wires give the price condition and a \
    geodesic supplies the midpoint. For the second, a single complete CAT(0) spectral \
    space preserves all distances and all finite placements, with zero tensors priced \
    at minus infinity. The map is injective on metric inputs. On pseudometric inputs it \
    identifies points at zero distance. Positive-rate charts are additive by \
    SpectralSpace.point_isAdditive. The source uses base-two logarithms as in priceBits."
