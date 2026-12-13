/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Magnification.SparseWitnessNE

/-!
# Collected results: sparse magnification from `NE` circuit upper bounds (Atserias–Müller)
-/

register_result "atserias-muller-sparse-ne-magnification" where
  title := "Atserias–Müller (after Chen–McKay–Murray–Williams): if NE has circuits of size n^c, \
    every 2^(n^γ)-sparse language in NTIME[2^(n^γ)] has circuits of size n^(1+δ) for \
    γ (c + 1) < δ"
  topic := "circuit complexity"
  sources := [
    { paper := AtseriasMuller2025,
      theorem := "Theorem 12 (warm-up magnification, attributed to Chen, McKay, Murray and \
        Williams, CCC 2019)",
      locator := "arXiv:2503.24061v1, Section 2, pp. 6–7; q-sparse, Section 1.1, p. 2" }
  ]
  theorems := [Cslib.Magnification.sizeAtTop_of_NE_subset]
  review := .recorded
  scope := "For real γ and δ with 0 < δ and γ (c + 1) < δ, and every language Q over Bool that \
    has at most sparseBound γ n = ⌊2^(n^γ)⌋ members of each length n ≥ 1 (and at most one of \
    length 0) and lies in NTIME encBits (n ↦ 2^⌊n^γ⌋): if every language of NE encBits has \
    De Morgan circuits of size at most m^c at all large lengths m, then Q has circuits of size \
    at most ⌊n^(1+δ)⌋ at all large lengths n. Size counts gates, constants included. Both the \
    hypothesis and the conclusion use eventual circuit size (Circuits.Boolean.SizeAtTop) rather \
    than size at every length, matching the source's asymptotic reading. The witness language \
    uses fixed-width addresses (n, t, j, p) with an all-true sentinel past the t listed rows \
    instead of the source's flat position in the concatenated list."
