/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.MarkovChain.Coloring.Metropolis

/-!
# Collected results: Metropolis `q`-coloring chain and rapid mixing
-/

register_result "metropolis-coloring-rapid-mixing" where
  title := "Metropolis q-coloring Markov chain, reversibility, and O(n log n) rapid mixing \
    for q > 3Δ"
  topic := "probability"
  sources := [
    { paper := LevinPeres2017,
      theorem := "Example 3.5 and Theorem 5.8 (via Theorem 14.6 / Corollary 14.8)",
      locator := "2nd ed., Example 3.5 (printed p. 43 / PDF p. 59); Section 5.4.1, Theorem 5.8 \
        eq. (5.18) (printed pp. 70–72 / PDF pp. 86–88); Section 14.2, Theorem 14.6 \
        (printed p. 203 / PDF p. 219) and Corollary 14.8 (printed p. 204 / PDF p. 220)" }
  ]
  theorems := [
    Cslib.Probability.MarkovChain.mixingTime_metropolisColoring_le,
    Cslib.Probability.MarkovChain.distToStationary_metropolisColoring_le,
    Cslib.Probability.MarkovChain.metropolisColoring_eq_metropolis,
    Cslib.Probability.MarkovChain.isReversible_metropolisColoring
  ]
  corollaries := [
    Cslib.Probability.MarkovChain.isStationary_metropolisColoring
  ]
  review := .recorded
  scope := "Any finite nonempty simple graph G : SimpleGraph V with n = |V| vertices, maximum \
    degree Δ = G.maxDegree, and q ≥ 1 colors ([NeZero q]) admitting at least one proper \
    q-coloring ((G.properColorings q).Nonempty). The chain metropolisColoring G q is defined on \
    all colorings V → Fin q (proper or not), matching Levin–Peres Section 5.4.1 (X̃ on p. 70) \
    and Chapter 14; on every proper coloring it coincides with the general Metropolis chain \
    metropolis (coloringProposal V q) π for the uniform distribution π on G.properColorings q \
    (metropolisColoring_eq_metropolis), yielding detailed balance \
    (isReversible_metropolisColoring) and stationarity (isStationary_metropolisColoring). The \
    worst-case total-variation distance distToStationary ranges over all colorings V → Fin q, \
    which strictly strengthens the proper-coloring restriction. Proves the unconditional \
    one-step path-coupling decay distToStationary ≤ (1 - (q - 3Δ) / (n q))^t n for all q ≥ 1, \
    and mixingTime ≤ ⌈(q / (q - 3Δ)) n (log n - log ε)⌉₊ in ℕ∞ whenever 3Δ < q and 0 < ε \
    (proved via PathCoupling.lean / Corollary 14.8, establishing the identical eq. (5.18) bound \
    as Theorem 5.8). Non-algorithmic mathematical theorems (standard Lean axioms only)."
