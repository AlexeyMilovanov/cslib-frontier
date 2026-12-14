/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.Network.ReverseReachability

/-! # Reverse reachability in the independent cascade model -/

register_result "independent-cascade-reverse-reachability" where
  title := "Expected influence as a reverse reachability probability"
  topic := "algorithmic game theory"
  sources := [
    { paper := BorgsBrautbarChayesLucier2016, theorem := "Observation 3.2",
      locator := "arXiv:1212.0884v5, §3, p. 6 (PDF p. 7), with the model in §2, pp. 4–5" }
  ]
  theorems := [
    Cslib.GameTheory.Network.IndependentCascadeModel.influence_eq_card_mul_rr_hit
  ]
  review := .agentReviewed
  reviewNote := "Codex agent ris-m1-source-check independently checked the statement and its \
    definitions against arXiv:1212.0884v5, §§2–3, pp. 4–6, including the proof of Observation 3.2."
  scope := "For each fixed seed set in a finite nonempty digraph, expected cascade size equals \
    the vertex count times the probability of hitting the reverse reachable set of an independent \
    uniform root. Edges are retained independently, with probability zero off the graph. \
    Reachability includes paths of length zero."
