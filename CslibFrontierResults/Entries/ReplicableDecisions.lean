/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.ReplicableDecisions.Basic

/-!
# Exact minimax selector profiles on graphs
-/

register_result "replicable-decisions-graph-selector-profiles" where
  title := "Exact minimax boundary and joint-defect profiles for binary selectors on graphs"
  topic := "probability"
  sources := [
    { paper := Chen2026Replicable,
      theorem := "Theorem 3.2 (semantic minimax profiles and law attainment)",
      locator := "STOC 2027 submission 1425, papers-2/1425.pdf, Section 2 and Theorem 3.2, \
        PDF pp. 11, 13–14 (printed pp. 9, 11–12; SHA256 52d181db)" }
  ]
  theorems := [
    Cslib.ReplicableDecisions.Problem.finite_profiles,
    Cslib.ReplicableDecisions.Problem.neighborhoodProfile_eq_top,
    Cslib.ReplicableDecisions.Problem.infinite_profiles,
    Cslib.ReplicableDecisions.Problem.joint_optimum,
    Cslib.ReplicableDecisions.Problem.correct_optimum,
    Cslib.ReplicableDecisions.Problem.neighborhood_optimum,
    Cslib.ReplicableDecisions.Problem.disconnected_optima,
    Cslib.ReplicableDecisions.Problem.not_neighborhoodCorrect_of_classDistance_le_two
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent review (0 human reviews) verified \
    Chen2026Replicable (papers-2/1425.pdf, Section 2 and Theorem 3.2, PDF pp. 11, 13–14 / \
    printed pp. 9, 11–12, SHA256 52d181db) against the headline statements and opened \
    definitions (Problem, ofAcceptableSets, Accepts, Boundary, Bad, Correct, \
    NeighborhoodCorrect, distanceFrom, classDistance, eventProbability, Admissible, IsOptimum, \
    profile, jointProfile, correctProfile, neighborhoodProfile) in \
    https://github.com/cslib-community/cslib-frontier/pull/9691#issuecomment-7296156018."
  scope := "Formalizes the semantic minimax profile equations and probability-law attainment \
    part of Chen2026Replicable Theorem 3.2 for an arbitrary undirected graph G : SimpleGraph V \
    and disjoint forced sets forcedZero, forcedOne : Set V (encoding nonempty binary \
    acceptable sets via Problem.ofAcceptableSets, shown equivalent by \
    ofAcceptableSets_accepts_iff). For finite inter-class distance classDistance = D (0 < D by \
    disjointness), proves jointProfile = 1 / (⌈D/2⌉ + 1), correctProfile = 1 / ⌈D/2⌉, and for \
    3 ≤ D, neighborhoodProfile = 1 / (⌈D/2⌉ - 1), each attained by a finite uniform mixture \
    law (IsOptimum) and matched by alternating chain-cover lower bounds over all admissible \
    PMF (V → Bool); for D ≤ 2, proves no neighborhood-correct selector exists and \
    neighborhoodProfile = ⊤; for classDistance = ⊤ (disconnected or empty forced classes), \
    proves all three profiles equal 0 (with attained 0 optima when [Nonempty V]). The proofs \
    also cover infinite vertex types. The O(M + |E|) BFS/sampler algorithmic construction, \
    random-bit cost, and statistical/sample-complexity bounds (including Theorem A / \
    Theorem 3.1) remain open under \
    https://github.com/cslib-community/cslib-frontier/issues/2527#issuecomment-6876568616."
