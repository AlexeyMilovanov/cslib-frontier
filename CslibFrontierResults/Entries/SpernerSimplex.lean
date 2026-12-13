/-
Copyright (c) 2026 Samuel Schlesinger, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Nick L. Leppelmeier
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Sperner.Simplex

/-!
# Collected results: Sperner's lemma on the Kuhn-triangulated standard simplex
-/

register_result "sperner-simplex-kuhn" where
  title := "Sperner's lemma (parity and existence) on the Kuhn-triangulated standard simplex"
  topic := "combinatorics"
  sources := [
    { paper := Sperner1928,
      theorem := "§3 parity theorem",
      locator := "§3, pp. 267–268" }
  ]
  theorems := [
    Cslib.Sperner.Simplex.odd_card_isRainbow
  ]
  corollaries := [
    Cslib.Sperner.Simplex.exists_isRainbow
  ]
  review := .agentReviewed
  reviewNote := "Independent automated agent source checks by reviewer-codex-edemaine (2026-12-12, \
    https://github.com/cslib-community/cslib-frontier/pull/15083#issuecomment-7650642022 and \
    review at commit 7ee8e6eef0) verified odd_card_isRainbow, exists_isRainbow, and opened \
    definitions against Sperner (1928): §3 parity statement and proof are on pp. 267–268, while \
    the §1 opposite-face boundary condition is on p. 266. Automated agent check only; 0 human \
    reviews."
  scope := "Arbitrary dimension d, positive mesh N (forced by the boundary condition), and \
    explicit vertex coloring on the fixed finite family allKuhnSimplices (called the Kuhn \
    triangulation descriptively; no theorem here proves that allKuhnSimplices covers or \
    triangulates Δ_d(N)) of the N-subdivided standard lattice simplex Δ_d(N) satisfying the \
    opposite-face rule (IsSpernerColoring: ∑ i, v i = N → v (c v) ≠ 0). Proves odd parity of \
    rainbow simplices (odd_card_isRainbow) with existence (exists_isRainbow) as a corollary. \
    Covering/triangulation properties, general simplicial subdivisions, and Sperner's topological \
    applications (invariance of dimension and domain) are outside the scope."
