/-
Copyright (c) 2026 Iulian Birlica. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iulian Birlica
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.ChordalColoring.Basic

/-!
# Collected results: optimal greedy coloring of chordal graphs

Functional correctness only: no polynomial-time bound is claimed.
-/

register_result "chordal-chromatic-eq-clique" where
  title := "Finite chordal graphs satisfy χ = ω via optimal reverse-PEO / LexBFS greedy coloring"
  topic := "graph theory"
  sources := [
    { paper := Penev2022, theorem := "Lemma 13.3.9",
      locator := "§13.3.3, printed p. 218 (PDF p. 226); uses clique property from Lemma 13.3.6 \
        (printed p. 216, PDF p. 224)" }
  ]
  theorems := [Cslib.ForMathlib.SimpleGraph.IsChordal.chromaticNumber_eq_cliqueNum]
  corollaries := [
    Cslib.Algorithms.Lean.ChordalColoring.lt_of_coloring,
    Cslib.Algorithms.Lean.GreedyColoring.lt_of_coloring,
    Cslib.Algorithms.Lean.GreedyColoring.lt_cliqueNum
  ]
  review := .agentReviewed
  reviewNote := "Independent source check on PR #13304 at 6dd7887388e9 (2026-12-09) with \
    independent delta source check at 807cce0c832c (2026-12-13): \
    https://github.com/cslib-community/cslib-frontier/pull/13304. Read Irena Penev, \
    Combinatorics and Graph Theory 1 & 2 (https://iuuk.mff.cuni.cz/~ipenev/KGLectureNotes.pdf, \
    September 2022), §12.1.2 (pp. 196-197) and §13.3.3, Lemma 13.3.6 (printed p. 216, PDF p. 224) \
    and Lemma 13.3.9 with its proof (printed p. 218, PDF p. 226). Verified all six source-mapping \
    points after dropping the redundant Nodup and membership hypotheses from \
    GreedyColoring.lt_cliqueNum and ChordalColoring.lt_of_coloring."
  scope := "For a finite simple graph G satisfying walk-based \
    Cslib.ForMathlib.SimpleGraph.IsChordal, \
    G.chromaticNumber = G.cliqueNum (including the empty graph Fin 0, where 0 = 0). The \
    executable GreedyColoring.greedy and ChordalColoring.chordalColoring functions use 0-based \
    natural-number colors (matching Fin k) on finite vertex lists (allowing duplicate and empty \
    inputs) inducing a chordal subgraph inside a possibly infinite ambient SimpleGraph V, with \
    Boolean adjacency agreeing with G.Adj only on listed pairs. GreedyColoring.lt_cliqueNum \
    assumes [Finite V] and bounds every vertex (including vertices outside the order). Only the \
    clique sentence of Lemma 13.3.6 is used; maximal-clique enumeration and polynomial-time \
    complexity bounds are not claimed."
