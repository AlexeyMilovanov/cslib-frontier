/-
Copyright (c) 2026 Samuel Schlesinger, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Nick L. Leppelmeier
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Tensor.PartitionRank.Subadditivity

/-!
# Collected results: analytic-rank subadditivity over finite fields
-/

register_result "lovett-analytic-rank-subadditivity" where
  title := "Lovett's analytic-rank subadditivity over every finite field"
  topic := "combinatorics"
  sources := [
    { paper := Lovett2019,
      theorem := "Theorem 1.5",
      locator := "arXiv:1806.09179v5, §1.1–1.2, Theorem 1.5" }
  ]
  theorems := [Cslib.Tensor.card_sliceZeroFinset_mul_le]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent claude-rev-16571-7c41 checked Lovett, arXiv:1806.09179v5 \
    (HTML), §1.1–1.2 and Theorem 1.5, against Cslib.Tensor.card_sliceZeroFinset_mul_le at \
    0cf81ae1ea (statement unchanged). See \
    https://github.com/cslib-community/cslib-frontier/pull/16571#issuecomment-7696059718."
  scope := "Pure-integer analytic-rank subadditivity \
    |(sliceZeroFinset j S)| * |(sliceZeroFinset j T)| ≤ \
    (∏ k ≠ j, |V k|) * |(sliceZeroFinset j (S + T))| for all d-linear forms S, T over \
    arbitrary finite fields F and finite F-vector spaces V k (d ≥ 1 via j : Fin d)."
