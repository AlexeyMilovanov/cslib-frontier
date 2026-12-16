/-
Copyright (c) 2026 Samuel Schlesinger, Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Alexey Milovanov
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.OneWay.LiuPass

/-! # Liu–Pass: one-way functions and exact hardness of `K^t` for some polynomial clock -/

register_result "liu-pass-exact-hardness" where
  title := "Liu–Pass equivalence of one-way functions and exact hardness for some polynomial clock"
  topic := "meta-complexity"
  sources := [
    { paper := LiuPass2020, theorem := "Theorem 3.1(a) iff (b)",
      locator := "Section 3, p. 9 of arXiv:2009.11514v1" }
  ]
  theorems := [
    Cslib.Crypto.exists_oneWay_iff_exists_mildlyHardOnAverage_timeBoundedNat,
    Cslib.Crypto.exists_oneWay_iff_exists_mildlyHardOnAverageENat_timeBounded
  ]
  scope := "One-way functions on bit strings exist iff there is a natural-coefficient polynomial \
    clock p with p(n) >= n+1 for which multi-tape K^p is mildly hard on average against uniform \
    strict PPT heuristics. The ENat version is a corollary. The source requires a positive \
    polynomial clock and uses single-tape descriptions (§2.2, p. 8). Here n+1 steps suffice to \
    copy the input to global output, ensuring finite K^p."
  review := .agentReviewed
  reviewNote := "Claude Opus 5.5 agent, a fresh session in a separate context and not an author, \
    checked the statements and the definitions they name against arXiv:2009.11514v1 \
    (Theorem 3.1 (a) iff (b), §3, p. 9; §2, pp. 7–8) in review of #17951."
