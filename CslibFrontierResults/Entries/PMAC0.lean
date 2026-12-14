/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Primitives.PRF.PMAC0.Security

/-!
# Collected results for PMAC0
-/

register_result "pmac0-word-prf" where
  title := "PMAC0 word PRF security with deterministic parameter schedules"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := "Theorem 6.11",
      locator := "v0.6, §6.11, printed p. 244 (PDF p. 260), equation (6.28), and §7.3.3, p. 266" }
  ]
  theorems := [
    Cslib.Crypto.PRF.pmac0Word_indistinguishable,
    Cslib.Crypto.PRF.advantage_pmac0RealWordGame_le
  ]
  scope := "Strict oracle-PPT word tests start with empty auxiliary input. The prime, block cap, \
    and residue encoding width follow deterministic polynomial-time schedules from unary n. \
    The prime schedule is assumed to have negligible reciprocal, and the digest space also \
    has negligible reciprocal cardinality. The two \
    PRF keys are independent uniform n-bit words. Bounded fair-bit sampling uses p.size + n \
    bits for the mask before reduction modulo p. The pointwise bound adds 2⁻ⁿ for that sampler \
    and uses exact unordered pair counts for tagged calls and raw queries. The inner comparison \
    uses the fixed-width PRF games, which agree with the residue-domain games on the reduction's \
    queries. The ideal output has the scheduled width. Both word games admit the empty message \
    and return the empty word on malformed queries."
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent reviewer-jetski-a29a-12605-r2 checked \
    Boneh–Shoup v0.6, Definitions 2.8–2.9, 4.2 and 4.4, Attack Game 4.2, §6.11 and §7.3.3. \
    The independent source check in PR #12605 records the accepted model deviations \
    (https://github.com/cslib-community/cslib-frontier/pull/12605#issuecomment-7523146889)."
