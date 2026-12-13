/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Languages.Electrical.DeltaSigma

/-!
# Delta-sigma modulators for fractional-N synthesis
-/

register_result "mash-noise-transfer" where
  title := "Noise transfer of the MASH 1-1-…-1 modulator"
  topic := "circuit theory"
  sources := [
    { paper := Banerjee2017,
      theorem := "Eq. 10.4 (general n-th order delta-sigma noise transfer function)",
      locator := "TI SNAA106C (5th ed., May 2017, SHA-256 2c6e9cea), Ch. 10, printed p. 75 \
        (PDF p. 81)" }
  ]
  theorems := [
    Cslib.Electrical.DeltaSigma.MASH.noise_transfer
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source and statement audit by reviewer-t1-1c-shard7 on \
    2026-12-11 at commit 6234d7e3c2 (not human review). Checked MASH.step, MASH.lastAcc, \
    MASH.lastAcc_runState_reset_lt, and MASH.noise_transfer against Banerjee2017 TI PDF \
    (https://www.ti.com/lit/ml/snaa106c/snaa106c.pdf, 497 pp., SHA-256 2c6e9cea), Ch. 10 \
    Eq. (10.4) and Table 10.3 (printed p. 75 / PDF p. 81). Historical 3-stage reference \
    MillerConley1991 (IEEE, paywalled; not inspected by reviewer-t1-1c-shard7, previously checked \
    in https://github.com/cslib-community/cslib-frontier/pull/10568#pullrequestreview-6168070912) \
    is credited in scope."
  scope := "The MASH 1-1-…-1 modulator of order k + 1 with modulus M, started from the reset \
    state (every accumulator and register zero), driven by any natural-number input sequence x. \
    The accumulators count up with no clock delays, and the output is formed by the cascade of \
    differentiators. With y the output and e n the residue of the last accumulator after cycle \
    n, M Y = X − (1 − X)^(k+1) E holds as an identity of formal power series over ℤ, that is, \
    of integer sequences with zero history; the sources state it as a z-domain relation with \
    quantization error −e / M, Banerjee for every order and Miller and Conley (MillerConley1991, \
    paywalled) for three stages. That error lies in (−1, 0] by \
    Cslib.Electrical.DeltaSigma.MASH.lastAcc_runState_reset_lt. Banerjee's sign convention for \
    the output range (Table 10.2, p. 74) is the mirror image of this one."

register_result "mash-period" where
  title := "Period of the MASH 1-1-…-1 modulator for a constant input"
  topic := "circuit theory"
  sources := [
    { paper := Banerjee2017,
      theorem := "Chapter 21 Appendix, Table 21.7 and Eqs. 21.7–21.14 (MASH modulator \
        state-return periods)",
      locator := "TI SNAA106C (5th ed., May 2017, SHA-256 2c6e9cea), Ch. 21 Appendix, printed \
        pp. 179–181 (PDF pp. 185–187)" }
  ]
  theorems := [
    Cslib.Electrical.DeltaSigma.MASH.minimalPeriod_reset,
    Cslib.Electrical.DeltaSigma.MASH.period_eq
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source and statement audit by reviewer-t1-1c-shard7 on \
    2026-12-11 at commit 6234d7e3c2 (not human review). Checked MASH.period, \
    MASH.minimalPeriod_reset, and MASH.period_eq against Banerjee2017 TI PDF \
    (https://www.ti.com/lit/ml/snaa106c/snaa106c.pdf, 497 pp., SHA-256 2c6e9cea), Ch. 21 \
    Appendix Table 21.7 and Eqs. (21.7)–(21.14) (printed pp. 179–181 / PDF pp. 185–187); extends \
    prior PR #10568 non-author review \
    (https://github.com/cslib-community/cslib-frontier/pull/10568#issuecomment-7366413124)."
  scope := "For every order k ≥ 1, modulus M > 0 and constant input F, the reset state of the \
    MASH 1-1-…-1 modulator has minimal period M' · gcd(lcm(1, …, k), M'^k) under the \
    next-state map, with M' = M / gcd(F, M); this is the period of the whole state, \
    accumulators and registers. The source tabulates orders 1 to 4 for a fraction in lowest \
    terms (period_eq spells those out); the theorem covers every order and every F. The output \
    has the same period (output_add_period); by runOutput_add_eq_iff it has no smaller positive \
    period from cycle k on, which the theorems listed here do not state themselves."
