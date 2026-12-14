/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.MarkovChain.Ising

/-!
# Collected results: high-temperature rapid mixing for Ising model Glauber dynamics
-/

register_result "markov-ising-glauber-high-temp-mixing" where
  title := "High-temperature rapid mixing and detailed balance for Ising model Glauber dynamics"
  topic := "probability"
  sources := [
    { paper := LevinPeres2017,
      theorem := "Theorem 15.1(i)–(ii) ((15.3)–(15.4), (15.6)–(15.7)) and Lemma 15.3 \
        (upper-bound halves of (15.8)–(15.9))",
      locator := "2nd ed., Section 3.3.5 ((3.8)–(3.12), printed pp. 44–45 / PDF pp. 60–61), \
        Theorem 14.6 (printed p. 203 / PDF p. 219), Corollary 14.8 (printed p. 204 / PDF p. 220), \
        and Chapter 15 ((15.1), Theorem 15.1(i)–(ii), Lemma 15.3, printed pp. 215–217 / PDF \
        pp. 231–233)" }
  ]
  theorems := [
    Cslib.Probability.MarkovChain.mixingTime_glauberIsing_le,
    Cslib.Probability.MarkovChain.distToStationary_glauberIsing_le,
    Cslib.Probability.MarkovChain.mixingTime_glauberIsing_le_of_even_degree,
    Cslib.Probability.MarkovChain.distToStationary_glauberIsing_le_of_even_degree,
    Cslib.Probability.MarkovChain.isReversible_glauberIsing
  ]
  corollaries := [
    Cslib.Probability.MarkovChain.isStationary_glauberIsing,
    Cslib.Probability.MarkovChain.tanh_sub_tanh_le_two_mul_tanh,
    Cslib.Probability.MarkovChain.tanh_sub_tanh_le_tanh_two_mul
  ]
  review := .recorded
  scope := "Single-site heat-bath Glauber dynamics (glauberIsing) for the Ising model Gibbs \
    distribution (isingGibbs) on any nonempty finite SimpleGraph V with n = |V| vertices and \
    maximum degree Δ. Uses the positive alignment sum isingEnergy G σ = ∑_{{u, v} ∈ E} σ(u) σ(v) \
    = -H(σ) matching Chapter 15 (p. 215) and yielding the exact Gibbs law of Section 3.3.5 \
    (3.9)–(3.10). Reversibility (isReversible_glauberIsing) and stationarity \
    (isStationary_glauberIsing) hold for all β : ℝ. For 0 ≤ β, proves the path-coupling distance \
    bounds (15.3) and (15.6) unconditionally in Δ, and the mixing-time upper bounds (15.4) (when \
    Δ tanh β < 1) and (15.7) (when every vertex has even degree and (Δ / 2) tanh (2 β) < 1) in \
    ℕ∞-valued mixingTime for all ε > 0. The relaxation-time bounds (15.2) t_rel ≤ n / c(β) and \
    (15.5) t_rel ≤ n / c_e(β) of Theorem 15.1 are omitted here. For Lemma 15.3, \
    tanh_sub_tanh_le_two_mul_tanh and tanh_sub_tanh_le_tanh_two_mul prove the upper-bound halves \
    of (15.8)–(15.9) (generalizing odd integers in (15.9) to all real |x| ≥ 1). Non-algorithmic \
    (standard Lean axioms only)."
