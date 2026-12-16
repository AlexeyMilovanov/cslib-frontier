/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.LWE.AdaptiveHybrids.Distinguisher

/-!
# Collected results: adaptive-hybrids unknown-noise-rate distinguisher (eq. (3.2) and Lemma 3.6)
-/

register_result "lwe-adaptive-hybrids-distinguisher" where
  title := "Adaptive-hybrids unknown-noise-rate distinguisher, acceptance Lipschitz bound, and \
    Lemma 3.6"
  topic := "cryptography"
  sources := [
    { paper := AnthropicLattices2026P04,
      theorem := "Equation (3.2) and Lemma 3.6",
      locator := "Section 1.1, Definition 1.1(c)–(d), p. 2; Section 2.1, p. 8; Section 3, p. 11; \
        Section 3.1, Definition 3.1(b)–(c) and Lemma 3.2(a)–(b), p. 12; Section 3.2, Definition \
        3.5, equation (3.2), and Lemma 3.6, p. 14" }
  ]
  theorems := [
    Cslib.Crypto.LWE.AdaptiveHybrids.DistinguisherParams.abs_acceptProb_sub_le,
    Cslib.Crypto.LWE.AdaptiveHybrids.DistinguisherParams.acceptProb_map_actSample,
    Cslib.Crypto.LWE.AdaptiveHybrids.DistinguisherParams.acceptProb_uniformSample_le,
    Cslib.Crypto.LWE.AdaptiveHybrids.DistinguisherParams.le_acceptProb_topHybrid
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by w5-verifier on 2026-12-15 at \
    2d81816570f719a01aade2435d17ed00ea318944 against pinned PDF \
    lattices/papers/04-pke-from-gapsvp-classical.pdf (SHA-256 \
    a3722f255c79b4c4e604e0e5ec00971e133239b9bf83c14ed4bf6beb1bb38968; \
    https://github.com/cslib-community/cslib-frontier/pull/16788#issuecomment-7749255822). \
    Verified locators: §1.1 Def. 1.1(c)–(d) (p. 2), §2.1 (p. 8), §3 (p. 11), §3.1 Def. \
    3.1(b)–(c) and Lemma 3.2(a)–(b) (p. 12), and §3.2 Def. 3.5, eq. (3.2), and Lemma 3.6 \
    (p. 14); printed pages equal PDF pages. Opened tvDist_roundedLWE_le, widthGaussian_conv, \
    addGaussianNoise, addGaussianNoise_map_actSample, addGaussianNoise_uniformSample, \
    addGaussianNoise_topHybrid, StatelessOracle, StatelessOracle.advantage, DistinguisherParams \
    (cs, rs, ms, Query, Place, Call, frac, Accepts, queryLaw, callProb, distinguishProb, \
    acceptProb, queries), acceptProb_eq_pmf, tvDist_prod_le, tvDist_pi_le, and supporting \
    Rerand, Round, ProdMap, TotalVariation, DistanceAndSubspace, Concentration, and PMF \
    definitions."
  scope := "Distributional and information-theoretic formalization of Paper 4 Section 3.2 over a \
    fixed basis identification Hom(Lambda, ZMod q) with (Fin n -> ZMod q), AddCircle (q : ℝ), \
    and fixed rounding round / roundModQ. StatelessOracle P.Query models stateless oracles with \
    acceptance probability 0 ≤ pr x ≤ 1 without PPT or circuit complexity bounds, and \
    acceptProb marginalizes per-call Bernoulli probabilities (PMF.coin / PMF.pi) over exact \
    widthGaussian noise without proving the runtime bound m_* ≤ C (m p)^4. Mathlib tvDist has \
    full L1 range [0, 2], so tvDist / 2 matches Paper 4 half-L1 statistical distance. \
    abs_acceptProb_sub_le proves the first assertion of eq. (3.2); acceptProb_map_actSample \
    proves right-action invariance under E ∈ BlockUnitri P.k P.n P.q (Section 3.2 prose, p. 14) \
    rather than Wishart hybrid invariance acc(R_j(Lambda, S_z Omega S_z^T)) = acc(R_j(Lambda, \
    Omega)), which stays deferred alongside R_j(Lambda, Omega) and Lemma 3.3 under #16720. \
    Parameters relax Section 3 preamble (1 ≤ n, α > 0 without α < 1 or α q >= 2^(n/2); \
    0 ≤ Omega ≤ (α q)^2 in le_acceptProb_topHybrid including Omega = 0; no advantage \
    assumption in acceptProb_uniformSample_le). Accompanying helpers tvDist_roundedLWE_le, \
    widthGaussian_conv, addGaussianNoise_map_actSample, addGaussianNoise_uniformSample, \
    addGaussianNoise_topHybrid, acceptProb_eq_pmf, tvDist_prod_le, and tvDist_pi_le live in \
    Distinguisher.lean and TotalVariation/Prod.lean outside this theorem list."
