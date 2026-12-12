/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.NOF.BNSChung
import CslibFrontier.Computability.Communication.NOF.MatrixMultiplication

/-!
# Sharp `(k - 1)`-cube BNS–Chung criterion and Raz's NOF matrix multiplication lower bound
-/

register_result "nof-bns-chung-criterion" where
  title := "Sharp (k - 1)-cube BNS–Chung discrepancy criterion and product-measure generalization"
  topic := "communication complexity"
  sources := [
    { paper := Raz2000,
      theorem := "Theorems 3.1 and 3.2",
      locator := "Preprint raz-bns-chung.pdf, §3, p. 4 (proof of Theorem 3.2 in §§4–5, pp. 4–7; \
        uniform NOF model and Lemma 2.1 in §§1–2, pp. 1–3); Computational Complexity \
        9(2):113–122, 2000" },
    { paper := Jukna2012,
      theorem := "Theorem 5.12",
      locator := "Author draft bool-V7.pdf (SHA-256 c8eef126...), §5.5, printed pp. 142–144 / \
        PDF pp. 149–151" }
  ]
  theorems := [
    Cslib.Communication.NOF.discrepancy_pi_pow_pred_le,
    Cslib.Communication.NOF.discrepancy_uniformOfFintype_pow_pred_le,
    Cslib.Communication.NOF.anchorCubeExpectation_sq_le_cubeExpectation,
    Cslib.Communication.NOF.PublicCoin.log_bound_of_anchorCubeExpectation_le,
    Cslib.Communication.NOF.Protocol.log_bound_of_anchorCubeExpectation_le
  ]
  corollaries := [
    Cslib.Communication.NOF.PublicCoin.pow_two_mul_le_anchorCubeExpectationPMF,
    Cslib.Communication.NOF.Protocol.one_le_two_pow_mul_anchorCubeExpectationPMF,
    Cslib.Communication.NOF.discrepancy_gip_pow_pred_le,
    Cslib.Communication.NOF.Protocol.le_four_pow_pred_mul_of_ecomplexityFun_gip_le,
    Cslib.Communication.NOF.PublicCoin.lt_four_pow_pred_mul_of_ecomplexityFun_gip_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet source check by coordinator-codex-edemaine at \
    cb111ce5d678ce820c1b69a6cafc189a2fdb2e7a against Raz preprint \
    (SHA-256 75a6889ba98f655ec7bf693e8833bf85b1a0c6a28dbea7818f9bf3112a1051eb, \
    §§1–3, §6 pp. 1–8) and Jukna draft bool-V7.pdf (SHA-256 c8eef126..., §§5.5–5.7 \
    pp. 142–147): \
    https://github.com/cslib-community/cslib-frontier/pull/11444#pullrequestreview-6209441605"
  scope := "Raz (2000) Theorem 3.2 (§3, p. 4; Jukna 2012 §5.5 Theorem 5.12, p. 142) proves \
    Disc(f)^(2^k) ≤ E(f) for the uniform distribution over X₁ × ... × Xₖ, and Raz Theorem 3.1 \
    (§3, p. 4, via Lemma 2.1) derives C_{1/2 - ε}(f) = Ω(2^(-k) log₂(1 / E(f)) + log₂ ε) for \
    public-coin NOF protocols with worst-case per-input error at most 1/2 - ε (historically \
    crediting Chung 1990 and Babai–Nisan–Szegedy 1992, whose primary PDFs were not inspected). \
    NOF.BNSChung strictly strengthens both statements in two ways by holding an anchor player i₀ \
    un-doubled (for any k ≥ 1 witnessed by i₀ : ι): (1) it halves the cube exponent from 2^k to \
    2^(k - 1) under the uniform distribution (discrepancy_uniformOfFintype_pow_pred_le, strictly \
    stronger than Cslib.Communication.NOF.discrepancy_uniformOfFintype_pow_le via \
    anchorCubeExpectation_sq_le_cubeExpectation) and yields explicit-constant non-asymptotic \
    public-coin and deterministic bounds (PublicCoin.log_bound_of_anchorCubeExpectation_le, \
    Protocol.log_bound_of_anchorCubeExpectation_le); (2) discrepancy_pi_pow_pred_le, \
    PublicCoin.pow_two_mul_le_anchorCubeExpectationPMF, and \
    Protocol.one_le_two_pow_mul_anchorCubeExpectationPMF generalize the uniform measure \
    (PMF.uniformOfFintype) to arbitrary finite product measures PMF.pi ν. Lean models shared \
    randomness by a PMF on deterministic ViewProtocol trees with a \
    depth bound on its support and takes the answer from a public leaf label rather than the \
    final transmitted bit; any source protocol embeds at its original bit budget, so lower \
    bounds transfer. Corollaries improve the existing explicit Lean NOF.gip lower bounds by a \
    factor of two to n ≤ 4^(k - 1) * c (deterministic) and n < 4^(k - 1) * (c + 2) \
    (public-coin error 1/3, [Nonempty ι]), while Jukna §5.6 Theorem 5.15 states an asymptotic \
    deterministic bound."

register_result "nof-matrix-multiplication-lower-bound" where
  title := "Raz's Ω(m / 2^k) multiparty NOF communication lower bound for GF(2) matrix \
    multiplication"
  topic := "communication complexity"
  sources := [
    { paper := Raz2000,
      theorem := "Section 6 and Theorem 3.1",
      locator := "Preprint raz-bns-chung.pdf, §6 (Example: Matrix Multiplication), pp. 7–8, \
        applying §3 Theorem 3.1, p. 4 (public-coin model §1, pp. 1–2); Computational Complexity \
        9(2):113–122, 2000" },
    { paper := Jukna2012,
      theorem := "Theorem 5.17 and Lemma 5.18",
      locator := "Author draft bool-V7.pdf (SHA-256 c8eef126...), §5.7, printed pp. 146–147 / \
        PDF pp. 153–154" }
  ]
  theorems := [
    Cslib.Communication.NOF.anchorCubeExpectation_nofMatMul,
    Cslib.Communication.NOF.anchorCubeExpectation_nofMatMul_le,
    Cslib.Communication.NOF.PublicCoin.log_bound_of_ecomplexityFun_nofMatMul_le,
    Cslib.Communication.NOF.PublicCoin.lt_of_ecomplexityFun_nofMatMul_le,
    Cslib.Communication.NOF.PublicCoin.lt_two_pow_mul_of_ecomplexityFun_nofMatMul_le,
    Cslib.Communication.NOF.Protocol.le_of_ecomplexityFun_nofMatMul_le,
    Cslib.Communication.NOF.Protocol.le_two_pow_mul_of_ecomplexityFun_nofMatMul_le
  ]
  corollaries := [
    Cslib.Communication.NOF.discrepancy_nofMatMul_pow_le,
    Cslib.Communication.NOF.PublicCoin.pow_le_of_ecomplexityFun_nofMatMul_le,
    Cslib.Communication.NOF.Protocol.log_bound_of_ecomplexityFun_nofMatMul_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet source check by coordinator-codex-edemaine at \
    cb111ce5d678ce820c1b69a6cafc189a2fdb2e7a against Raz preprint \
    (SHA-256 75a6889ba98f655ec7bf693e8833bf85b1a0c6a28dbea7818f9bf3112a1051eb, \
    §§1–3, §6 pp. 1–8) and Jukna draft bool-V7.pdf (SHA-256 c8eef126..., §§5.5–5.7 \
    pp. 142–147): \
    https://github.com/cslib-community/cslib-frontier/pull/11444#pullrequestreview-6209441605"
  scope := "Raz (2000) §6 (pp. 7–8) defines F(x₁, ..., xₖ) = (x₁ · ... · xₖ)₁,₁ as the \
    upper-left entry of the product of k n×n matrices over GF(2), proves E(f) = p_{k - 1} ≤ \
    (k - 1) 2^(-n) (also Jukna 2012 §5.7 Lemma 5.18, pp. 146–147), and applies Theorem 3.1 \
    (§3, p. 4) to conclude the public-coin NOF bound C_{1/4}(f) = Ω(n / 2^k) (Jukna Theorem 5.17 \
    gives deterministic c_k(F) = Ω(n / 2^k)). Lean's NOF.nofMatMul i j generalizes Raz's \
    upper-left entry to any fixed entry (i, j : Fin m × Fin m) of k m×m Boolean matrices \
    (i = 0, j = 0 recovers Raz §6), and proves the exact (k - 1)-cube expectation \
    1 - (1 - 2^(-m))^(k - 1) ≤ (k - 1) / 2^m with anchor player 0 (k ≥ 1). \
    NOF.PublicCoin.ecomplexityFun ε f models shared randomness as a PMF on deterministic \
    ViewProtocol trees with depth bounded on its support, worst-case per-input error at most ε \
    (matching Raz §1, p. 2), and output read from a public leaf label (embedding source \
    final-bit protocols at their original cost, so lower bounds transfer). \
    PublicCoin.log_bound_of_ecomplexityFun_nofMatMul_le holds for every k ≥ 2 and every error \
    1/2 - γ (γ > 0, including Raz's ε = 1/4 at γ = 1/4), giving \
    (m - log₂(k - 1)) / 2^(k - 1) - log₂(1 / (2γ)) ≤ c with the sharper 2^(k - 1) denominator. \
    PublicCoin.lt_of_ecomplexityFun_nofMatMul_le and \
    PublicCoin.lt_two_pow_mul_of_ecomplexityFun_nofMatMul_le specialize to error 1/3 (γ = 1/6, \
    strictly stronger as a lower bound than error 1/4 by error monotonicity \
    ViewProtocol.PublicCoin.ecomplexity_anti), giving m < 2^(k - 1) * (c + 2) + ⌈log₂(k - 1)⌉ \
    and m < 2^k * (c + 2) for k ≥ 2; \
    Protocol.le_of_ecomplexityFun_nofMatMul_le and \
    Protocol.le_two_pow_mul_of_ecomplexityFun_nofMatMul_le give the deterministic counterparts \
    m ≤ 2^(k - 1) * c + ⌈log₂(k - 1)⌉ and m ≤ 2^k * c for k ≥ 2."
