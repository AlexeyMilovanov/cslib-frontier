/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.PP.AllenderTC0

/-!
# Allender's unconditional separation `PP ⊄ DLOGTIME-uniform TC⁰`
-/

register_result "allender-pp-not-in-dlogtime-uniform-tc0" where
  title := "Allender's separation: PP is not contained in DLOGTIME-uniform TC⁰"
  topic := "circuit complexity"
  sources := [
    { paper := Allender1999,
      theorem := "Proposition 3 and Section 6 (polynomial-size special case of Theorem 4)",
      locator := "CJTCS 1999(7) (6 August 1999), §2 Prop. 3 pp. 8–9, §6 p. 13; \
        Theorem 4 (of which §6 is the polynomial-size case) at §1.2 p. 6 and §5 pp. 12–13" }
  ]
  theorems := [
    Cslib.Complexity.not_PP_subset_DLOGTIMEUniformTC0,
    Cslib.Complexity.exists_mem_CountingLevel_of_mem_PEXP_of_PP_subset_DLOGTIMEUniformTC0,
    Cslib.Complexity.exists_mem_CountingLevel_of_expPadWord_mem_DLOGTIMEUniformTC0,
    Cslib.Complexity.CountingLevel_subset_PPolyOn_of_PP_subset_PPolyOn,
    Cslib.Complexity.MAEXP_subset_PEXP
  ]
  corollaries := [
    Cslib.Complexity.PPWithOracle_subset_PPolyOn_of_PP_subset_PPolyOn,
    Cslib.Complexity.exists_expPadWord_image_mem_PP_of_mem_PEXP,
    Cslib.Circuits.Boolean.majority_mem_DLOGTIMEUniformTC0,
    Cslib.Circuits.Boolean.DLOGTIMEUniformTC0_subset_PPoly
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent primary-source check by up-srccheck-allender \
    against Allender1999 open-access CJTCS 1999(7) PDF (6 August 1999, SHA-256 3e29ba0a); \
    auxiliary papers BarringtonImmermanStraubing1990, BuhrmanFortnowThierauf1998, \
    Vereshchagin1992, and Vollmer1999 were not fetched and are omitted from sources; agent \
    review is not human review."
  scope := "Polynomial-size separation ¬ PP encBits ⊆ DLOGTIMEUniformTC0 (Allender 1999 \
    §6 p. 13, special case of Theorem 4), proved via PP ⊆ P/poly → CountingLevel d ⊆ P/poly \
    (Meyer's sparse-oracle characterization), MAEXP ⊆ PEXP (using 2 ^ n ^ k clocks and \
    ArthurMerlin.expPadWord), exponential-padding simulation of DLOGTIMEUniformTC0 into \
    CountingLevel (2 * d + 1), and not_MAEXP_subset_PPolyOn. DLOGTIMEUniformTC0 uses \
    constant-depth, polynomially bounded size and fan-in Unbounded.extSignature circuits (not, \
    and, or, maj) whose binary-encoded directConnectionLanguage (tags for output wire, gate \
    kind, and indexed child wire slot) lies in DTIME encTC0DCLQuery id. PP uses strict \
    majority (> 1/2). Not formalized: subexponential TC⁰(t(n)) bounds (t^(k)(n) = o(2^n)), \
    the permanent lower bound (Corollary 1), or C=P / CH diagonalization (Theorem 3)."
