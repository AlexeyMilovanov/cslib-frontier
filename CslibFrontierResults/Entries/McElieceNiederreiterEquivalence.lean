/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.McEliece.WordEquivalence

/-!
# Li–Deng–Wang (1994) OW-CPA equivalence of McEliece and Niederreiter PKE
-/

register_result "mceliece-niederreiter-owcpa-equivalence" where
  title := "OW-CPA equivalence of McEliece and Niederreiter public-key encryption"
  topic := "cryptography"
  sources := [
    { paper := LiDengWang1994, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.McEliece.wordMcElieceOWCPA_iff_wordNiederreiterOWCPA
  ]
  corollaries := [
    Cslib.Crypto.Protocols.McEliece.wordNiederreiterOWCPA_of_wordMcElieceOWCPA,
    Cslib.Crypto.Protocols.McEliece.wordMcElieceOWCPA_of_wordNiederreiterOWCPA
  ]
  review := .recorded
  reviewNote := "Bibliographic metadata verified (IEEE Trans. Inf. Theory 40(1), pp. 271–273, \
    1994, doi:10.1109/18.272496); paywalled primary PDF not inspected locally, so internal \
    section/theorem locators are marked unverified pending independent source check."
  scope := "Word-level asymptotic OW-CPA equivalence between McEliece and Niederreiter PKE over \
    binary linear codes. (1) Adversary class: uniform strict-PPT Turing machines \
    (IsPPTOn (encKeyedInput encBits) encBits); both reductions mcElieceToNiederreiterWord and \
    niederreiterToMcElieceWord carry explicit uniform IsPPTOn certificates \
    (isPPTOn_mcElieceToNiederreiterWord, isPPTOn_niederreiterToMcElieceWord). (2) Randomness: \
    scheme key generation, encryption, and reductions use executable strict-PPT samplers \
    (sampleGLBits, samplePermList, sampleSubsetProgram) proven within 2⁻ᵏ total variation \
    distance of exact uniform; the concrete advantage inequalities carry an explicit \
    7 · 2⁻ᵏ additive overhead. (3) Objects proved secure vs. correct: mcElieceWordPKE and \
    niederreiterWordPKE are proved complete (mcElieceWordPKE_correct, \
    niederreiterWordPKE_correct) and strict-PPT/polytime, and the same scheme objects appear in \
    WordMcElieceOWCPA and WordNiederreiterOWCPA. (4) Quantifiers and parameters: universally \
    quantified over every WordCodeParams family (polytime dim, codim, blockLen, weight, \
    generator/parity-check matrices, and decoders); non-vacuity and falsification at constant \
    dimension k = 4 are checked via hamming7WordParams in CslibFrontierTests.Crypto.McEliece. \
    (5) Assumptions: equivalence between WordMcElieceOWCPA params and WordNiederreiterOWCPA \
    params with no auxiliary hardness assumptions. (6) Accepted deviations from textbook \
    McEliece/Niederreiter OW-CPA: (a) mcElieceWordKeyGen and niederreiterWordKeyGen mask a \
    single deterministic code (params.code κ) per security parameter κ (sampling only (S, P) or \
    (M, P)) rather than sampling a fresh secret code per key; (b) uniform strict PPT (IsPPTOn) \
    rather than algorithms whose runtime bound may fail with negligible probability; (c) \
    2⁻ᵏ-close-to-uniform samplers rather than exact uniform samplers; (d) only OW-CPA is \
    claimed (IND-CPA/CCA2 and Goppa key-indistinguishability are out of scope)."
