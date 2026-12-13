/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.BranchingProgram.ExtractorLearningLowerBound

/-! # Raz parity-learning memory-sample lower bound -/

register_result "raz-parity-learning-memory-sample-lower-bound" where
  title := "Raz Ω(n²)-memory vs. 2^Ω(n)-sample lower bound for parity learning on read-once \
    branching programs"
  topic := "statistical learning"
  sources := [
    { paper := Raz2018,
      theorem := "Theorem 1 (fixed-constant specialization c = 1/400, α = 1/40)",
      locator := "§1.4, p. 4 (arXiv:1602.05161v1)" },
    { paper := GargRazTal2018,
      theorem := "Theorem 1 and Definition 2.1 (applied to inner product modulo two)",
      locator := "§2 p. 6 and §4 pp. 8–19 (arXiv:1708.02639v1)" }
  ]
  theorems := [
    Cslib.BranchingPrograms.Learning.IsSecondMomentExtractor.toL2Extractor,
    Cslib.BranchingPrograms.Learning.isSecondMomentExtractor_dotProduct,
    Cslib.BranchingPrograms.Learning.learningSuccProb_le_two_pow_div_card,
    Cslib.BranchingPrograms.Learning.parityLearning_memory_sample_lower_bound,
    Cslib.BranchingPrograms.Learning.readOnceProgram_parityLearning_lower_bound
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit eced5af688 by reviewer-t1-1c-wave2a (agent review, \
    not human review) against Raz 2018 arXiv:1602.05161v1 (SHA-256 423b78cb, §1.4 Thm. 1 p. 4), \
    Garg–Raz–Tal 2018 arXiv:1708.02639v1 (SHA-256 bbc1848f, §2 Def. 2.1 p. 6, §4 pp. 8–19; \
    published JACM and STOC pagination unverified), and all 6 Lean declarations; dropped \
    unformalized Raz Theorem 2 from sources. The #11937 change re-derives \
    parityLearning_memory_sample_lower_bound from learningSuccProb_le_of_isL2Extractor and removes \
    the superseded learningSuccProb_le_of_isSecondMomentExtractor; the statements of the remaining \
    5 declarations are unchanged."
  scope := "Proves a fixed-constant (c = 1 / 400, α = 1 / 40) specialization of Raz's Theorem 1 \
    for all n : ℕ: every sample-level read-once branching program \
    P : ReadOnceProgram m S (BitString n × Bool) (parityLearning_memory_sample_lower_bound) or \
    bit-by-bit read-once program P : ReadOnceProgram (m * (n + 1)) S Bool \
    (readOnceProgram_parityLearning_lower_bound) recovering a uniform parity secret \
    x : BitString n with success probability strictly exceeding 2 ^ (-n / 40) requires either \
    width |S| ≥ 2 ^ (n² / 400) or sample count m ≥ 2 ^ (n / 40). Does not formalize the full \
    c < 1 / 20 range or the affine-subspace strengthening of Raz Theorem 2. For 100 ≤ n it is \
    derived from the three-parameter Garg–Raz–Tal Theorem 1 bound \
    learningSuccProb_le_of_isL2Extractor (registered as \
    garg-raz-tal-l2-extractor-learning-lower-bound) via the Parseval second-moment bound \
    isSecondMomentExtractor_dotProduct and the Markov bridge IsSecondMomentExtractor.toL2Extractor \
    (learningSuccProb, IsL2Extractor, and IsSecondMomentExtractor require [Nonempty A] and \
    [Nonempty X] so division by Fintype.card never hits 0 / 0, and BitString n is nonempty for \
    all n : ℕ)."
