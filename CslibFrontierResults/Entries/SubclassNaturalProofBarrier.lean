/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.SubclassBarrier

/-!
# Subclass natural-proofs barriers and the `AC⁰` escape

Result registry entry accompanying `NaturalProof/SubclassBarrier.lean`.
-/

register_result "ac0-natural-proof-and-no-exp-secure-prf" where
  title := "No-constant-restriction is P/poly-natural and useful against AC⁰, ruling out \
    exponentially secure keyed families in AC⁰"
  topic := "circuit complexity"
  sources := [
    { paper := RazborovRudich1997,
      theorem := "§2 (Γ-natural vs. Λ), §3.1 (AC⁰ parity via constant restrictions), \
        keyed-family distinguisher step of §4 Theorem 4.1 (not Theorem 4.1 itself)",
      locator := "ECCC TR94-010 (preprint), pp. 2–5, 12–14" },
    { paper := AroraBarak07,
      theorem := "Definition 22.4, Example 22.5, Theorem 22.9, Exercise §2; Lemma 13.2",
      locator := "§13.1 pp. 235–238, §22.2–22.3 pp. 439–443 (2007-01-08 web draft)" },
    { paper := Hastad1986,
      theorem := "Main Lemma, Stronger Main Lemma, Theorems 1–2 (switching-lemma collapse)",
      locator := "Author JAI Press 1989 PDF (largesmalldepth.pdf), §3 pp. 5–6, §4 pp. 9–10" },
    { paper := LinialMansourNisan1993,
      theorem := "Lemma 13 (no pseudorandom function generators in AC⁰, for comparison)",
      locator := "Author HUJI JACM PDF (lmn.pdf), §5.3 p. 618" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.not_isUseful_constDepth_of_isNatural,
    Cslib.Circuits.Boolean.truthTableLanguage_noConstantRestriction_mem_PPoly,
    Cslib.Circuits.Boolean.isLarge_noConstantRestriction,
    Cslib.Circuits.Boolean.isNatural_PPoly_noConstantRestriction,
    Cslib.Circuits.Boolean.Unbounded.exists_constant_restriction_of_computes,
    Cslib.Circuits.Boolean.isUseful_AC0_noConstantRestriction,
    Cslib.Circuits.Boolean.isNatural_and_isUseful_AC0_noConstantRestriction_log,
    Cslib.Circuits.Boolean.not_isExponentiallySecure_of_AC0
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a (not human review). \
    Verified open-access manuscripts: ECCC TR94-010 for RazborovRudich1997 (SHA-256 f1eec214, \
    §2 pp. 2–4, §3.1 p. 5, §4 pp. 12–14), 2007-01-08 web draft for AroraBarak07 (SHA-256 \
    da088178, §13.1 Lemma 13.2 pp. 235–238, §22.2–22.3 Def. 22.4 / Ex. 22.5 / Thm. 22.9 / Ex. §2 \
    pp. 439–443), author JAI Press 1989 PDF largesmalldepth.pdf for Hastad1986 (SHA-256 49bf8033, \
    §3–4 pp. 5–10), and author HUJI JACM PDF for LinialMansourNisan1993 (SHA-256 63759bd9, §5.3 \
    Lemma 13 p. 618). Paywalled JCSS 55(1):24–35 and STOC 1986 pp. 6–20 are unverified. \
    Non-vacuity witnesses verified in \
    CslibFrontierTests/Computability/Circuit/Boolean/NaturalProof/SubclassBarrier.lean."
  scope := "Generalizes the keyed-family distinguisher step of Razborov–Rudich to arbitrary \
    classes Λ (not_isUseful_of_isNatural in NaturalProof.lean) and ConstDepth I \
    (not_isUseful_constDepth_of_isNatural), and proves unconditionally that \
    noConstantRestriction (fun n => Nat.log 2 n + 3) is P/poly-natural and useful against all of \
    AC⁰ (ConstDepth Unbounded.interpretation), ruling out IsExponentiallySecure keyed families \
    computed by fixed-depth polynomial-size AC⁰ circuits (resistance against 2 ^ (c n)-gate \
    full-truth-table De Morgan circuit distinguishers with advantage ≤ 2 ^ (-c n); weaker than \
    the Linial–Mansour–Nisan 2-query PPT distinguisher via low average sensitivity in §5.3 \
    Lemma 13). Razborov–Rudich Theorem 4.1 itself is not formalized: the security hypothesis is \
    the library's IsExponentiallySecure, not the paper's pseudorandom-generator assumption \
    (#12166)."
