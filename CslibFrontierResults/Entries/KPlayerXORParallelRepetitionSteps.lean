/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.KPlayerXOR.CommutingEmbedding
import CslibFrontier.Computability.PCP.KPlayerXOR.Gluing

/-!
# Collected results: Intermediate commuting-embedding and gluing steps for `k`-player XOR games
-/

register_result "kplayer-xor-commuting-embedding-step" where
  title := "Braverman–Minzer intermediate step: BLR-trick, absence of commuting embeddings, and \
    existence of free-group ordered contradictions for k-player XOR games"
  topic := "nonlocal games"
  sources := [
    { paper := BravermanMinzer2026,
      theorem := "Section 1.3.3 Lemma 1.7, Section 2.2 Lemma 2.3 (forward direction), and \
        Section 4 Claim 4.2",
      locator := "arXiv:2610.30455v1 (2026-10-21), §1.3.3 p. 7, §2.1 pp. 7–9, §2.2 pp. 9–10, \
        §4 p. 14" }
  ]
  theorems := [
    Cslib.PCP.GeneralizedXORGame.no_commutingEmbedding_blr_of_value_lt_one
  ]
  corollaries := [
    Cslib.PCP.GeneralizedXORGame.powValue_le_powValue_blr,
    Cslib.PCP.GeneralizedXORGame.exists_orderedContradiction_of_no_commutingEmbedding
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author audit by reviewer-t1-1c-shard6 on 2026-12-11. Checked \
    opened definitions (GeneralizedXORGame, CommutingEmbedding, OrderedContradiction, blr) and \
    all 3 registered theorems across KPlayerXOR/CommutingEmbedding.lean and \
    KPlayerXOR/CommutingEmbedding/{OrderedContradiction,BLR}.lean against open-access \
    BravermanMinzer2026 arXiv:2610.30455v1 (https://arxiv.org/pdf/2610.30455v1.pdf, SHA-256 \
    a4654cf7f8396906, pp. 7–10 & 14); accepted algebraic generalization from Hilbert-space \
    unitaries (Def. 1.6) to invertible complex linear operators; agent review is not human review."
  scope := "Intermediate step toward parallel repetition for k-player XOR games over prime fields \
    𝔽_p (BravermanMinzer2026, using Defs. 1.6 & 2.1–2.2), not yet the assembled \
    parallel-repetition decay theorem, which remains open (#12075). Formalizes the k → 2k \
    BLR-trick game transformation \
    Φ ↦ Φ.blr, repetition monotonicity Φ.powValue n ≤ Φ.blr.powValue n, the absence of complex \
    commuting-operator embeddings for Φ.blr whenever Φ.value < 1, and the passage from no \
    commuting embedding to a finite-length free-group OrderedContradiction via an induced \
    monomial representation (forward implication of Lemma 2.3). CommutingEmbedding quantifies \
    over invertible linear operators on arbitrary complex vector spaces V rather than \
    Hilbert-space unitaries (Def. 1.6 of arXiv:2610.30455v1), strengthening \
    no_commutingEmbedding_blr_of_value_lt_one algebraically."

register_result "kplayer-xor-gluing-decay-step" where
  title := "Braverman–Minzer intermediate step: game gluing, tensorized Cauchy–Schwarz, and \
    exponential tensor-bias decay from ordered contradictions"
  topic := "nonlocal games"
  sources := [
    { paper := BravermanMinzer2026,
      theorem := "Section 3.1 Lemma 3.1 and Section 3.3 Lemma 3.5 (all-nonzero character core)",
      locator := "arXiv:2610.30455v1 (2026-10-21), §3.1 pp. 10–11 (Lem. 3.1 p. 11), §3.3 p. 13" }
  ]
  theorems := [
    Cslib.PCP.GeneralizedXORGame.exists_tensorBias_decay_of_orderedContradiction
  ]
  corollaries := [
    Cslib.PCP.GeneralizedXORGame.norm_tensorBias_sq_le_glue,
    Cslib.PCP.GeneralizedXORGame.mem_support_glue_iff,
    Cslib.PCP.GeneralizedXORGame.norm_tensorBias_le_of_isEmpty
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author audit by reviewer-t1-1c-shard6 on 2026-12-11. Checked \
    opened definitions (GeneralizedXORGame, glue, tensorBias, OrderedContradiction) and all 4 \
    registered theorems across KPlayerXOR/Gluing.lean and KPlayerXOR/Gluing/Operation.lean (with \
    KPlayerXOR/Gluing/ReadingSequence.lean used internally) against open-access \
    BravermanMinzer2026 arXiv:2610.30455v1 (https://arxiv.org/pdf/2610.30455v1.pdf, SHA-256 \
    a4654cf7f8396906, §3.1 pp. 10–11 & §3.3 p. 13; §3.2 Def. 3.2 & Lems. 3.3–3.4 pp. 11–13 \
    used internally); agent review is not human review."
  scope := "Intermediate step toward parallel repetition for k-player XOR games over prime fields \
    𝔽_p (BravermanMinzer2026), not yet the assembled parallel-repetition decay theorem, which \
    remains open (#12075). Defines \
    the gluing operation Φ ↦ Φ.glue I on 2(k - |I|) players, proves the tensorized Cauchy–Schwarz \
    inequality ‖Φ.tensorBias a F‖ ^ 2 ≤ ‖(Φ.glue I).tensorBias a (glueStrat I F)‖, and proves via \
    well-founded induction on lexicographic reading sequences (BravermanMinzer2026 §3.2 Def. 3.2 \
    & Lems. 3.3–3.4 internally) that every OrderedContradiction for Φ on a nonempty player set \
    yields ρ ∈ [0, 1) with ‖Φ.tensorBias a F‖ ≤ ρ ^ Fintype.card α for every finite index set α, \
    all-nonzero character vector (∀ r : α, a r ≠ 0), and 1-bounded F (the all-nonzero-coordinates \
    core of Lemma 3.5, from which mixed zero/nonzero vectors with ≥ d nonzero coordinates follow \
    by conditioning on zero coordinates)."
