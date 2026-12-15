/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo
import CslibFrontier.Computability.Circuit.Arithmetic.PIT.CoRP
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Verification

/-! # The Kabanets–Impagliazzo derandomization-to-circuit-lower-bounds theorem -/

open Cslib.Circuits.Arithmetic in
register_result "kabanets-impagliazzo" where
  title := "Kabanets–Impagliazzo (restricted model): division-free PIT derandomization and \
    BPP = P imply NEXP ⊄ P/poly or permanent bit-size lower bounds"
  topic := "circuit complexity"
  sources := [
    { paper := KabanetsImpagliazzo2004, theorem := unverified, locator := unverified },
    { paper := AroraBarak07, theorem := unverified, locator := unverified },
    { paper := AroraBarak09, theorem := unverified, locator := unverified }
  ]
  theorems := [
    kabanets_impagliazzo_of_BPP_eq_P,
    kabanets_impagliazzo_of_coRP_subset_NP,
    kabanets_impagliazzo_of_coRP_subset_NSUBEXP,
    kabanets_impagliazzo_of_IntPIT_mem_NSUBEXP,
    kabanets_impagliazzo_of_PIT_mem_NSUBEXP,
    kabanets_impagliazzo_of_IntPIT_mem_NP,
    kabanets_impagliazzo_of_PIT_mem_NP,
    kabanets_impagliazzo_of_IntPIT_mem_P,
    kabanets_impagliazzo_of_PITInP
  ]
  corollaries := [
    PIT_mem_coRP,
    IntPIT_mem_coRP,
    image_PIT_mem_coRP,
    PITInP_of_coRP_subset_P,
    exists_NEXP_notMem_PPoly_of_bitGraph_mem_NP_inter_coNP,
    exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP,
    bitGraph_zeroOnePermanent_mem_NP,
    bitGraph_zeroOnePermanent_mem_coNP,
    PWithOracle_bitGraph_zeroOnePermanent_subset,
    bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP,
    compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP,
    bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits,
    compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits
  ]
  scope := "Restricted-model coverage (division-free circuits, binary constant bit-size bounds, \
    and 0/1 permanent bit graph; full circuit-model and oracle bridges remain open). Combines \
    NEXP ⊆ P/poly ⇒ NEXP = MA ⊆ PH ⊆ P^{bitGraph ZeroOnePermanent} with oracle lowness \
    (P^{NP ∩ coNP} ⊆ NP and P^{NSUBEXP ∩ coNSUBEXP} ⊆ NSUBEXP), NEXP ⊄ NSUBEXP, Laplace-expansion \
    verification of the 0/1 permanent, and randomized modular Schwartz–Zippel identity testing \
    (PIT_mem_coRP, IntPIT_mem_coRP, and image_PIT_mem_coRP via a strict polynomial-time partial \
    decoder for encRatArithCircuit 1). Formal PIT and IntPIT restrict to single-output \
    division-free rational and integer circuits with binary constant encodings, and permanent \
    verification (PWithOracle_bitGraph_zeroOnePermanent_subset and subexponential variants) starts \
    from bit access to the 0/1 permanent (bitGraph encBoolTable ZeroOnePermanent) rather than an \
    integer-matrix permanent oracle. Under IntPIT ∈ NSUBEXP, PIT ∈ NSUBEXP, or \
    coRP encBits ⊆ NSUBEXP encBits, either some language in NEXP encBits is outside PPoly or \
    permFamily ℤ lacks division-free integer circuits of polynomial encoded bit size \
    (HasPolyBitSizeIntCircuits, equivalent by hasPolyBitSizeIntCircuits_iff_signType to \
    poly-size integer circuits with constants in {0, 1, -1} and poly input count). Under \
    IntPIT ∈ NP, PIT ∈ NP, IntPIT ∈ P, PITInP, coRP encBits ⊆ NP encBits, or \
    BPP encBits = P encBits (with coRP encBits ⊆ P encBits giving PITInP via \
    PITInP_of_coRP_subset_P), either NEXP ⊄ PPoly or permFamily ℤ lacks integer circuits of \
    subexponential bit size (HasSubexpBitSizeIntCircuits, strengthening \
    ¬ HasPolyBitSizeIntCircuits via HasPolyBitSizeIntCircuits.subexp). Unrestricted VP ℤ (without \
    constant bit-length bounds), AlgP/poly with division (AroraBarak07 Theorems 16.21 and 16.23, \
    Remark 16.22; KabanetsImpagliazzo2004 rational circuits with division, Theorem 4.1 and \
    Remark 4.4), and the integer-matrix permanent oracle (AroraBarak07 Lemma 16.25) are not \
    bridged here. Cited AroraBarak07 (2007-01-08 web draft) and KabanetsImpagliazzo2004 notes \
    are kept distinct from AroraBarak09 (2009 edition); all theorem and locator entries remain \
    unverified offline."
