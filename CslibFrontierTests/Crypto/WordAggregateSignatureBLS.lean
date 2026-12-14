/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Crypto.Computational.WordAggregateSignature.Concrete
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import CslibFrontierTests.Crypto.Pairing

/-!
# Tests for naive BLS aggregate signatures and the rogue-key attack

Exercises `Cslib.Crypto.WordAggregateSignatureScheme.naiveBLS` and
`Cslib.Crypto.WordAggregateSignatureScheme.rogueKeyForger` against the shared bi-decodable pairing
group family `biDecodablePrimePairing` (`CslibFrontierTests.Crypto.Pairing`):

1. Canonical decoding and membership boundary checks modulo `7` (`d7`, `primeDecode`).
2. Honest single-signature and two-signer aggregate verification (`ZMod 7`, `n = 1`), alongside
   negative boundary witnesses rejecting non-canonical signatures, malformed public keys, mismatched
   parameter tags, and mismatched key/message lengths.
3. A concrete rogue-key forgery witness (`skAdv = 2`, challenge `pk₁` with `sk₁ = 3`, fresh
   message `[false, true]`) passing `aggregateVerify` and `asigFresh` while failing individual
   `base.verify` under both `pk₁` and `pk₂`.
4. Full asymptotic completeness together with `¬ S.ASIG` on
   `(biDecodablePrimePairing, d7Schedule, ofBitsHash)`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.WordAggregateSignatureBLS

open Cslib Cslib.Crypto Cslib.Crypto.AggregateSignature Cslib.Crypto.WordAggregateSignatureScheme
  Probability Probability.ControlTime Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing
open scoped NNReal

/-- Constant group-parameter schedule selecting `ZMod 7`. -/
private abbrev d7Schedule : ℕ → PrimeDesc := fun _ => d7

/-- `d7Schedule` is computable in polynomial time. -/
private theorem computableInPolyTime_d7Schedule :
    ComputableInPolyTime d7Schedule encUnary encPrime :=
  ComputableInPolyTime.const d7

/-- Deterministic polynomial-time hash mapping message bits to `ZMod p.val` via `ofBits`. -/
private def ofBitsHash (p : PrimeDesc) (m : List Bool) : ZMod p.val :=
  (ofBits m : ZMod p.val)

/-- `ofBitsHash` produces encoded `primeFields` elements in polynomial time. -/
private theorem computableInPolyTime_ofBitsHash :
    ComputableInPolyTime
      (fun p : PrimeDesc × List Bool => primeFields.encode p.fst (ofBitsHash p.fst p.snd))
      (encProd encPrime encBits) encBits := by
  have heq :
      (fun p : PrimeDesc × List Bool => primeFields.encode p.fst (ofBitsHash p.fst p.snd)) =
        fun p => encNat (ofBits p.snd % p.fst.val) := by
    funext p
    have : NeZero p.fst.val := ⟨p.fst.property.ne_zero⟩
    simp only [ofBitsHash, ZMod.val_natCast]
    rfl
  rw [heq]
  have hp := ComputableInPolyTime.id' (encIn := encProd encPrime encBits)
  exact ComputableInPolyTime.encoding_comp
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.bitsToNat.comp hp.snd')
      (computableInPolyTime_val.comp hp.fst'))

/-! ### Canonical decoding boundary checks (`d7`) -/

example : (primeDecode d7 []).isSome = true := by decide
example : (primeDecode d7 [true]).isSome = true := by decide
example : (primeDecode d7 (6 : ℕ).bits).isSome = true := by decide
example : (primeDecode d7 [false]).isSome = false := by decide
example : (primeDecode d7 ((2 : ℕ).bits ++ [false])).isSome = false := by decide
example : (primeDecode d7 (7 : ℕ).bits).isSome = false := by decide

/-! ### Concrete honest aggregation and rogue-key forgery witnesses (`n = 1`, `ZMod 7`) -/

private def testParam : List Bool := encProd encUnary encPrime (1, d7)
private def pk₁Word : List Bool := (3 : ℕ).bits
private def pk₁ : List Bool := encProd encUnary encBits (1, pk₁Word)
private def pk₂Word : List Bool := (5 : ℕ).bits
private def pk₂ : List Bool := encProd encUnary encBits (1, pk₂Word)
private def msg₁ : List Bool := [true]
private def msg₂ : List Bool := [false, true]
private def sig₁ : List Bool := (3 : ℕ).bits
private def sig₂ : List Bool := (3 : ℕ).bits

private def rogueWord : List Bool :=
  primeFields.add (d7, primeFields.smul (d7, 2, (1 : ℕ).bits),
    primeFields.smul (d7, 6, pk₁Word))

private def pkRogue : List Bool := encProd encUnary encBits (1, rogueWord)
private def sigForge : List Bool := (4 : ℕ).bits

/-- Concrete check (`ZMod 7`, `n = 1`): both individual signatures verify and their naive BLS
aggregate signature verifies via `aggregateVerify`. -/
private theorem honest_single_and_aggregate :
    (blsBase biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule
        ofBitsHash computableInPolyTime_ofBitsHash).verify pk₁ msg₁ sig₁ = true ∧
      (blsBase biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule
          ofBitsHash computableInPolyTime_ofBitsHash).verify pk₂ msg₂ sig₂ = true ∧
      (naiveBLS biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule
          ofBitsHash computableInPolyTime_ofBitsHash).aggregateVerify testParam [pk₁, pk₂]
          [msg₁, msg₂]
          (naiveBLSAggregateWord biDecodablePrimePairing d7Schedule testParam [sig₁, sig₂]) =
        true := by
  have hb1 : blsBaseVerify biDecodablePrimePairing d7Schedule ofBitsHash pk₁ msg₁ sig₁ = true := by
    decide
  have hb2 : blsBaseVerify biDecodablePrimePairing d7Schedule ofBitsHash pk₂ msg₂ sig₂ = true := by
    decide
  have hparam : testParam ∈
      (ProbComp.eval ((naiveBLS biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule
        ofBitsHash computableInPolyTime_ofBitsHash).setup 1)).support := by
    simp [naiveBLS_setup_eq, testParam]
  have hsigAg : naiveBLSAggregateWord biDecodablePrimePairing d7Schedule testParam [sig₁, sig₂] ∈
      (ProbComp.eval ((naiveBLS biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule
        ofBitsHash computableInPolyTime_ofBitsHash).aggregate
        testParam [pk₁, pk₂] [msg₁, msg₂] [sig₁, sig₂])).support := by
    simp [naiveBLS_aggregate_eq]
  have hpks : ∀ pk ∈ [pk₁, pk₂], blsParamIdx pk = 1 := by
    intro pk hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · decide
    · rcases List.mem_singleton.mp hmem' with rfl
      decide
  have hver : ∀ (i : ℕ) (hi₁ : i < [pk₁, pk₂].length) (hi₂ : i < [msg₁, msg₂].length)
      (hi₃ : i < [sig₁, sig₂].length),
      (naiveBLS biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
        computableInPolyTime_ofBitsHash).base.verify
        [pk₁, pk₂][i] [msg₁, msg₂][i] [sig₁, sig₂][i] = true := by
    intro i hi₁ _ _
    rcases i with _ | _ | i
    · simpa only [naiveBLS_base_eq, blsBase_verify_eq, List.getElem_cons_zero] using hb1
    · simpa only [naiveBLS_base_eq, blsBase_verify_eq, List.getElem_cons_succ,
        List.getElem_cons_zero] using hb2
    · simp at hi₁
  refine ⟨by simpa only [blsBase_verify_eq] using hb1,
    by simpa only [blsBase_verify_eq] using hb2, ?_⟩
  exact aggregateVerify_aggregate_naiveBLS biDecodablePrimePairing d7Schedule
    computableInPolyTime_d7Schedule ofBitsHash computableInPolyTime_ofBitsHash
    hparam (pks := [pk₁, pk₂]) (ms := [msg₁, msg₂]) (sigs := [sig₁, sig₂]) rfl rfl hpks hver
    hsigAg

/-- Concrete rogue-key forgery witness (`ZMod 7`, `n = 1`): `pkRogue` with aggregate signature
`sigForge` passes `aggregateVerify` and `asigFresh`, while failing individual `base.verify` under
both `pk₁` and `pkRogue`. -/
private theorem concrete_rogue_key_forgery_witness :
    (naiveBLS biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule
        ofBitsHash computableInPolyTime_ofBitsHash).aggregateVerify testParam [pk₁, pkRogue]
        [msg₂, msg₂] sigForge = true ∧
      asigFresh pk₁ [pk₁, pkRogue] [msg₂, msg₂] [] = true ∧
      (blsBase biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule
          ofBitsHash computableInPolyTime_ofBitsHash).verify pk₁ msg₂ sigForge = false ∧
      (blsBase biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule
          ofBitsHash computableInPolyTime_ofBitsHash).verify pkRogue msg₂ sigForge = false := by
  have hag := aggregateVerify_naiveBLS_roguePair biDecodablePrimePairing d7Schedule ofBitsHash
    1 2 (3 : ZMod d7.val) msg₂
  have h1 : primeFields.encode d7 (primeFields.generator d7) = (1 : ℕ).bits := by decide
  have h3 : primeFields.encode d7 (3 : ZMod d7.val) = pk₁Word := by decide
  have hsub : d7.val - 1 = 6 := rfl
  have hpk1 : encProd encUnary encBits (1, primeFields.encode d7 (3 : ZMod d7.val)) = pk₁ := by
    rw [h3]
    rfl
  have hpkR :
      encProd encUnary encBits (1, primeFields.add (d7,
        primeFields.smul (d7, 2, primeFields.encode d7 (primeFields.generator d7)),
        primeFields.smul (d7, d7.val - 1, primeFields.encode d7 (3 : ZMod d7.val)))) =
        pkRogue := by
    rw [h1, h3, hsub]
    rfl
  have h4 : primeFields.encode d7 (4 : ZMod d7.val) = sigForge := by decide
  have hmsg : ((2 : ℕ) : ZMod d7.val) • ofBitsHash d7 msg₂ = (4 : ZMod d7.val) := by
    simp only [ofBitsHash, msg₂]
    decide
  have hsigF :
      primeFields.smul (d7, 2, primeFields.encode d7 (ofBitsHash d7 msg₂)) = sigForge := by
    rw [primeFields.smul_encode, hmsg, h4]
  have hpar : encProd encUnary encPrime (1, d7Schedule 1) = testParam := rfl
  change naiveBLSAggregateVerify biDecodablePrimePairing d7Schedule ofBitsHash
    (encProd encUnary encPrime (1, d7Schedule 1)) _ [msg₂, msg₂] _ = true at hag
  rw [hpar, hpk1, hpkR, hsigF] at hag
  have hrog : rogueWord = (6 : ℕ).bits := by
    have h1' : (1 : ℕ).bits = primeFields.encode d7 (1 : ZMod d7.val) := by decide
    have h3' : pk₁Word = primeFields.encode d7 (3 : ZMod d7.val) := by decide
    have h6' : (6 : ℕ).bits = primeFields.encode d7 (6 : ZMod d7.val) := by decide
    have hsum : ((2 : ℕ) : ZMod d7.val) • (1 : ZMod d7.val) +
        ((6 : ℕ) : ZMod d7.val) • (3 : ZMod d7.val) = 6 := by decide
    rw [rogueWord, h1', h3', primeFields.smul_encode, primeFields.smul_encode,
      primeFields.add_encode, hsum, ← h6']
  rw [blsBase_verify_eq, naiveBLS_aggregateVerify_eq]
  refine ⟨hag, ?_, by decide, ?_⟩
  · simp only [pkRogue, hrog]
    decide
  · simp only [pkRogue, hrog]
    decide

/-- Boundary witnesses rejecting malformed signatures, bad tags, length mismatches, and params. -/
private theorem negative_boundary_witnesses :
    naiveBLSAggregateVerify biDecodablePrimePairing d7Schedule ofBitsHash testParam [pk₁] [msg₁]
        [false] = false ∧
      naiveBLSAggregateVerify biDecodablePrimePairing d7Schedule ofBitsHash testParam [pk₁] [msg₁]
          ((7 : ℕ).bits) = false ∧
      naiveBLSAggregateVerify biDecodablePrimePairing d7Schedule ofBitsHash testParam
          [encProd encUnary encBits (1, [false])] [msg₁] sig₁ = false ∧
      naiveBLSAggregateVerify biDecodablePrimePairing d7Schedule ofBitsHash testParam
          [encProd encUnary encBits (2, pk₁Word)] [msg₁] sig₁ = false ∧
      naiveBLSAggregateVerify biDecodablePrimePairing d7Schedule ofBitsHash testParam [pk₁, pk₂]
          [msg₁] sig₁ = false ∧
      naiveBLSAggregateVerify biDecodablePrimePairing d7Schedule ofBitsHash
          (encProd encUnary encPrime (2, d7)) [pk₁] [msg₁] sig₁ = false ∧
      naiveBLSAggregateVerify biDecodablePrimePairing d7Schedule ofBitsHash
          [false] [pk₁] [msg₁] sig₁ = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact naiveBLSAggregateVerify_eq_false_of_not_isElem₀ _ _ _ (by decide)
  · exact naiveBLSAggregateVerify_eq_false_of_not_isElem₀ _ _ _ (by decide)
  · decide
  · decide
  · exact naiveBLSAggregateVerify_eq_false_of_length_ne _ _ _ (by decide)
  · decide
  · exact naiveBLSAggregateVerify_eq_false_of_param_ne _ _ _ (by decide)

/-- On `(biDecodablePrimePairing, d7Schedule, ofBitsHash)`, `naiveBLS` satisfies aggregate
completeness for matching parameter tags while failing `WordAggregateSignatureScheme.ASIG`. -/
private theorem biDecodablePrimePairing_complete_and_not_asig :
    (∀ {n : ℕ} {param : List Bool}
        (_ : param ∈
          (ProbComp.eval
            ((naiveBLS biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
                computableInPolyTime_ofBitsHash).setup n)).support)
        {pks ms sigs : List (List Bool)},
        pks.length = ms.length → ms.length = sigs.length →
        (∀ pk ∈ pks, blsParamIdx pk = n) →
        (∀ (i : ℕ) (hi₁ : i < pks.length) (hi₂ : i < ms.length) (hi₃ : i < sigs.length),
          (naiveBLS biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
            computableInPolyTime_ofBitsHash).base.verify pks[i] ms[i] sigs[i] = true) →
        ∀ {sigAg : List Bool},
          sigAg ∈
            (ProbComp.eval
              ((naiveBLS biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule
                ofBitsHash computableInPolyTime_ofBitsHash).aggregate param pks ms sigs)).support →
          (naiveBLS biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
            computableInPolyTime_ofBitsHash).aggregateVerify param pks ms sigAg = true) ∧
      ¬ (naiveBLS biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
          computableInPolyTime_ofBitsHash).ASIG :=
  ⟨fun hparam _ _ _ h₁ h₂ hpks hver _ hsig =>
      aggregateVerify_aggregate_naiveBLS biDecodablePrimePairing d7Schedule
        computableInPolyTime_d7Schedule ofBitsHash computableInPolyTime_ofBitsHash
        hparam h₁ h₂ hpks hver hsig,
    not_asig_naiveBLS biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
      computableInPolyTime_ofBitsHash⟩

/-- External `module` test (without `import all`): keys sampled from `base.keyGen n` discharge
`aggregateVerify_aggregate_naiveBLS`'s tag hypothesis via
`blsParamIdx_of_mem_support_blsBase_keyGen`, and `naiveBLSAggregateWord` evaluates concretely on
valid signatures. -/
private theorem naiveBLS_sampled_keys_aggregate :
    (∀ {n : ℕ} {param pk₁ pk₂ sk₁ sk₂ : List Bool} {m₁ m₂ sig₁ sig₂ sigAg : List Bool},
      param ∈ (ProbComp.eval ((naiveBLS biDecodablePrimePairing d7Schedule
        computableInPolyTime_d7Schedule ofBitsHash
          computableInPolyTime_ofBitsHash).setup n)).support →
      (pk₁, sk₁) ∈ (ProbComp.eval ((naiveBLS biDecodablePrimePairing d7Schedule
        computableInPolyTime_d7Schedule ofBitsHash
          computableInPolyTime_ofBitsHash).base.keyGen n)).support →
      (pk₂, sk₂) ∈ (ProbComp.eval ((naiveBLS biDecodablePrimePairing d7Schedule
        computableInPolyTime_d7Schedule ofBitsHash
          computableInPolyTime_ofBitsHash).base.keyGen n)).support →
      (naiveBLS biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
        computableInPolyTime_ofBitsHash).base.verify pk₁ m₁ sig₁ = true →
      (naiveBLS biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
        computableInPolyTime_ofBitsHash).base.verify pk₂ m₂ sig₂ = true →
      sigAg ∈ (ProbComp.eval ((naiveBLS biDecodablePrimePairing d7Schedule
        computableInPolyTime_d7Schedule ofBitsHash
          computableInPolyTime_ofBitsHash).aggregate param [pk₁, pk₂] [m₁, m₂]
            [sig₁, sig₂])).support →
      (naiveBLS biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
        computableInPolyTime_ofBitsHash).aggregateVerify param [pk₁, pk₂] [m₁, m₂] sigAg = true) ∧
      naiveBLSAggregateWord biDecodablePrimePairing d7Schedule testParam [sig₁, sig₂] =
        (6 : ℕ).bits := by
  refine ⟨fun {n param pk₁ pk₂ sk₁ sk₂ m₁ m₂ sig₁ sig₂ sigAg}
      hparam hpk1 hpk2 hv1 hv2 hsig => ?_, ?_⟩
  · rw [naiveBLS_base_eq] at hpk1 hpk2
    have hpks : ∀ pk ∈ [pk₁, pk₂], blsParamIdx pk = n := by
      intro pk hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact blsParamIdx_of_mem_support_blsBase_keyGen _ _ _ _ _ hpk1
      · rcases List.mem_singleton.mp hmem' with rfl
        exact blsParamIdx_of_mem_support_blsBase_keyGen _ _ _ _ _ hpk2
    have hver : ∀ (i : ℕ) (hi₁ : i < [pk₁, pk₂].length) (hi₂ : i < [m₁, m₂].length)
        (hi₃ : i < [sig₁, sig₂].length),
        (naiveBLS biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
          computableInPolyTime_ofBitsHash).base.verify [pk₁, pk₂][i] [m₁, m₂][i] [sig₁, sig₂][i] =
          true := by
      intro i hi₁ _ _
      rcases i with _ | _ | i
      · exact hv1
      · exact hv2
      · simp at hi₁
    exact aggregateVerify_aggregate_naiveBLS biDecodablePrimePairing d7Schedule
      computableInPolyTime_d7Schedule ofBitsHash computableInPolyTime_ofBitsHash
      hparam (pks := [pk₁, pk₂]) (ms := [m₁, m₂]) (sigs := [sig₁, sig₂]) rfl rfl hpks hver hsig
  · have h3 : sig₁ = biDecodablePrimePairing.G₀.encode d7 (3 : ZMod d7.val) := by decide
    have h6 : biDecodablePrimePairing.G₀.encode d7 (6 : ZMod d7.val) = (6 : ℕ).bits := by decide
    have he3 : biDecodablePrimePairing.isElem₀
        (d7, biDecodablePrimePairing.G₀.encode d7 (3 : ZMod d7.val)) = true := by
      have : biDecodablePrimePairing.isElem₀ (d7, sig₁) = true := by decide
      rwa [h3] at this
    have hite :
        (if biDecodablePrimePairing.isElem₀
            (d7, biDecodablePrimePairing.G₀.encode d7 (3 : ZMod d7.val)) then
          some (biDecodablePrimePairing.G₀.encode d7 (3 : ZMod d7.val))
        else none) =
        some (biDecodablePrimePairing.G₀.encode d7 (3 : ZMod d7.val)) := by simp [he3]
    rw [naiveBLSAggregateWord, testParam, blsParamIdx_enc]
    change (List.foldl
        (fun acc sig =>
          acc.elim none fun accW =>
            (if biDecodablePrimePairing.isElem₀ (d7, sig) = true then some sig else none).elim
              none fun elemW => some (biDecodablePrimePairing.G₀.add (d7, accW, elemW)))
        (some (biDecodablePrimePairing.G₀.encode d7 0)) [sig₁, sig₂]).getD
      (biDecodablePrimePairing.G₀.encode d7 0) = (6 : ℕ).bits
    rw [show sig₂ = sig₁ from rfl, h3, List.foldl_cons, List.foldl_cons, List.foldl_nil,
      Option.elim_some, hite, Option.elim_some, biDecodablePrimePairing.G₀.add_encode, zero_add,
      Option.elim_some, Option.elim_some, biDecodablePrimePairing.G₀.add_encode,
      show (3 : ZMod d7.val) + 3 = (6 : ZMod d7.val) by decide, Option.getD_some]
    exact h6

/-! ### Concrete regime, rogue-key, swap, and collapsed-hash attacks (`Concrete.lean`) -/

private theorem computableInPolyTime_constEmpty :
    ComputableInPolyTime (fun _ : List Bool × List Bool => ([] : List Bool))
      (encProd encBits encBits) encBits := by
  polytime

private theorem primeEncode_d7_length_le (y : ZMod d7.val) :
    (biDecodablePrimePairing.G₀.encode d7 y).length ≤ 3 := by
  change y.val.bits.length ≤ 3
  have hy : y.val < 7 := y.isLt
  interval_cases h : y.val <;> decide

/-- `0`-query concrete ASIG impossibility on `naiveBLS` and `(naiveBLS ...).appendHash` via
`rogueKeyForger` and `appendHashRogueKeyForger`. -/
private theorem concrete_rogueKey_naiveBLS_and_appendHash :
    WithinASIGQueries 1 0
        (rogueKeyForger biDecodablePrimePairing.toPairingGroupFamily d7Schedule ofBitsHash 2
          msg₂) ∧
      (∃ T : ℕ → ℕ, PolynomiallyBounded T ∧ ∀ n,
        WithinASIGTimeAndQueries n ⟨T, 0⟩
          (rogueKeyForger biDecodablePrimePairing.toPairingGroupFamily d7Schedule ofBitsHash 2
            msg₂)) ∧
      ¬ Game.SuccWithin
          (fun A n => ProbComp.eval ((naiveBLS biDecodablePrimePairing d7Schedule
            computableInPolyTime_d7Schedule ofBitsHash computableInPolyTime_ofBitsHash).asigGame
            A n))
          WithinASIGQueries (fun _ _ => (1 : ℝ≥0) / 2) ∧
      Game.succProbability (ProbComp.eval
          (((naiveBLS biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
              computableInPolyTime_ofBitsHash).appendHash encBits Decoder.bits (fun _ => encBits)
              (fun _ => pure []) (by ppt) (fun _ _ => [])
              computableInPolyTime_constEmpty).asigGame
            (appendHashRogueKeyForger biDecodablePrimePairing.toPairingGroupFamily d7Schedule
              ofBitsHash 2 msg₂ encBits Decoder.bits (fun _ => encBits) (fun _ _ => [])) 1)) =
        1 ∧
      ¬ ((naiveBLS biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
            computableInPolyTime_ofBitsHash).appendHash encBits Decoder.bits (fun _ => encBits)
            (fun _ => pure []) (by ppt) (fun _ _ => []) computableInPolyTime_constEmpty).ASIG :=
  ⟨withinASIGQueries_rogueKeyForger _ _ _ _ _ _,
    exists_withinASIGTimeAndQueries_rogueKeyForger _ computableInPolyTime_d7Schedule
      computableInPolyTime_ofBitsHash 2 msg₂,
    not_succWithin_asigGame_naiveBLS biDecodablePrimePairing computableInPolyTime_d7Schedule
      computableInPolyTime_ofBitsHash 2 msg₂ 1 0
      (withinASIGQueries_rogueKeyForger _ _ _ _ _ 1) (by norm_num),
    succProbability_asigGame_appendHash_naiveBLS_rogueKey_eq_one biDecodablePrimePairing
      computableInPolyTime_d7Schedule computableInPolyTime_ofBitsHash 2 msg₂ encBits Decoder.bits
      (fun _ => encBits) (fun _ => pure []) (by ppt) (fun _ _ => [])
      computableInPolyTime_constEmpty 1,
    not_asig_appendHash_naiveBLS biDecodablePrimePairing computableInPolyTime_d7Schedule
      computableInPolyTime_ofBitsHash encBits Decoder.bits (fun _ => encBits) (fun _ => pure [])
      (by ppt) (fun _ _ => []) computableInPolyTime_constEmpty⟩

/-- Deterministic PPT order-swap strong-binding break against `naiveBLS` (`[ [], [true] ]`),
witnessing a concrete polynomially bounded `ControlProfile` inside `WithinSBAdversaryControl`
and proving unconditional `¬ Game.SuccWithin ... WithinSBAdversaryControl (fun _ _ => 1 / 2)`. -/
private theorem concrete_swap_strongBinding_naiveBLS :
    Game.succProbability (ProbComp.eval
        ((naiveBLS biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
            computableInPolyTime_ofBitsHash).sbAsigGame
          (naiveBLSSwapSBAdversary biDecodablePrimePairing.toPairingGroupFamily d7Schedule []
            [true]) 1)) = 1 ∧
      (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
        ∀ n, WithinSBAdversaryControl n B
          (naiveBLSSwapSBAdversary biDecodablePrimePairing.toPairingGroupFamily d7Schedule []
            [true])) ∧
      ¬ Game.SuccWithin
          (fun A n => ProbComp.eval ((naiveBLS biDecodablePrimePairing d7Schedule
            computableInPolyTime_d7Schedule ofBitsHash
            computableInPolyTime_ofBitsHash).sbAsigGame A n))
          WithinSBAdversaryControl (fun _ _ => (1 : ℝ≥0) / 2) ∧
      ¬ (naiveBLS biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
          computableInPolyTime_ofBitsHash).StrongBinding := by
  obtain ⟨B, hpoly, hB⟩ := exists_withinSBAdversaryControl_naiveBLSSwapSBAdversary
    biDecodablePrimePairing.toPairingGroupFamily computableInPolyTime_d7Schedule [] [true]
  exact ⟨succProbability_sbAsigGame_naiveBLSSwap_eq_one biDecodablePrimePairing
      computableInPolyTime_d7Schedule computableInPolyTime_ofBitsHash (by decide) 1,
    ⟨B, hpoly, hB⟩,
    not_succWithin_sbAsigGame_naiveBLS biDecodablePrimePairing
      computableInPolyTime_d7Schedule computableInPolyTime_ofBitsHash 1 B (hB 1) (by norm_num),
    not_strongBinding_naiveBLS biDecodablePrimePairing computableInPolyTime_d7Schedule
      computableInPolyTime_ofBitsHash⟩

/-- `1`-query collapsed-hash `= 1` forgery witnesses for `blsBase` and `naiveBLS` on
`m₀ = []`, `m₁ = [false]` (`ofBitsHash d7 [] = ofBitsHash d7 [false] = 0`). -/
private theorem concrete_collapsedHash_forgeries :
    (1 : ℝ≥0) / (biDecodablePrimePairing.G₀.order d7 : ℝ≥0) < 1 ∧
      Game.WithinAllQueries 1 1 (WordSignatureScheme.fixedPairForger (fun _ => 3) [] [false]) ∧
      Game.succProbability (ProbComp.eval
          ((blsBase biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
              computableInPolyTime_ofBitsHash).eufCmaGame
            (WordSignatureScheme.fixedPairForger (fun _ => 3) [] [false]) 1)) = 1 ∧
      WithinASIGQueries 1 1 (naiveBLSCollapsedHashForger (fun _ => 3) [] [false]) ∧
      IsOraclePPTOn asigInputEnc asigOutputEnc
        (naiveBLSCollapsedHashForger (fun _ => 3) [] [false]) ∧
      Game.succProbability (ProbComp.eval
          ((naiveBLS biDecodablePrimePairing d7Schedule computableInPolyTime_d7Schedule ofBitsHash
              computableInPolyTime_ofBitsHash).asigGame
            (naiveBLSCollapsedHashForger (fun _ => 3) [] [false]) 1)) = 1 :=
  ⟨by
      rw [div_lt_one (by exact_mod_cast (biDecodablePrimePairing.G₀.prime_order d7).pos)]
      exact_mod_cast (biDecodablePrimePairing.G₀.prime_order d7).one_lt,
    fun _ => WordSignatureScheme.isQueryBounded_fixedPairForger (fun _ => 3) [] [false] 1 _,
    succProbability_eufCmaGame_blsBase_collapsed_eq_one biDecodablePrimePairing
      computableInPolyTime_d7Schedule computableInPolyTime_ofBitsHash
      primeEncode_d7_length_le (by decide) (by decide),
    withinASIGQueries_naiveBLSCollapsedHashForger (fun _ => 3) [] [false] 1,
    isOraclePPT_naiveBLSCollapsedHashForger (ComputableInPolyTime.const 3) [] [false],
    succProbability_asigGame_naiveBLS_collapsed_eq_one biDecodablePrimePairing
      computableInPolyTime_d7Schedule computableInPolyTime_ofBitsHash
      primeEncode_d7_length_le (by decide) (by decide)⟩

end CslibFrontierTests.Crypto.WordAggregateSignatureBLS
