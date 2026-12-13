/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.BonehFranklinIBE.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.Pairing

/-!
# Tests for word-level Boneh–Franklin `BasicIdent` scheme and selective-ID ROM security

An ordinary private `module` client of `CslibFrontier.Crypto.Computational.BonehFranklinIBE.Scheme`
and `CslibFrontier.Crypto.Computational.BonehFranklinIBE.Security`:

1. **Concrete pairing fixture & `CanonicalElemMembership`:** reuses `primePairing`, `d7`, and
   `primeDecodableFields.toCanonicalElemMembership` from `CslibFrontierTests.Crypto.Pairing`,
   verified by `decide` on canonical residues, out-of-range residues, and non-canonical leading-zero
   words.
2. **Concrete `ZMod 7` execution:** checks `extractFromPoint`, direct `decryptWord` subtraction,
   exhaustive round-trip decryption (`decryptWord`), and wrong-key decryption failure over `ZMod 7`.
3. **Efficiency, game-boundary & concrete-break tests:** instantiates `isPPTOn_setup` on the
   toy `ZMod 7` setup, verifies all `bfSelectiveROMGame` acceptance/voiding boundaries
   (`Extract(id*)` in `choose` and `guess`, `H₁(id*)`, `Extract(id' ≠ id*)`, cross-stage
   repeated-identity cache consistency for `H₁([false])`, and inadmissible messages), and proves
   `¬ BFSelectiveROMSecure primePairing primeDecodableFields.toCanonicalElemMembership
      constSetupGen`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BonehFranklinIBESecurity

open Cslib Cslib.Crypto Cslib.Crypto.BonehFranklinIBE Cslib.Crypto.Encryption
open Cslib.Crypto.PrimeOrderGroupFamily Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing
open scoped Cslib.Crypto.Encryption

/-- Executable `CanonicalElemMembership` acceptance of canonical residues and rejection of
out-of-range and non-canonical leading-zero bitstrings over `ZMod 7`. -/
example :
    (∀ m : ZMod 7,
        primeDecodableFields.toCanonicalElemMembership.isElem d7 (primePairing.GT.encode d7 m) =
          true) ∧
      primeDecodableFields.toCanonicalElemMembership.isElem d7 (Nat.bits 7) = false ∧
      primeDecodableFields.toCanonicalElemMembership.isElem d7 [false] = false := by
  decide

/-- General symbolic evaluation of `decryptWord` on a ciphertext encrypted under `s` and decrypted
with an arbitrary extracted key `skS • Q`. -/
private theorem decryptWord_eval (P : PairingGroupFamily) (d : P.G₀.Desc) (s skS r : ℕ)
    (Q : P.G₁.Carrier d) (M : P.GT.Carrier d) :
    let pk := P.G₀.encode d ((s : ZMod (P.G₀.order d)) • P.G₀.generator d)
    let sk := extractFromPoint P d skS (P.G₁.encode d Q)
    let u := P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d))
    let mask := P.GT.smul (d, r, P.pairEncoded (d, pk, P.G₁.encode d Q))
    let ct := encProd encBits encBits (u, P.GT.add (d, P.GT.encode d M, mask))
    decryptWord P d sk ct =
      P.GT.encode d (M + (r : ZMod (P.G₀.order d)) •
        P.pair d ((s : ZMod (P.G₀.order d)) • P.G₀.generator d) Q -
        P.pair d ((r : ZMod (P.G₀.order d)) • P.G₀.generator d)
          ((skS : ZMod (P.G₀.order d)) • Q)) := by
  dsimp only [decryptWord]
  rw [undelimit_encProd, dropDelimited_encProd, encBits_apply, encBits_apply,
    P.G₀.smul_encode, P.pairEncoded_encode, P.GT.smul_encode, P.GT.add_encode,
    extractFromPoint_encode, P.pairEncoded_encode, P.GT.toFamily.wordSub_encode]
  rfl

/-- Executable word-level `extractFromPoint`, direct `decryptWord`, exhaustive round-trip
`decryptWord`, and wrong-key failure over `ZMod 7`. -/
example :
    decryptWord primePairing d7 (primePairing.G₁.encode d7 (2 : ZMod 7))
        (encProd encBits encBits (primePairing.G₀.encode d7 (1 : ZMod 7),
          primePairing.GT.encode d7 (5 : ZMod 7))) =
      primePairing.GT.encode d7 (3 : ZMod 7) ∧
      extractFromPoint primePairing d7 2 (primePairing.G₁.encode d7 (4 : ZMod 7)) =
        primePairing.G₁.encode d7 (1 : ZMod 7) ∧
      (∀ s qid r m : ZMod 7,
        let pk := primePairing.G₀.encode d7 ((s.val : ZMod 7) • primePairing.G₀.generator d7)
        let sk := extractFromPoint primePairing d7 s.val (primePairing.G₁.encode d7 qid)
        let u := primePairing.G₀.smul (d7, r.val, primePairing.G₀.encode d7
          (primePairing.G₀.generator d7))
        let mask := primePairing.GT.smul (d7, r.val, primePairing.pairEncoded
          (d7, pk, primePairing.G₁.encode d7 qid))
        let ct := encProd encBits encBits
          (u, primePairing.GT.add (d7, primePairing.GT.encode d7 m, mask))
        decryptWord primePairing d7 sk ct = primePairing.GT.encode d7 m) ∧
      (let pk := primePairing.G₀.encode d7 (((2 : ℕ) : ZMod 7) • primePairing.G₀.generator d7)
       let wrongSk := extractFromPoint primePairing d7 3 (primePairing.G₁.encode d7 (4 : ZMod 7))
       let u := primePairing.G₀.smul (d7, 5, primePairing.G₀.encode d7
         (primePairing.G₀.generator d7))
       let mask := primePairing.GT.smul (d7, 5, primePairing.pairEncoded
         (d7, pk, primePairing.G₁.encode d7 (4 : ZMod 7)))
       let ct := encProd encBits encBits
         (u, primePairing.GT.add (d7, primePairing.GT.encode d7 (3 : ZMod 7), mask))
       decryptWord primePairing d7 wrongSk ct ≠ primePairing.GT.encode d7 (3 : ZMod 7)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold decryptWord
    rw [undelimit_encProd, dropDelimited_encProd, encBits_apply, encBits_apply,
      primePairing.pairEncoded_encode, primePairing.GT.toFamily.wordSub_encode]
    simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
    decide
  · rw [extractFromPoint_encode primePairing d7 2 4]
    decide
  · intro s qid r m
    dsimp only
    rw [decryptWord_eval primePairing d7 s.val s.val r.val qid m]
    simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
    revert s qid r m
    decide
  · dsimp only
    rw [decryptWord_eval primePairing d7 2 3 5 4 3]
    simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
    decide

/-- Constant group-parameter generator selecting `d7`. -/
private def constSetupGen : ℕ → ProbComp PrimeDesc :=
  fun _ => pure d7

private theorem isPPTOn_constSetupGen : IsPPTOn encUnary encPrime constSetupGen :=
  (ComputableInPolyTime.const (encIn := encUnary) (encOut := encPrime) d7).isPPTOn

/-- Recover the master secret exponent in `{0, …, 6}` matching a `d7` master public key. -/
private def findSecretMod7 (mpk : List Bool) : ℕ :=
  ([0, 1, 2, 3, 4, 5, 6].find? fun i => encProd encPrime encBits (d7, encNat i) == mpk).getD 0

private theorem findSecretMod7_encode (s : ℕ) (hs : s < 7) :
    findSecretMod7
      (encProd encPrime encBits
        (d7, primePairing.G₀.encode d7 ((s : ZMod 7) • primePairing.G₀.generator d7))) = s := by
  have hs0 : ((s : ZMod 7) • primePairing.G₀.generator d7) = (s : ZMod 7) := by
    simp [primePairing, primeFields]
  have hs1 : primePairing.G₀.encode d7 (s : ZMod 7) = encNat s := by
    simp [ZMod.val_natCast_of_lt hs]
  rw [hs0, hs1]
  unfold findSecretMod7
  interval_cases s <;> decide

/-- Selective-ID ROM adversary breaking `BasicIdent` over `primePairing` (`ZMod 7`): queries
`H₁(id*)`, recovers the small-order master secret `s < 7` from `mpk`, derives `sk = s • H₁(id*)`,
and decrypts the challenge ciphertext in `guess`. -/
private def breakAdversary : SelectiveIBEAdversaryOf (List Bool) Bool where
  target _ := pure ([true], [])
  choose _ _ mpk := do
    let qStar ← List.take 3 <$> ProbOracleComp.query
      (spec := fun _ : Bool × List Bool => List Bool) (false, [true])
    let s := findSecretMod7 mpk
    let sk := extractFromPoint primePairing d7 s qStar
    return {
      msg₀ := primePairing.GT.encode d7 (0 : ZMod 7)
      msg₁ := primePairing.GT.encode d7 (1 : ZMod 7)
      state := sk }
  guess _ sk ct :=
    pure (decryptWord primePairing d7 sk ct == primePairing.GT.encode d7 (1 : ZMod 7))

private theorem computableInPolyTime_findSecretMod7 :
    ComputableInPolyTime findSecretMod7 encBits encNat := by
  unfold findSecretMod7
  have henc : ComputableInPolyTime
      (fun x : List Bool × ℕ => encProd encPrime encBits (d7, encNat x.2))
      (encProd encBits encNat) encBits :=
    ((ComputableInPolyTime.const d7).prod
      (ComputableInPolyTime.encoding_comp (by fun_prop))).encoding_comp
  have hbeq : ∀ a b : List Bool, (a == b) = decide (a = b) := fun a b => by
    simp [beq_eq_decide]
  simp only [hbeq]
  realize_ppt

private theorem isPPT_breakAdversary : breakAdversary.IsPPT encBits where
  target := by dsimp only [breakAdversary]; realize_ppt
  choose := by
    dsimp only [breakAdversary]
    have hsec : ComputableInPolyTime
        (fun x : (ℕ × List Bool × List Bool) × List Bool => findSecretMod7 x.1.2.2)
        (encProd (encProd encUnary (encProd encBits encBits)) encBits) encNat :=
      computableInPolyTime_findSecretMod7.comp (by fun_prop)
    have hext : ComputableInPolyTime
        (fun x : (ℕ × List Bool × List Bool) × List Bool =>
          extractFromPoint primePairing d7 (findSecretMod7 x.1.2.2) x.2)
        (encProd (encProd encUnary (encProd encBits encBits)) encBits) encBits :=
      (computableInPolyTime_extractFromPoint primePairing).comp
        ((ComputableInPolyTime.const d7).prod (hsec.prod (by fun_prop)))
    realize_ppt
  guess := by
    dsimp only [breakAdversary]
    have hd : ComputableInPolyTime (fun _ : ℕ × List Bool × List Bool => d7)
        Encryption.encGuessInput encPrime := by
      dsimp only [Encryption.encGuessInput]; fun_prop
    have hsk : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.1)
        Encryption.encGuessInput encBits := by
      dsimp only [Encryption.encGuessInput]; fun_prop
    have hct : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.2)
        Encryption.encGuessInput encBits := by
      dsimp only [Encryption.encGuessInput]; fun_prop
    have hdec : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool => decryptWord primePairing d7 x.2.1 x.2.2)
        Encryption.encGuessInput encBits :=
      (computableInPolyTime_decryptWord primePairing).comp (hd.prod (hsk.prod hct))
    have hbeq : ∀ a b : List Bool, (a == b) = decide (a = b) := fun a b => by
      simp [beq_eq_decide]
    simp only [hbeq]
    dsimp only [Encryption.encGuessInput] at hdec ⊢
    realize_ppt

/-- Boundary check instantiating `isPPTOn_setup` at the `module` boundary. -/
example :
    IsPPTOn encUnary (encProd encBits encBits) (setup primePairing constSetupGen) :=
  isPPTOn_setup primePairing isPPTOn_constSetupGen

private def extractInChooseAdversary : SelectiveIBEAdversaryOf (List Bool) Bool where
  target _ := pure ([true], [])
  choose _ _ _ := do
    let _ ← ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, [true])
    return {
      msg₀ := primePairing.GT.encode d7 (0 : ZMod 7)
      msg₁ := primePairing.GT.encode d7 (1 : ZMod 7)
      state := [] }
  guess _ _ _ := pure true

private def extractInGuessAdversary : SelectiveIBEAdversaryOf (List Bool) Bool where
  target _ := pure ([true], [])
  choose _ _ _ :=
    pure {
      msg₀ := primePairing.GT.encode d7 (0 : ZMod 7)
      msg₁ := primePairing.GT.encode d7 (1 : ZMod 7)
      state := [] }
  guess _ _ _ := do
    let _ ← ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, [true])
    return true

private def h1TargetAdversary : SelectiveIBEAdversaryOf (List Bool) Bool where
  target _ := pure ([true], [])
  choose _ _ _ := do
    let _ ← ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, [true])
    return {
      msg₀ := primePairing.GT.encode d7 (0 : ZMod 7)
      msg₁ := primePairing.GT.encode d7 (1 : ZMod 7)
      state := [] }
  guess _ _ _ := pure true

private def extractOtherIdAdversary : SelectiveIBEAdversaryOf (List Bool) Bool where
  target _ := pure ([true], [])
  choose _ _ _ := do
    let _ ← ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, [false])
    return {
      msg₀ := primePairing.GT.encode d7 (0 : ZMod 7)
      msg₁ := primePairing.GT.encode d7 (1 : ZMod 7)
      state := [] }
  guess _ _ _ := pure true

private def invalidChallengeAdversary : SelectiveIBEAdversaryOf (List Bool) Bool where
  target _ := pure ([true], [])
  choose _ _ _ :=
    pure { msg₀ := Nat.bits 7, msg₁ := primePairing.GT.encode d7 (1 : ZMod 7), state := [] }
  guess _ _ _ := pure true

/-- `Extract(id*)` voids in both `choose` and `guess`; `H₁(id*)` and `Extract(id' ≠ id*)` do not
void; and an inadmissible challenge message `Nat.bits 7` voids. -/
example (n : ℕ) (bit : Bool) :
    bfSelectiveROMGame primePairing primeDecodableFields.toCanonicalElemMembership constSetupGen
        extractInChooseAdversary bit n = PMF.pure false ∧
      bfSelectiveROMGame primePairing primeDecodableFields.toCanonicalElemMembership constSetupGen
        extractInGuessAdversary bit n = PMF.pure false ∧
      bfSelectiveROMGame primePairing primeDecodableFields.toCanonicalElemMembership constSetupGen
        h1TargetAdversary true n = PMF.pure true ∧
      bfSelectiveROMGame primePairing primeDecodableFields.toCanonicalElemMembership constSetupGen
        extractOtherIdAdversary true n = PMF.pure true ∧
      bfSelectiveROMGame primePairing primeDecodableFields.toCanonicalElemMembership constSetupGen
        invalidChallengeAdversary bit n = PMF.pure false := by
  have hvalid01 :
      primeDecodableFields.toCanonicalElemMembership.isElem d7 (ZMod.val (0 : ZMod 7)).bits =
        true ∧
      primeDecodableFields.toCanonicalElemMembership.isElem d7 (ZMod.val (1 : ZMod 7)).bits =
        true := by
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold bfSelectiveROMGame extractInChooseAdversary constSetupGen realROMOracle
    simp only [ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, RandomOracle.answer, PMF.map_comp, ↓reduceIte,
      beq_self_eq_true, hvalid01.1, hvalid01.2, Bool.and_self, Bool.not_true, Bool.and_false,
      Bool.false_or, PMF.pure_bind, PMF.bind_map, PMF.pure_map, PMF.bind_bind,
      Function.comp_def, PMF.bind_const]
  · unfold bfSelectiveROMGame extractInGuessAdversary constSetupGen realROMOracle
    simp only [ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, RandomOracle.answer, PMF.map_comp, ↓reduceIte,
      beq_self_eq_true, hvalid01.1, hvalid01.2, Bool.and_self, Bool.not_true, Bool.and_false,
      Bool.false_or, Function.update_self, PMF.pure_bind, PMF.bind_map, PMF.pure_map,
      Function.comp_def, PMF.bind_const]
  · unfold bfSelectiveROMGame h1TargetAdversary constSetupGen realROMOracle
    simp only [ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, RandomOracle.answer, PMF.map_comp, ↓reduceIte,
      Bool.false_eq_true, hvalid01.1, hvalid01.2, Bool.and_self, Bool.not_false, PMF.pure_bind,
      PMF.bind_map, PMF.pure_map, PMF.bind_bind, Function.comp_def, PMF.bind_const]
  · unfold bfSelectiveROMGame extractOtherIdAdversary constSetupGen realROMOracle
    simp only [ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, RandomOracle.answer, PMF.map_comp, ↓reduceIte, hvalid01.1,
      hvalid01.2, Bool.and_self, Bool.false_or, (by decide : ([false] == [true]) = false),
      Bool.not_false, PMF.pure_bind, PMF.bind_map, PMF.pure_map, PMF.bind_bind,
      Function.comp_def, PMF.bind_const]
  · unfold bfSelectiveROMGame invalidChallengeAdversary constSetupGen
    have hbad :
        primeDecodableFields.toCanonicalElemMembership.isElem d7 (Nat.bits 7) = false := by
      decide
    simp only [ProbComp.eval_pure, ProbOracleComp.runWith_pure, hbad, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, PMF.bind_const]

/-- Adversary querying `H₁([false])` across both `choose` and `guess` and checking exact reply
consistency. -/
private def repeatIdAdversary : SelectiveIBEAdversaryOf (List Bool) Bool where
  target _ := pure ([true], [])
  choose _ _ _ := do
    let q₁ ← ProbOracleComp.query
      (spec := fun _ : Bool × List Bool => List Bool) (false, [false])
    return {
      msg₀ := primePairing.GT.encode d7 (0 : ZMod 7)
      msg₁ := primePairing.GT.encode d7 (1 : ZMod 7)
      state := q₁ }
  guess _ q₁ _ := do
    let q₂ ← ProbOracleComp.query
      (spec := fun _ : Bool × List Bool => List Bool) (false, [false])
    return (q₁ == q₂)

/-- Cross-stage lazy RO cache consistency: querying `H₁([false])` in `choose` and again in `guess`
returns the exact same value with probability `1` under `bfSelectiveROMGame`. -/
example (n : ℕ) (bit : Bool) :
    bfSelectiveROMGame primePairing primeDecodableFields.toCanonicalElemMembership constSetupGen
      repeatIdAdversary bit n = PMF.pure true := by
  have hvalid01 :
      primeDecodableFields.toCanonicalElemMembership.isElem d7 (ZMod.val (0 : ZMod 7)).bits =
        true ∧
      primeDecodableFields.toCanonicalElemMembership.isElem d7 (ZMod.val (1 : ZMod 7)).bits =
        true := by
    decide
  unfold bfSelectiveROMGame repeatIdAdversary constSetupGen realROMOracle
  simp only [ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, RandomOracle.answer, PMF.map_comp, ↓reduceIte,
    Bool.false_eq_true, hvalid01.1, hvalid01.2, Bool.and_self, Bool.not_false,
    Function.update_of_ne (by decide : ([true] : List Bool) ≠ [false]),
    Function.update_of_ne (by decide : ([false] : List Bool) ≠ [true]),
    Function.update_self, beq_self_eq_true, PMF.pure_bind, PMF.bind_map,
    PMF.pure_map, PMF.bind_bind, Function.comp_def, PMF.bind_const]

/-- Concrete security break: `BFSelectiveROMSecure` fails for the small-order `ZMod 7` fixture
`primePairing`. -/
example :
    ¬ BFSelectiveROMSecure primePairing primeDecodableFields.toCanonicalElemMembership
      constSetupGen := by
  intro hsec
  have hneg := hsec breakAdversary isPPT_breakAdversary
  have htake3 : ∀ γ : ZMod 7,
      List.take 3 (ZMod.val (γ • (1 : ZMod 7))).bits =
        (ZMod.val (γ • (1 : ZMod 7))).bits := fun γ => by
    revert γ; decide
  have hvalid01 :
      primeDecodableFields.toCanonicalElemMembership.isElem d7
          (primePairing.GT.encode d7 (0 : ZMod 7)) = true ∧
      primeDecodableFields.toCanonicalElemMembership.isElem d7
          (primePairing.GT.encode d7 (1 : ZMod 7)) = true := by
    decide
  have hgame : ∀ (b : Bool) (n : ℕ),
      bfSelectiveROMGame primePairing primeDecodableFields.toCanonicalElemMembership constSetupGen
        breakAdversary b n = PMF.pure b := by
    intro b n
    unfold bfSelectiveROMGame breakAdversary constSetupGen
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    rw [Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b), PMF.bind_const]
    intro s hs
    have hs_lt : s < 7 := primePairing.G₀.lt_order_of_mem_support_sampleExp hs
    have hsmul : primeSMul (d7, s, (ZMod.val (1 : ZMod 7)).bits) =
        primePairing.G₀.encode d7 ((s : ZMod 7) • primePairing.G₀.generator d7) :=
      primePairing.G₀.smul_encode d7 s (primePairing.G₀.generator d7)
    rw [hsmul, findSecretMod7_encode s hs_lt]
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, realROMOracle, RandomOracle.answer,
      PMF.map_comp, ↓reduceIte, Bool.false_eq_true, Prod.map, id_eq, Function.comp_def, htake3,
      Function.update_self, hvalid01.1, hvalid01.2, Bool.and_self, PMF.pure_bind, PMF.bind_map,
      PMF.pure_map, PMF.bind_bind]
    rw [Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b), PMF.bind_const]
    intro γ _
    rw [Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b), PMF.bind_const]
    intro ct hct
    have hct' : ct ∈ (ProbComp.eval (encryptToPoint primePairing n d7
        (primePairing.G₀.encode d7 ((s : ZMod 7) • primePairing.G₀.generator d7))
        (primePairing.G₁.encode d7 (γ • primePairing.G₁.generator d7))
        (primePairing.GT.encode d7 (if b then (1 : ZMod 7) else 0)))).support := by
      cases b <;> simpa using hct
    have hdec := decryptWord_encryptToPoint primePairing n d7 s
      (γ • primePairing.G₁.generator d7) (if b then (1 : ZMod 7) else 0) hct'
    change decryptWord primePairing d7
      (extractFromPoint primePairing d7 s (ZMod.val (γ • (1 : ZMod 7))).bits) ct =
      (if b = true then (1 : ZMod 7) else 0).val.bits at hdec
    rw [hdec]
    cases b <;> exact congrArg PMF.pure (by decide)
  have hadv : ∀ n, Game.advantage
      (bfSelectiveROMGame primePairing primeDecodableFields.toCanonicalElemMembership constSetupGen
        breakAdversary false n)
      (bfSelectiveROMGame primePairing primeDecodableFields.toCanonicalElemMembership constSetupGen
        breakAdversary true n)
      = 1 := fun n => by
    rw [hgame false n, hgame true n]
    simp [Game.advantage, Game.succProbability]
  exact not_negligible_const one_ne_zero (by simpa only [hadv] using hneg)

end CslibFrontierTests.Crypto.BonehFranklinIBESecurity
