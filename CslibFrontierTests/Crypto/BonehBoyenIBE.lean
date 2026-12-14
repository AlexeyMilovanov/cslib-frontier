/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Concrete
import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Efficiency
import Mathlib.Tactic.NormNum.Prime

/-!
# Non-vacuity witnesses for the Boneh–Boyen `BB₁` scheme

Concrete instances of the hypotheses and definitions of the `BB₁` development, over the symmetric
pairing `ZMod 11 × ZMod 11 → ZMod 11`, `(u, v) ↦ u * v`, with residues encoded in binary. A discrete
logarithm in this group is read off the encoding, so no hardness assumption holds for it: the
witnesses show only that the structures are inhabited, that the encodings compute, and that the
scheme, its admissibility predicate and its simulator behave as intended on concrete values.

## References

* [D. Boneh, X. Boyen, *Efficient Selective-ID Secure Identity-Based Encryption Without Random
  Oracles*, EUROCRYPT 2004][BonehBoyen2004].
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BonehBoyenIBE

open Cslib.Crypto.BonehBoyenIBE

open Cslib Cslib.Crypto Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-! ### A pairing group of order `11` -/

/-- The trivial encoding of the single group parameter. -/
private def encUnit : Unit ↪ List Bool := ⟨fun _ => [], fun _ _ _ => rfl⟩

/-- The additive group `ZMod 11` with generator `1` and residues encoded in binary. -/
private abbrev zmod11 : PrimeOrderGroupFamily where
  Desc := Unit
  encDesc := encUnit
  order _ := 11
  prime_order _ := by norm_num
  Carrier _ := ZMod 11
  generator _ := 1
  card_carrier _ := Nat.card_zmod 11
  generator_ne_zero _ := by decide
  encode _ x := encNat x.val
  encode_injective _ x y h := ZMod.val_injective _ (encNat.injective h)
  add p := encNat ((ofBits p.2.1 + ofBits p.2.2) % 11)
  add_encode _ x y := by
    simp only [ofBits_encNat, ZMod.val_add]
  smul p := encNat (p.2.1 * ofBits p.2.2 % 11)
  smul_encode _ a x := by
    simp only [ofBits_encNat, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  computableInPolyTime_order := ComputableInPolyTime.const 11
  computableInPolyTime_generator := ComputableInPolyTime.const _
  computableInPolyTime_add := by
    have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encUnit)
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (ComputableInPolyTime.const 11)).encoding_comp
  computableInPolyTime_smul := by
    have hp := ComputableInPolyTime.id' (encIn := encProd encUnit (encProd encNat encBits))
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' hp.snd'.fst'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (ComputableInPolyTime.const 11)).encoding_comp

/-- The symmetric pairing `(u, v) ↦ u * v` on `ZMod 11`. -/
private noncomputable abbrev P11 : PairingGroupFamily where
  G₀ := zmod11
  G₁ := zmod11.self
  GT := zmod11.self
  pair _ := LinearMap.mul (ZMod 11) (ZMod 11)
  pair_generator _ := by simp
  pairEncoded p := encNat (ofBits p.2.1 * ofBits p.2.2 % 11)
  pairEncoded_encode _ u v := by
    simp [ZMod.val_mul]
  computableInPolyTime_pairEncoded := by
    have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encUnit)
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (ComputableInPolyTime.const 11)).encoding_comp

/-! ### The typed scheme -/

/-- A concrete decryption, under the master secret key `(2, 5, 9)`, of the encryption of `7` to the
identity `3`, with key randomness `4` and encryption randomness `6`. -/
example :
    bb1Decrypt P11 (bb1SecretKey P11 (⟨2, 5, 9⟩ : BB1MSK P11 ()) 3 4)
      (bb1Ciphertext P11 (bb1MPKOf P11 (⟨2, 5, 9⟩ : BB1MSK P11 ())) 3 6 7) = 7 := by
  decide

/-! ### The word-level scheme -/

/-- The words of the master public key `(2 • g₁, 9 • g₁, 10 • g_T)` of `(α, β, δ) = (2, 5, 9)` and
of the key `(4 • g₀, 4 • g₀)` for the identity `3` with randomness `4`. -/
example :
    bb1MPKWord P11 () 2 5 9 = encBB1MPK P11 ((), encNat 2, encNat 9, encNat 10) ∧
      bb1SKWord P11 () 2 5 9 3 4 = encBB1SK P11 ((), encNat 4, encNat 4) := by
  decide

/-- Encrypting `7` to the identity `3` with randomness `6` under that public key gives
`(6, 2, 1)`, and the key decrypts it to `7`, all with the encoded group operations. -/
example :
    bb1EncryptWord P11 () (encNat 2) (encNat 9) (encNat 10) (encNat 3) (encNat 7) 6 =
        encBB1CT (encNat 6, encNat 2, encNat 1) ∧
      bb1DecryptWord P11 () (encNat 4) (encNat 4) (encNat 6) (encNat 2) (encNat 1) = encNat 7 := by
  decide

/-! ### Canonical identity words -/

example : isCanonicalIdWord 11 (encNat 3) = true := by decide

/-- A word with a trailing zero bit is not canonical. -/
example : isCanonicalIdWord 11 [true, false] = false := by decide

/-- A canonical word of a natural number `≥ 11` is not an identity of `ZMod 11`. -/
example : isCanonicalIdWord 11 (encNat 12) = false := by decide

/-! ### The `G_T` membership test, the group generator and the reduction -/

/-- Membership in `G_T = ZMod 11`: the canonical words of residues. -/
private noncomputable def isElem11 (p : P11.G₀.Desc × List Bool) : Bool := isCanonicalIdWord 11 p.2

private theorem isElem11_sound :
    ∀ d w, isElem11 (d, w) = true → w ∈ Set.range (P11.GT.encode d) := by
  intro d w h
  obtain ⟨he, hlt⟩ := isCanonicalIdWord_iff.1 h
  refine ⟨(ofBits w : ZMod 11), ?_⟩
  change encNat (ofBits w : ZMod 11).val = w
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, he]

private theorem isElem11_polyTime :
    ComputableInPolyTime isElem11 (encProd P11.G₀.encDesc encBits) encBool := by
  have hp := ComputableInPolyTime.id' (encIn := encProd P11.G₀.encDesc encBits)
  exact computableInPolyTime_isCanonicalIdWord.comp
    ((ComputableInPolyTime.const 11).prod hp.snd')

/-- The constant group generator. -/
private noncomputable def gen11 (_ : ℕ) : ProbComp P11.G₀.Desc := pure ()

private theorem gen11_isPPT : IsPPTOn encUnary P11.G₀.encDesc gen11 :=
  (ComputableInPolyTime.const ()).isPPTOn

/-- Admissible challenges exist: the identity `3` with the messages `1` and `2`, under every honest
master public key word. -/
example (n a b δ : ℕ) :
    bb1Valid P11 isElem11 n (bb1MPKWord P11 () a b δ) (encNat 3, encNat 1) (encNat 3, encNat 2) =
      true := by
  simp only [bb1Valid, bb1MPKWord, Function.partialInv_left (encBB1MPK P11).injective]
  decide

/-- Distinct challenge identities are not admissible. -/
example (n a b δ : ℕ) :
    bb1Valid P11 isElem11 n (bb1MPKWord P11 () a b δ) (encNat 3, encNat 1) (encNat 4, encNat 1) =
      false := by
  simp only [bb1Valid, bb1MPKWord, Function.partialInv_left (encBB1MPK P11).injective]
  decide

/-- The simulated key for `id = 4` with randomness `3`, on `u₀ = 2 • g₀`, `v₀ = 5 • g₀`, blinding
exponent `7` and target `3`, is the real key for `4` under `(2, 5, 7 - 3 * 2)` with randomness
`3 - 5 * (4 - 3)⁻¹ = 9`. -/
example :
    bb1SimKeyWord P11 ⟨0, (), encNat 2, encNat 5, 7, encNat 3⟩ (encNat 4) 3 =
      bb1SKWord P11 () 2 5 1 4 9 := by
  decide

/-- **Non-vacuity of the hypotheses of `ibeSelectiveOn_bb1WordIBE` other than Decision BDH**:
some pairing group family has a PPT group generator and a sound polynomial-time `G_T` membership
test under which, at every security parameter and for every supported key pair of `bb1WordIBE`, a
challenge with two distinct messages is admissible. -/
private theorem exists_bb1WordIBE_admissible :
    ∃ (P : PairingGroupFamily) (gen : ℕ → ProbComp P.G₀.Desc)
      (isElemT : P.G₀.Desc × List Bool → Bool),
      IsPPTOn encUnary P.G₀.encDesc gen ∧
        ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool ∧
        (∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d)) ∧
        ∀ n, ∀ keys ∈ (ProbComp.eval ((bb1WordIBE P gen n).setup)).support,
          ∃ t m₀ m₁, m₀ ≠ m₁ ∧ bb1Valid P isElemT n keys.1 (t, m₀) (t, m₁) = true := by
  refine ⟨P11, gen11, isElem11, gen11_isPPT, isElem11_polyTime, isElem11_sound,
    fun n keys hkeys => ⟨encNat 3, encNat 1, encNat 2, by decide, ?_⟩⟩
  obtain ⟨⟨⟩, a, b, δ, rfl, -⟩ := bb1WordIBE_correct P11 gen11 n keys hkeys
  simp only [bb1Valid, bb1MPKWord, Function.partialInv_left (encBB1MPK P11).injective]
  decide

/-! ### Concrete `< 1` bounds and `0`-query sharpness / refutation witnesses -/

/-- Concrete `< 1` sampling-slack check: at `q₁ = q₂ = 1, n = 5`, `bb1ConcreteSlack 1 1 5 < 1`. -/
example : bb1ConcreteSlack 1 1 5 < 1 :=
  bb1ConcreteSlack_lt_one (by norm_num)

/-- Polynomial-time MPK decoder for `P11` (using `encUnit () = [] = encBits []`). -/
private def decodeMPK11 (mpk : List Bool) : Unit × List Bool × List Bool × List Bool :=
  ((), ((Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).decode mpk).2)

private theorem decodeMPK11_polyTime :
    ComputableInPolyTime decodeMPK11 encBits
      (encProd P11.G₀.encDesc (encProd encBits (encProd encBits encBits))) := by
  have hp : ComputableInPolyTime
      (Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).decode
      encBits (encProd encBits (encProd encBits (encProd encBits encBits))) :=
    (Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).computableInPolyTime
  exact ((ComputableInPolyTime.const ()).prod hp.snd').of_enc_eq fun _ => rfl

private theorem decodeMPK11_eq (d : Unit) (u₁ h₁ T : List Bool) :
    decodeMPK11 (encBB1MPK P11 (d, u₁, h₁, T)) = (d, u₁, h₁, T) := by
  cases d
  change ((), ((Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).decode
    (encProd encBits (encProd encBits (encProd encBits encBits)) ([], u₁, h₁, T))).2) =
    ((), u₁, h₁, T)
  rw [(Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).decode_enc]

private theorem decodeG1Exp11_polyTime :
    ComputableInPolyTime (fun p : Unit × List Bool => ofBits p.2)
      (encProd P11.G₀.encDesc encBits) encNat := by
  have hp := ComputableInPolyTime.id' (encIn := encProd P11.G₀.encDesc encBits)
  exact (Decoder.nat.computableInPolyTime.comp hp.snd').of_enc_eq fun p => by
    simp [Decoder.nat]

private noncomputable def bb1Break11 : Encryption.SelectiveIBEAdversaryOf (List Bool) :=
  bb1ZeroQueryDLogAdversary P11 decodeMPK11 (fun _ => encNat 0) (fun _ => encNat 1)
    (fun p => ofBits p.2)

private theorem bb1Break11_isPPT : bb1Break11.IsPPT encBits :=
  isPPT_bb1ZeroQueryDLogAdversary P11 decodeMPK11_polyTime
    (ComputableInPolyTime.const (encNat 0)) (ComputableInPolyTime.const (encNat 1))
    decodeG1Exp11_polyTime

/-- `0`-query uniform strict-PPT selective break over `P11`: verifies `0`-query boundedness,
exact advantage `1`, concrete `IndistinguishableWithin` refutation at `ε = 9 / 16 < 1`, asymptotic
`Encryption.IBESelectiveOn` refutation, and `exists_withinDBDHControl_bb1SelectiveToDBDH` on
`bb1Break11`. -/
example (n : ℕ) (st mpk ct : List Bool) :
    bb1Break11.IsPPT encBits ∧
      (bb1Break11.choose n st mpk).IsQueryBounded 0 ∧
      (bb1Break11.guess n st ct).IsQueryBounded 0 ∧
      Game.advantage
        (ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P11 isElem11) (bb1WordIBE P11 gen11)
          bb1Break11.toAdaptive.toPrivate false n))
        (ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P11 isElem11) (bb1WordIBE P11 gen11)
          bb1Break11.toAdaptive.toPrivate true n)) = 1 ∧
      ¬ Game.IndistinguishableWithin
        (fun (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) k =>
          ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P11 isElem11)
            (bb1WordIBE P11 gen11) A.toAdaptive.toPrivate false k))
        (fun (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) k =>
          ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P11 isElem11)
            (bb1WordIBE P11 gen11) A.toAdaptive.toPrivate true k))
        (fun _ (_ : Unit) (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) =>
          A.IsPPT encBits)
        (fun _ (_ : Unit) => (9 / 16 : ℝ≥0)) ∧
      ¬ Encryption.IBESelectiveOn (bb1Valid P11 isElem11) encBits (bb1WordIBE P11 gen11) ∧
      (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
        ∀ k bit, PairingGroupFamily.WithinDBDHControl P11 k B
          (bb1SelectiveToDBDH P11 isElem11 bb1Break11 bit)) := by
  have hQ := isQueryBounded_bb1ZeroQueryDLogAdversary P11 decodeMPK11
    (fun _ => encNat 0) (fun _ => encNat 1) (fun p => ofBits p.2) n st mpk ct
  have hExp : ∀ k, ∀ d ∈ (ProbComp.eval (gen11 k)).support, ∀ s : ZMod (P11.G₀.order d),
      (ofBits (P11.G₁.encode d (s • P11.G₁.generator d)) : ZMod (P11.G₀.order d)) = s := by
    intro _ d _ s
    change (ofBits (encNat (s • (1 : ZMod 11)).val) : ZMod 11) = s
    simp
  have hmV : ∀ k, ∀ d ∈ (ProbComp.eval (gen11 k)).support,
      isElem11 (d, encNat 0) = true ∧ isElem11 (d, encNat 1) = true := by
    intro _ _ _
    simp only [isElem11]
    exact ⟨by decide, by decide⟩
  have hmG : ∀ k, ∀ d ∈ (ProbComp.eval (gen11 k)).support,
      ∃ x₀ x₁ : P11.GT.Carrier d, x₀ ≠ x₁ ∧
        encNat 0 = P11.GT.encode d x₀ ∧ encNat 1 = P11.GT.encode d x₁ :=
    fun _ _ _ => ⟨(0 : ZMod 11), (1 : ZMod 11), (by decide : (0 : ZMod 11) ≠ 1), rfl, rfl⟩
  refine ⟨bb1Break11_isPPT, hQ.1, hQ.2,
    advantage_bb1ZeroQueryDLogAdversary_eq_one P11 gen11 decodeMPK11_eq n (hExp n) (hmV n) (hmG n),
    not_bb1WordIBE_indistinguishableWithin_of_zeroQueryDLog P11 gen11 decodeMPK11_eq (r := ())
      bb1Break11_isPPT (hExp n) (hmV n) (hmG n) (by norm_num),
    not_ibeSelectiveOn_bb1WordIBE_of_zeroQueryDLog P11 gen11 decodeMPK11_polyTime decodeMPK11_eq
      (ComputableInPolyTime.const _) (ComputableInPolyTime.const _) decodeG1Exp11_polyTime hExp
      hmV hmG,
    exists_withinDBDHControl_bb1SelectiveToDBDH P11 isElem11_polyTime bb1Break11_isPPT⟩

end CslibFrontierTests.Crypto.BonehBoyenIBE
