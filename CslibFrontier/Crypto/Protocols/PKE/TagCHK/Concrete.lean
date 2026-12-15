/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PKE.TagCHK
public import CslibFrontier.Crypto.Protocols.PKE.TagCHK.Word
import CslibFrontier.Crypto.Computational.Encryption.CCA.Malleability
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete query bounds and 1-query IND-CCA2 breaks for the CHK transform

Complements `CslibFrontier.Crypto.Protocols.PKE.TagCHK` and
`CslibFrontier.Crypto.Protocols.PKE.TagCHK.Word` with concrete query-budget bounds for `TagPKE`
reductions and explicit `1`-query IND-CCA2 breaks illustrating sensitivity to one-time signature
malleability and colliding verifiable verification-key tags:

* **Typed `TagPKE` query budgets (`isQueryBounded_cca2ToSelTag_phase1`,
  `isQueryBounded_cca2ToSelTag_phase2`, `isQueryBounded_cca2ToForger`)**: `cca2ToSelTag`
  preserves `(q₁, q₂)` Phase 1/Phase 2 decryption query budgets, while
  `S.cca2ToForger encodeVK A` unconditionally makes at most `1` signing query regardless of how
  many decryption queries `A` performs.
* **Scope note (`#4088` / `#5285`)**: query-count bounds (`IsQueryBounded`,
  `CCA2AdversaryOf.IsQueryBounded`) do not bound running time or encoded machine/control-state size.
  On standard-model public-key schemes, pure query-only concrete bounds collapse via `0`-query
  adversaries, so concrete computational transfers must explicitly bound both runtime and adversary
  description size.
* **`1`-query malleable-OTS IND-CCA2 break (`malleableOtsCca2Adv`)**: when `OTS` admits a
  polynomial-time distinct verifiable signature tweak, a `0`/`1`-query strict oracle-PPT adversary
  built from `Encryption.maulAdversary` recovers the challenge bit with advantage `1`
  (`not_indcca2_word_of_malleableOTS`). This proves a conditional malleability break against
  word-level CHK (`Encryption.INDCCA2`); it does not exhibit an `EUFCMA`-preserving
  `WordSignatureScheme`.
* **`1`-query `encodeVK`-collision IND-CCA2 break (`vkCollisionCca2Adv`)**: given a deterministic
  `(vk', sig') := alt n vk ct` with `vk' ≠ vk`, `encodeVK n vk' = encodeVK n vk`, and
  `OTS.verify vk' ct sig' = true` (strictly stronger than `¬ Function.Injective (encodeVK n)`),
  a `0`/`1`-query adversary built from `Encryption.maulAdversary` recovers the challenge bit with
  advantage `1` (`advantage_cca2Game_vkCollisionCca2Adv_eq_one`), and is strict oracle-PPT when
  `alt` is polynomial-time computable (`not_indcca2_word_of_vkCollision`).

## Main definitions

* `Cslib.Crypto.Protocols.TagPKE.malleableOtsCca2Adv`: `0`/`1`-query IND-CCA2 adversary exploiting
  one-time signature malleability via `Encryption.maulAdversary`.
* `Cslib.Crypto.Protocols.TagPKE.vkCollisionCca2Adv`: `0`/`1`-query IND-CCA2 adversary exploiting
  colliding verifiable verification-key tags via `Encryption.maulAdversary`.

## Main results

* `Cslib.Crypto.Protocols.TagPKE.isQueryBounded_cca2ToSelTag_phase1`,
  `Cslib.Crypto.Protocols.TagPKE.isQueryBounded_cca2ToSelTag_phase2`,
  `Cslib.Crypto.Protocols.TagPKE.isQueryBounded_cca2ToForger`: typed concrete query-budget upper
  bounds for `TagPKE.cca2ToSelTag` and `TagPKE.cca2ToForger`.
* `Cslib.Crypto.Protocols.TagPKE.isQueryBounded_malleableOtsCca2Adv`,
  `Cslib.Crypto.Protocols.TagPKE.isPPT_malleableOtsCca2Adv`,
  `Cslib.Crypto.Protocols.TagPKE.advantage_cca2Game_malleableOtsCca2Adv_eq_one`,
  `Cslib.Crypto.Protocols.TagPKE.not_indcca2_word_of_malleableOTS`: `1`-query IND-CCA2 break from
  one-time signature malleability.
* `Cslib.Crypto.Protocols.TagPKE.isQueryBounded_vkCollisionCca2Adv`,
  `Cslib.Crypto.Protocols.TagPKE.isPPT_vkCollisionCca2Adv`,
  `Cslib.Crypto.Protocols.TagPKE.advantage_cca2Game_vkCollisionCca2Adv_eq_one`,
  `Cslib.Crypto.Protocols.TagPKE.not_indcca2_word_of_vkCollision`: `1`-query IND-CCA2 break from
  colliding verifiable verification-key tags.

## References

* [R. Canetti, S. Halevi, J. Katz, *Chosen-Ciphertext Security from Identity-Based
  Encryption*][CanettiHaleviKatz2004], EUROCRYPT 2004, LNCS 3027, Section 3, Theorem 1
  (originating selective-ID IBE-to-CCA2 transform).
* [E. Kiltz, *Chosen-Ciphertext Security from Tag-Based Encryption*][Kiltz2006], TCC 2006,
  LNCS 3876, Section 4.1, Theorem 1, p. 591 (specialized here to single-bit messages).
-/

public section

namespace Cslib.Crypto.Protocols.TagPKE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Typed `TagPKE` query bounds -/

section Typed

variable {PK SK Tag Ct VK OTSK Sig : Type}

private theorem isQueryBounded_typedSimO [DecidableEq VK]
    {OTS : Signature.Scheme VK OTSK Ct Sig} (encodeVK : VK → Tag) (vk : VK)
    (c : CHKCiphertext VK Ct Sig) :
    ((if c.vk = vk then pure none
      else if OTS.verify c.vk c.ct c.sig then ProbOracleComp.query (encodeVK c.vk, c.ct)
      else pure none :
        ProbOracleComp (fun _ : Tag × Ct => Option Bool) (Option Bool))).IsQueryBounded 1 := by
  split_ifs
  · exact .pure _ 1
  · exact ProbOracleComp.IsQueryBounded.query _
  · exact .pure _ 1

/-- Phase 1 of `TagPKE.cca2ToSelTag` preserves `A.phase1`'s decryption query budget. -/
theorem isQueryBounded_cca2ToSelTag_phase1 [DecidableEq VK]
    {OTS : Signature.Scheme VK OTSK Ct Sig} (encodeVK : VK → Tag)
    (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig))
    {q₁ : ℕ} (st : (VK × OTSK) × Option A.St) (pk : PK)
    (hq : (A.phase1 pk).IsQueryBounded q₁) :
    ((cca2ToSelTag (OTS := OTS) encodeVK A).phase1 st pk).IsQueryBounded q₁ :=
  (ProbOracleComp.IsQueryBounded.simulate (isQueryBounded_typedSimO (OTS := OTS) encodeVK st.1.1)
    hq).bind_zero_right fun _ => .pure _ 0

/-- Phase 2 of `TagPKE.cca2ToSelTag` preserves `A.phase2`'s decryption query budget. -/
theorem isQueryBounded_cca2ToSelTag_phase2 [DecidableEq VK]
    {OTS : Signature.Scheme VK OTSK Ct Sig} (encodeVK : VK → Tag)
    (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig))
    {q₂ : ℕ} (st : (VK × OTSK) × Option A.St) (ct : Ct)
    (hq : ∀ st1 c, (A.phase2 st1 c).IsQueryBounded q₂) :
    ((cca2ToSelTag (OTS := OTS) encodeVK A).phase2 st ct).IsQueryBounded q₂ := by
  rcases st with ⟨⟨vk, skOts⟩, _ | st1⟩
  · exact .pure _ q₂
  · refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
    exact ProbOracleComp.IsQueryBounded.simulate
      (isQueryBounded_typedSimO (OTS := OTS) encodeVK vk) (hq st1 _)

/-- `TagPKE.cca2ToForger` makes at most `1` signing query unconditionally (`0` queries when Phase 1
already latches a forgery, and `1` challenge signing query otherwise). -/
theorem isQueryBounded_cca2ToForger [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) (vk : VK) :
    (S.cca2ToForger (OTS := OTS) encodeVK A vk).IsQueryBounded 1 := by
  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun hit1 => ?_
  rcases hit1 with ⟨st1, _ | pair⟩
  · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
    refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => ?_
    exact ProbOracleComp.isCostBounded_sample_bind fun hit2 => by
      rcases hit2 with ⟨_, _ | _⟩ <;> exact .pure _ 0
  · exact .pure _ 1

end Typed

/-! ### `1`-query IND-CCA2 breaks via `Encryption.maulAdversary` -/

private theorem advantage_cca2Game_wordMaul_eq_one (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool)
    (maul : ℕ → List Bool → List Bool → List Bool) (n : ℕ)
    (hmaul : ∀ k ∈ (ProbComp.eval (T.keyGen n)).support,
      ∀ kOts ∈ (ProbComp.eval (OTS.keyGen n)).support,
      ∀ bit : Bool, ∀ ct ∈ (ProbComp.eval (T.encrypt n k.1 (encodeVK n kOts.1) bit)).support,
      ∀ sig ∈ (ProbComp.eval (OTS.sign kOts.2 ct)).support,
        let cWord := delimit kOts.1 ++ (delimit ct ++ sig)
        maul n k.1 cWord ≠ cWord ∧
          wordDecrypt T OTS encodeVK n (delimit k.2 ++ k.1) (maul n k.1 cWord) = some bit) :
    Game.advantage
        (ProbComp.eval (Encryption.cca2Game encBool (wordKeyGen T) (wordEncrypt T OTS encodeVK)
          (wordDecrypt T OTS encodeVK)
          (Encryption.maulAdversary (fun _ _ => false) (fun _ _ => true) maul
            (fun _ _ => encSilentOption encBool (some true))) false n))
        (ProbComp.eval (Encryption.cca2Game encBool (wordKeyGen T) (wordEncrypt T OTS encodeVK)
          (wordDecrypt T OTS encodeVK)
          (Encryption.maulAdversary (fun _ _ => false) (fun _ _ => true) maul
            (fun _ _ => encSilentOption encBool (some true))) true n)) = 1 := by
  refine Encryption.advantage_cca2GameOn_maulAdversary (valid := fun _ _ _ _ => true)
    (fun _ _ => rfl) fun bit keys hkeys cWord hcWord => ?_
  supp_cases hkeys [wordKeyGen] with ⟨k, hk, rfl⟩
  have hcWord' : cWord ∈ (ProbComp.eval (wordEncrypt T OTS encodeVK n k.1 bit)).support := by
    cases bit <;> exact hcWord
  supp_cases hcWord' [wordEncrypt] with ⟨kOts, hkOts, ct, hct, sig, hsig, rfl⟩
  obtain ⟨hne, hdec⟩ := hmaul k hk kOts hkOts bit ct hct sig hsig
  refine ⟨hne, ?_⟩
  simp only [hdec]
  cases bit <;> simp [encSilentOption, encBool]

/-! ### `1`-query IND-CCA2 break from one-time signature malleability -/

/-- A `0`/`1`-query bit 1CCA adversary exploiting signature malleability in CHK ciphertexts: chooses
`(false, true)` with `0` Phase-1 queries, extracts `(vk, ct, sig)` from the challenge word,
queries Phase-2 decryption once on `delimit vk ++ (delimit ct ++ tweak n vk sig)`, and tests
whether the reply decodes to `some true`. -/
def malleableOtsCca2Adv
    (tweak : ℕ → List Bool → List Bool → List Bool) : Encryption.CCA2Adversary :=
  Encryption.maulAdversary (fun _ _ => false) (fun _ _ => true)
    (fun n _ cWord =>
      let r₁ := dropDelimited cWord
      let vk := undelimit cWord
      let ct := undelimit r₁
      let sig := dropDelimited r₁
      delimit vk ++ (delimit ct ++ tweak n vk sig))
    (fun _ _ => encSilentOption encBool (some true))

/-- `malleableOtsCca2Adv` makes `0` Phase-1 queries and at most `1` Phase-2 query. -/
theorem isQueryBounded_malleableOtsCca2Adv
    (tweak : ℕ → List Bool → List Bool → List Bool) :
    (malleableOtsCca2Adv tweak).IsQueryBounded (fun _ => 0) (fun _ => 1) :=
  Encryption.isQueryBounded_maulAdversary _ _ _ _

/-- `malleableOtsCca2Adv` is uniformly strict oracle PPT whenever `tweak` is polynomial-time
computable. -/
theorem isPPT_malleableOtsCca2Adv
    {tweak : ℕ → List Bool → List Bool → List Bool}
    (htweak : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => tweak p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits) :
    (malleableOtsCca2Adv tweak).IsPPT := by
  refine Encryption.isPPT_maulAdversary (by realize_ppt) (by realize_ppt) ?_
    (by realize_ppt [encSilentOption, encBool])
  have := ComputableInPolyTime.delimit
  have := ComputableInPolyTime.undelimit
  have := ComputableInPolyTime.dropDelimited
  dsimp only [encKeyedInput] at htweak
  realize_ppt [Encryption.encGuessInput]

/-- Under decryption correctness for `T` at `n` and malleable `OTS` at `n`, `malleableOtsCca2Adv`
achieves word-level CHK IND-CCA2 advantage `1` with `0` Phase-1 queries and `1` Phase-2 query. -/
theorem advantage_cca2Game_malleableOtsCca2Adv_eq_one (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool)
    (tweak : ℕ → List Bool → List Bool → List Bool) (n : ℕ)
    (hT : ∀ keys ∈ (ProbComp.eval (T.keyGen n)).support, ∀ tag μ,
      ∀ ct ∈ (ProbComp.eval (T.encrypt n keys.1 tag μ)).support,
        T.decrypt n keys.2 keys.1 tag ct = some μ)
    (htweak : ∀ keys ∈ (ProbComp.eval (T.keyGen n)).support,
      ∀ kOts ∈ (ProbComp.eval (OTS.keyGen n)).support,
      ∀ bit : Bool, ∀ ct ∈ (ProbComp.eval (T.encrypt n keys.1 (encodeVK n kOts.1) bit)).support,
      ∀ sig ∈ (ProbComp.eval (OTS.sign kOts.2 ct)).support,
        tweak n kOts.1 sig ≠ sig ∧
          OTS.verify kOts.1 ct (tweak n kOts.1 sig) = true) :
    Game.advantage
        (ProbComp.eval (Encryption.cca2Game encBool (wordKeyGen T) (wordEncrypt T OTS encodeVK)
          (wordDecrypt T OTS encodeVK) (malleableOtsCca2Adv tweak) false n))
        (ProbComp.eval (Encryption.cca2Game encBool (wordKeyGen T) (wordEncrypt T OTS encodeVK)
          (wordDecrypt T OTS encodeVK) (malleableOtsCca2Adv tweak) true n)) = 1 := by
  refine advantage_cca2Game_wordMaul_eq_one T OTS encodeVK _ n fun k hk kOts hkOts bit ct hct
      sig hsig => ?_
  obtain ⟨hne, hv⟩ := htweak k hk kOts hkOts bit ct hct sig hsig
  simp only [undelimit_delimit_append, dropDelimited_delimit_append]
  refine ⟨fun h => hne (List.append_cancel_left (List.append_cancel_left h)), ?_⟩
  simp only [wordDecrypt, undelimit_delimit_append, dropDelimited_delimit_append, beq_self_eq_true,
    hv, Bool.and_self, ↓reduceIte]
  exact hT k hk (encodeVK n kOts.1) bit ct hct

/-- Word-level CHK cannot satisfy `Encryption.INDCCA2` for a correct `T` when `OTS` admits a
polynomial-time computable verifiable signature tweak frequently across `n`. -/
theorem not_indcca2_word_of_malleableOTS (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool)
    {tweak : ℕ → List Bool → List Bool → List Bool}
    (hT : T.Correct)
    (htweakPoly : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => tweak p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (htweak : ∃ᶠ n in Filter.atTop,
      ∀ keys ∈ (ProbComp.eval (T.keyGen n)).support,
      ∀ kOts ∈ (ProbComp.eval (OTS.keyGen n)).support,
      ∀ bit : Bool, ∀ ct ∈ (ProbComp.eval (T.encrypt n keys.1 (encodeVK n kOts.1) bit)).support,
      ∀ sig ∈ (ProbComp.eval (OTS.sign kOts.2 ct)).support,
        tweak n kOts.1 sig ≠ sig ∧
          OTS.verify kOts.1 ct (tweak n kOts.1 sig) = true) :
    ¬ Encryption.INDCCA2 (wordKeyGen T) (wordEncrypt T OTS encodeVK)
      (wordDecrypt T OTS encodeVK) := by
  intro hcca
  refine not_negligible_of_frequently_ge (c := 1) one_ne_zero ?_
    (hcca (malleableOtsCca2Adv tweak) (isPPT_malleableOtsCca2Adv htweakPoly))
  exact htweak.mono fun n hn =>
    (advantage_cca2Game_malleableOtsCca2Adv_eq_one T OTS encodeVK tweak n (hT n) hn).ge

/-! ### `1`-query IND-CCA2 break from colliding verifiable tags -/

/-- A `0`/`1`-query bit 1CCA adversary exploiting colliding verifiable verification-key tags:
chooses `(false, true)` with `0` Phase-1 queries, computes `(vk', sig') := alt n vk ct`
(intended to satisfy `vk' ≠ vk`, `encodeVK n vk' = encodeVK n vk`, and
`OTS.verify vk' ct sig' = true`), queries Phase-2 decryption once on
`delimit vk' ++ (delimit ct ++ sig')`, and tests whether the reply decodes to `some true`. -/
def vkCollisionCca2Adv
    (alt : ℕ → List Bool → List Bool → List Bool × List Bool) :
    Encryption.CCA2Adversary :=
  Encryption.maulAdversary (fun _ _ => false) (fun _ _ => true)
    (fun n _ cWord =>
      let r₁ := dropDelimited cWord
      let vk := undelimit cWord
      let ct := undelimit r₁
      let p := alt n vk ct
      delimit p.1 ++ (delimit ct ++ p.2))
    (fun _ _ => encSilentOption encBool (some true))

/-- `vkCollisionCca2Adv` makes `0` Phase-1 queries and at most `1` Phase-2 query. -/
theorem isQueryBounded_vkCollisionCca2Adv
    (alt : ℕ → List Bool → List Bool → List Bool × List Bool) :
    (vkCollisionCca2Adv alt).IsQueryBounded (fun _ => 0) (fun _ => 1) :=
  Encryption.isQueryBounded_maulAdversary _ _ _ _

/-- `vkCollisionCca2Adv` is uniformly strict oracle PPT whenever `alt` is polynomial-time
computable. -/
theorem isPPT_vkCollisionCca2Adv
    {alt : ℕ → List Bool → List Bool → List Bool × List Bool}
    (halt : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => alt p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits)) :
    (vkCollisionCca2Adv alt).IsPPT := by
  refine Encryption.isPPT_maulAdversary (by realize_ppt) (by realize_ppt) ?_
    (by realize_ppt [encSilentOption, encBool])
  have := ComputableInPolyTime.delimit
  have := ComputableInPolyTime.undelimit
  have := ComputableInPolyTime.dropDelimited
  dsimp only [encKeyedInput] at halt
  realize_ppt [Encryption.encGuessInput]

/-- Under decryption correctness for `T` at `n` and a colliding verifiable `(vk', sig')` at `n`,
`vkCollisionCca2Adv` achieves word-level CHK IND-CCA2 advantage `1` in `1` decryption query. -/
theorem advantage_cca2Game_vkCollisionCca2Adv_eq_one (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool)
    (alt : ℕ → List Bool → List Bool → List Bool × List Bool) (n : ℕ)
    (hT : ∀ keys ∈ (ProbComp.eval (T.keyGen n)).support, ∀ tag μ,
      ∀ ct ∈ (ProbComp.eval (T.encrypt n keys.1 tag μ)).support,
        T.decrypt n keys.2 keys.1 tag ct = some μ)
    (halt : ∀ keys ∈ (ProbComp.eval (T.keyGen n)).support,
      ∀ kOts ∈ (ProbComp.eval (OTS.keyGen n)).support,
      ∀ bit : Bool, ∀ ct ∈ (ProbComp.eval (T.encrypt n keys.1 (encodeVK n kOts.1) bit)).support,
        (alt n kOts.1 ct).1 ≠ kOts.1 ∧
          encodeVK n (alt n kOts.1 ct).1 = encodeVK n kOts.1 ∧
          OTS.verify (alt n kOts.1 ct).1 ct (alt n kOts.1 ct).2 = true) :
    Game.advantage
        (ProbComp.eval (Encryption.cca2Game encBool (wordKeyGen T) (wordEncrypt T OTS encodeVK)
          (wordDecrypt T OTS encodeVK) (vkCollisionCca2Adv alt) false n))
        (ProbComp.eval (Encryption.cca2Game encBool (wordKeyGen T) (wordEncrypt T OTS encodeVK)
          (wordDecrypt T OTS encodeVK) (vkCollisionCca2Adv alt) true n)) = 1 := by
  refine advantage_cca2Game_wordMaul_eq_one T OTS encodeVK _ n fun k hk kOts hkOts bit ct hct
      _ _ => ?_
  obtain ⟨hne, henc, hv⟩ := halt k hk kOts hkOts bit ct hct
  simp only [undelimit_delimit_append, dropDelimited_delimit_append]
  refine ⟨fun h => hne (by simpa [undelimit_delimit_append] using congrArg undelimit h), ?_⟩
  simp only [wordDecrypt, undelimit_delimit_append, dropDelimited_delimit_append, beq_self_eq_true,
    hv, Bool.and_self, ↓reduceIte, henc]
  exact hT k hk (encodeVK n kOts.1) bit ct hct

/-- Word-level CHK cannot satisfy `Encryption.INDCCA2` for a correct `T` when an attacker can
efficiently produce a verifying alternative `(vk', sig')` colliding with `encodeVK n vk`
frequently across `n`. -/
theorem not_indcca2_word_of_vkCollision (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool)
    {alt : ℕ → List Bool → List Bool → List Bool × List Bool}
    (hT : T.Correct)
    (haltPoly : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => alt p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (halt : ∃ᶠ n in Filter.atTop,
      ∀ keys ∈ (ProbComp.eval (T.keyGen n)).support,
      ∀ kOts ∈ (ProbComp.eval (OTS.keyGen n)).support,
      ∀ bit : Bool, ∀ ct ∈ (ProbComp.eval (T.encrypt n keys.1 (encodeVK n kOts.1) bit)).support,
        (alt n kOts.1 ct).1 ≠ kOts.1 ∧
          encodeVK n (alt n kOts.1 ct).1 = encodeVK n kOts.1 ∧
          OTS.verify (alt n kOts.1 ct).1 ct (alt n kOts.1 ct).2 = true) :
    ¬ Encryption.INDCCA2 (wordKeyGen T) (wordEncrypt T OTS encodeVK)
      (wordDecrypt T OTS encodeVK) := by
  intro hcca
  refine not_negligible_of_frequently_ge (c := 1) one_ne_zero ?_
    (hcca (vkCollisionCca2Adv alt) (isPPT_vkCollisionCca2Adv haltPoly))
  exact halt.mono fun n hn =>
    (advantage_cca2Game_vkCollisionCca2Adv_eq_one T OTS encodeVK alt n (hT n) hn).ge

end Cslib.Crypto.Protocols.TagPKE
