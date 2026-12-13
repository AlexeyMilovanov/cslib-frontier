/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Computational.MasseyOmura.Scheme
import CslibFrontier.Crypto.Protocols.MasseyOmura

/-!
# Tests for `Cslib.Crypto.Protocols.MasseyOmura` and word-level Massey–Omura scheme

Concrete checked witnesses, negative boundary tests, and `enc_structure` framing guards:
1. Algebraic `(ZMod 11)ˣ` round-trip, passive quadratic-residuosity and subgroup leakage on pass 1,
   non-coprime exponent (`e = 2`) boundary, and additive XOR-OTP cancellation on `Fin 2 → ZMod 2`.
2. Framing-preservation guards for `encMOKeyPair`, `encMOKeyPairs`, `encMOTranscript`,
   `encMOExecOutput`, and `encMOMitMReply`.
3. Word-level Schnorr-group (`p = 23, q = 11, g = 2`) key derivation, unit clamping of `r = 0`,
   three-pass round-trip, wrong-key rejection, identity fixed point, and active MitM recovery.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MasseyOmura

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Probability.PMF
open Cslib.Crypto.Protocols.MasseyOmura Turing.MultiTapeTM

/-! ### Algebraic `(ZMod 11)ˣ` and XOR-OTP witnesses -/

private def msgQR : (ZMod 11)ˣ := ⟨3, 4, by decide, by decide⟩
private def msgNQR : (ZMod 11)ˣ := ⟨2, 6, by decide, by decide⟩
private def genOrder5 : (ZMod 11)ˣ := ⟨4, 3, by decide, by decide⟩

private theorem validKey_3_7 : ValidKey (ZMod 11)ˣ 3 7 :=
  validKey_zmodUnits (by decide)

example :
    (run 3 9 7 msgQR).pass1 ≠ msgQR ∧
      run 3 9 7 msgQR ≠ run 3 9 7 msgNQR ∧
      ∀ m : (ZMod 11)ˣ, decrypt 9 (run 3 9 7 m) = m := by
  decide

private theorem not_isSquare_msgNQR : ¬ IsSquare msgNQR := by
  rintro ⟨r, hr⟩
  revert r
  decide

example :
    IsSquare (run 3 9 7 msgQR).pass1 ∧ ¬ IsSquare (run 3 9 7 msgNQR).pass1 := by
  refine ⟨⟨genOrder5, by decide⟩, ?_⟩
  exact fun h => not_isSquare_msgNQR ((isSquare_pow_iff validKey_3_7 msgNQR).mp h)

example :
    (run 3 9 7 msgQR).pass1 ∈ Subgroup.zpowers genOrder5 ∧
      (run 3 9 7 msgNQR).pass1 ∉ Subgroup.zpowers genOrder5 := by
  have hQR : msgQR ∈ Subgroup.zpowers genOrder5 := ⟨(4 : ℤ), by decide⟩
  have hNQR : msgNQR ∉ Subgroup.zpowers genOrder5 := by
    rintro ⟨k, hk⟩
    dsimp only at hk
    rw [← zpow_mod_card, ZMod.card_units_eq_totient,
      Nat.totient_prime (by decide : Nat.Prime 11)] at hk
    change genOrder5 ^ (k % (10 : ℤ)) = msgNQR at hk
    have hFin : ∀ r : Fin 10, genOrder5 ^ r.val ≠ msgNQR := by decide
    have hnn : 0 ≤ k % 10 := Int.emod_nonneg k (by decide)
    have hlt : k % 10 < 10 := Int.emod_lt_of_pos k (by decide)
    exact hFin ⟨(k % 10).toNat, by omega⟩ <| by
      rw [← zpow_natCast, Fin.val_mk, Int.toNat_of_nonneg hnn]
      exact hk
  exact ⟨(mem_subgroup_pow_iff (Subgroup.zpowers genOrder5) validKey_3_7 msgQR).mpr hQR,
    fun h => hNQR ((mem_subgroup_pow_iff (Subgroup.zpowers genOrder5) validKey_3_7 msgNQR).mp h)⟩

example : ¬ ∃ d : ℕ, ValidKey (ZMod 11)ˣ 2 d := by
  rintro ⟨d, hd⟩
  have hsq : (-1 : (ZMod 11)ˣ) ^ 2 = (1 : (ZMod 11)ˣ) ^ 2 := by decide
  have hneg : (-1 : (ZMod 11)ˣ) = (1 : (ZMod 11)ˣ) := by
    calc
      (-1 : (ZMod 11)ˣ) = ((-1 : (ZMod 11)ˣ) ^ 2) ^ d := (hd (-1)).symm
      _ = ((1 : (ZMod 11)ˣ) ^ 2) ^ d := congrArg (· ^ d) hsq
      _ = (1 : (ZMod 11)ˣ) := hd 1
  exact (by decide : (-1 : (ZMod 11)ˣ) ≠ 1) hneg

example :
    ((uniformOfFintype (ZMod 11)ˣ).map (· ^ 3)) msgNQR = (10 : ENNReal)⁻¹ ∧
      ((uniformOfFintype (ZMod 11)ˣ).map (· ^ 2)) msgNQR = 0 := by
  refine ⟨?_, ?_⟩
  · rw [map_pow_uniform validKey_3_7, uniformOfFintype_apply, ZMod.card_units_eq_totient,
      Nat.totient_prime (by decide : Nat.Prime 11)]
    change ((10 : ℕ) : ENNReal)⁻¹ = (10 : ENNReal)⁻¹
    rfl
  · rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
    rintro ⟨x, -, hx⟩
    exact not_isSquare_msgNQR ⟨x, by simpa only [pow_two] using hx.symm⟩

private def xorMsg : Fin 2 → ZMod 2 := ![1, 0]
private def xorKeyA : Fin 2 → ZMod 2 := ![1, 1]
private def xorKeyB : Fin 2 → ZMod 2 := ![0, 1]

example :
    (addRun xorKeyA xorKeyB xorMsg).pass1 ≠ xorMsg ∧
      (∀ kA kB m : Fin 2 → ZMod 2,
        addDecrypt kB (addRun kA kB m) = m ∧
          addRecover (addRun kA kB m) = m ∧
          (addRun kA kB m).pass1 + (addRun kA kB m).pass2 + (addRun kA kB m).pass3 = m) := by
  decide

/-! ### Framing-preservation guards for `enc_structure` records -/

example (kp : MasseyOmuraKeyPair) :
    encMOKeyPair kp = encProd encNat encNat (kp.encExp, kp.decExp) :=
  rfl

example (kps : MasseyOmuraKeyPairs) :
    encMOKeyPairs kps = encProd encMOKeyPair encMOKeyPair (kps.alice, kps.bob) :=
  rfl

example (t : Transcript (List Bool)) :
    encMOTranscript t = encProd encBits (encProd encBits encBits) (t.pass1, t.pass2, t.pass3) :=
  rfl

example (out : MasseyOmuraExecOutput) :
    encMOExecOutput out = encProd encMOTranscript encBits (out.transcript, out.plaintext) :=
  rfl

example (r : MasseyOmuraMitMReply) :
    encMOMitMReply r = encProd encBits encNat (r.pass2, r.decExp) :=
  rfl

/-! ### Concrete Schnorr-group checks (`p = 23, q = 11, g = 2`) -/

private def d23 : schnorrGroups.Desc :=
  (⟨23, 11, 2, by decide, by decide, by decide, by decide, by decide⟩ : SchnorrGroup.Desc)

private def msgWord4 : List Bool := [false, false, true]
private def idWord : List Bool := [true]

example :
    schnorrGroups.masseyOmuraKeyPair d23 0 = ⟨1, 1⟩ ∧
      schnorrGroups.masseyOmuraKeyPair d23 3 = ⟨3, 4⟩ ∧
      schnorrGroups.masseyOmuraKeyPair d23 5 = ⟨5, 9⟩ := by
  have hord : schnorrGroups.order d23 = 11 := rfl
  have hu0 : unitOrOne 11 0 = 1 := by decide
  have hu3 : unitOrOne 11 3 = 3 := by decide
  have hu5 : unitOrOne 11 5 = 5 := by decide
  have h34 : (3 : ZMod 11) * 4 = 1 := by decide
  have h3ne : (3 : ZMod 11) ≠ 0 := by decide
  have h59 : (5 : ZMod 11) * 9 = 1 := by decide
  have h5ne : (5 : ZMod 11) ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hi1 : (1 : ZMod 11)⁻¹ = 1 := by simp
  have hi3 : (3 : ZMod 11)⁻¹ = 4 := by
    calc (3 : ZMod 11)⁻¹ = (3 : ZMod 11)⁻¹ * (3 * 4) := by rw [h34, mul_one]
      _ = 4 := inv_mul_cancel_left₀ h3ne 4
  have hi5 : (5 : ZMod 11)⁻¹ = 9 := by
    calc (5 : ZMod 11)⁻¹ = (5 : ZMod 11)⁻¹ * (5 * 9) := by rw [h59, mul_one]
      _ = 9 := inv_mul_cancel_left₀ h5ne 9
  simp only [masseyOmuraKeyPair, hord, hu0, hu3, hu5]
  rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide),
    BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide),
    BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide)]
  norm_cast
  rw [hi1, hi3, hi5]
  exact ⟨rfl, rfl, rfl⟩

example :
    let t := schnorrGroups.masseyOmuraRun d23 3 5 4 msgWord4
    let c₁ := schnorrGroups.masseyOmuraPass1 d23 3 msgWord4
    let c₂' := schnorrGroups.masseyOmuraPass2 d23 7 c₁
    let c₃' := schnorrGroups.masseyOmuraPass3 d23 4 c₂'
    t.pass1 ≠ msgWord4 ∧
      schnorrGroups.masseyOmuraDecrypt d23 9 t = msgWord4 ∧
      schnorrGroups.masseyOmuraDecrypt d23 2 t ≠ msgWord4 ∧
      schnorrGroups.masseyOmuraRun d23 3 5 4 idWord = ⟨idWord, idWord, idWord⟩ ∧
      schnorrGroups.masseyOmuraMitMRecover d23 8 c₃' = msgWord4 := by
  decide

end CslibFrontierTests.Crypto.MasseyOmura
