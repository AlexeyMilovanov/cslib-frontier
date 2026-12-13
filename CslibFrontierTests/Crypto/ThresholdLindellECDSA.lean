/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA
import CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA.Word
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum

/-!
# Tests for Lindell '17 Two-Party ECDSA Building Blocks

Concrete executable and theorem-level non-vacuity witnesses and negative boundary tests for
`Cslib.Crypto.Protocols.Threshold.LindellECDSA`:

* **Concrete non-vacuity witness (`q = 7`, `N = 29 * 41 = 1189`, `B_ρ = 140`, `G = ZMod 7`)**:
  instantiates `lindell2PSign_correct`, `lindell_party1_session_view_stat_sim_le` (`≤ 1 / 20`),
  `lindell_modulus_sizing_bound` (`σ = 4`), and `lindell_malformed_c3_verify_eq_decide`
  separating `x₁_lo = 2 < 4` (`true`) from `x₁_hi = 5 ≥ 4` (`false`).
* **Elliptic-curve 2-to-1 `rx` symmetry witness**: instantiates
  `lindell_malformed_c3_verify_eq_decide` on the genuine non-injective 2-to-1 projection
  `rxSquare a = a ^ 2` (`rxSquare (-a) = rxSquare a`) over `ZMod 7`.
* **Semi-honest Corrupt-Party-2 hybrid witness**: exercises `lindellParty2RealView`,
  `lindellParty2HybridView`, and `eval_lindellParty2RealView_eq_hybrid` at `q = 7, N = 1189`.
* **Negative boundaries**:
  - Violating `B_ρ * q + q ^ 2 ≤ N` (`B_ρ = 200` with `ρ = 180`) causes wraparound modulo `1189` so
    `lindell2PSign` disagrees with `ecdsaSign` and fails `ecdsaVerify`.
  - Degenerate zero-coordinate signatures `(0, s)` and `(r, 0)` are rejected by `ecdsaVerify`.
* **Word-level Schnorr-group witness (`(p, q, g) = (23, 11, 2)`, `N = 59 * 61 = 3599`,
  `B_ρ = 300`, `n = 6`)**: exercises concrete executable word signing (`q = 5, N = 11 * 13 = 143`,
  `lindellWordParty1Finish` on `lindellWordScaleAddC3`), `LindellWordSchedule schnorrGroups`,
  `lindellWordParty1Finish_mem_support_lindellWordParty2Msg`,
  `closeTo_lindellWordParty1RealView_simView`, and `isPPTOn_lindellWordParty1SimView`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ThresholdLindellECDSA

open Cslib Cslib.Crypto Cslib.Crypto.Paillier Turing.MultiTapeTM
open Cslib.Crypto.Protocols.Threshold Cslib.Probability
open scoped Cslib.Probability.PMF ENNReal

private theorem prime_7 : Nat.Prime 7 := by decide
private theorem prime_29 : Nat.Prime 29 := by decide
private theorem prime_41 : Nat.Prime 41 := by decide

private theorem totient_1189 : (1189 : ℕ).totient = 1120 := by
  have h : (1189 : ℕ) = 29 * 41 := by norm_num
  rw [h, Nat.totient_mul ((Nat.coprime_primes prime_29 prime_41).mpr (by decide)),
    Nat.totient_prime prime_29, Nat.totient_prime prime_41]

private theorem coprime_1189_totient : (1189 : ℕ).Coprime (1189 : ℕ).totient := by
  rw [totient_1189]
  decide

section Concrete

local instance : Fact (Nat.Prime 7) := ⟨prime_7⟩

private theorem ecdsaSign_snd_ne_zero_zmod7 (rx : ZMod 7 → ZMod 7) (x k : (ZMod 7)ˣ)
    (m' : ZMod 7) (hnum : m' + rx ((k : ZMod 7) • (1 : ZMod 7)) * (x : ZMod 7) ≠ 0) :
    (ecdsaSign (1 : ZMod 7) rx x k m').2 ≠ 0 := by
  intro h0
  have hmul : (k : ZMod 7) * (ecdsaSign (1 : ZMod 7) rx x k m').2 = 0 := by
    rw [h0, mul_zero]
  rw [ecdsaSign] at hmul
  dsimp only at hmul
  rw [mul_inv_cancel_left₀ (Units.ne_zero k)] at hmul
  simpa only [mul_assoc] using hnum hmul

private theorem k1_mul_inv_k1k2_zmod7 (k₁ k₂ : (ZMod 7)ˣ) :
    (k₁ : ZMod 7) * ((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7)⁻¹ = (k₂ : ZMod 7)⁻¹ := by
  rw [Units.val_mul, mul_inv, mul_inv_cancel_left₀ (Units.ne_zero k₁)]

private theorem two_mul_k1_ecdsaSign_ne_1189 (rx : ZMod 7 → ZMod 7) (x₁ x₂ k₁ : (ZMod 7)ˣ)
    (h : 2 * (5 : ZMod 7) * (2 + rx (((k₁ * Units.mk0 (3 : ZMod 7) (by decide) : (ZMod 7)ˣ) :
      ZMod 7) • (1 : ZMod 7)) * ((x₁ * x₂ : (ZMod 7)ˣ) : ZMod 7)) ≠ (1189 : ZMod 7)) :
    2 * (k₁ : ZMod 7) * (ecdsaSign (1 : ZMod 7) rx (x₁ * x₂)
      (k₁ * Units.mk0 (3 : ZMod 7) (by decide)) 2).2 ≠ (1189 : ZMod 7) := by
  rw [mul_assoc, ecdsaSign]
  dsimp only
  rw [← mul_assoc (k₁ : ZMod 7), k1_mul_inv_k1k2_zmod7,
    show ((Units.mk0 (3 : ZMod 7) (by decide) : (ZMod 7)ˣ) : ZMod 7)⁻¹ = 5 from
      inv_eq_of_mul_eq_one_right (by decide)]
  simpa only [mul_assoc] using h

/-- Concrete non-vacuity witness at `q = 7`, `N = 29 * 41 = 1189`, `B_ρ = 140` over `G = ZMod 7`
(`g = 1`, `rx = id`), certifying correctness, full-session Corrupt-Party-1 statistical simulation
(`≤ 1 / 20`), modulus sizing (`σ = 4`), and active 1-bit selective-failure separation at `τ = 4`. -/
theorem witness_lindell_q7_N1189 :
    let x₁_lo : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let x₁_hi : (ZMod 7)ˣ := Units.mk0 (5 : ZMod 7) (by decide)
    let x₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let k₁ : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let k₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let c_key_lo : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁_lo : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let c_key_hi : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁_hi : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let r : ZMod 7 := id (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7))
    (ecdsaVerify (1 : ZMod 7) id (lindellJointPublicKey (1 : ZMod 7) x₁_lo x₂) 2
      (lindell2PSign 1189 (B_ρ := 140) (1 : ZMod 7) id c_key_lo x₂ k₁ k₂ 2
        ⟨50, by omega⟩ 1) = true) ∧
    (dist (lindellParty1RealView 1189 140 (1 : ZMod 7) id c_key_lo x₁_lo k₁ 2)
      (lindellParty1SimView 1189 140 (1 : ZMod 7) id x₁_lo k₁ 2) ≤ (1 : ℝ) / 20) ∧
    (7 ^ 2 * 2 ^ 4 + 7 ^ 2 ≤ 1189) ∧
    (ecdsaVerify (1 : ZMod 7) id (lindellJointPublicKey (1 : ZMod 7) x₁_lo x₂) 2
      (r, lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁
        (lindellMaliciousC3 1189 7 c_key_lo
          (lindellMtilde k₂ 2) (lindellVtilde k₂ x₂ r) 4 1)) = true) ∧
    (ecdsaVerify (1 : ZMod 7) id (lindellJointPublicKey (1 : ZMod 7) x₁_hi x₂) 2
      (r, lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁
        (lindellMaliciousC3 1189 7 c_key_hi
          (lindellMtilde k₂ 2) (lindellVtilde k₂ x₂ r) 4 1)) = false) := by
  intro x₁_lo x₁_hi x₂ k₁ k₂ c_key_lo c_key_hi r
  have hc_lo : c_key_lo ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁_lo : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hc_hi : c_key_hi ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁_hi : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hguard : 140 * 7 + 7 ^ 2 ≤ 1189 := by norm_num
  have hcop : (1189 : ℕ).Coprime (1189 : ℕ).totient := coprime_1189_totient
  have hndvd : ¬ (7 : ℕ) ∣ 1189 := by decide
  have hsym : ∀ a b : ZMod 7, id (a • (1 : ZMod 7)) = id (b • (1 : ZMod 7)) → a = b ∨ a = -b := by
    intro a b hab
    exact Or.inl (by simpa only [id_eq, smul_eq_mul, mul_one] using hab)
  have hsig_eq := lindell2PSign_eq_ecdsaSign (B_ρ := 140) hcop hguard
    (1 : ZMod 7) id hc_lo x₂ k₁ k₂ 2 ⟨50, by omega⟩ 1
  have hr_ne : (ecdsaSign (1 : ZMod 7) id (x₁_lo * x₂) (k₁ * k₂) 2).1 ≠ 0 := by decide
  have hs_lo_ne := ecdsaSign_snd_ne_zero_zmod7 id (x₁_lo * x₂) (k₁ * k₂) 2 (by decide)
  have hs_hi_ne := ecdsaSign_snd_ne_zero_zmod7 id (x₁_hi * x₂) (k₁ * k₂) 2 (by decide)
  have hne_neg_lo : 2 * (k₁ : ZMod 7) * (ecdsaSign (1 : ZMod 7) id (x₁_lo * x₂) (k₁ * k₂) 2).2 ≠
      (1189 : ZMod 7) := two_mul_k1_ecdsaSign_ne_1189 id x₁_lo x₂ k₁ (by decide)
  have hne_neg_hi : 2 * (k₁ : ZMod 7) * (ecdsaSign (1 : ZMod 7) id (x₁_hi * x₂) (k₁ * k₂) 2).2 ≠
      (1189 : ZMod 7) := two_mul_k1_ecdsaSign_ne_1189 id x₁_hi x₂ k₁ (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact lindell2PSign_correct hcop hguard (1 : ZMod 7) id hc_lo x₂ k₁ k₂ 2 ⟨50, by omega⟩ 1
      (hsig_eq ▸ hr_ne) (hsig_eq ▸ hs_lo_ne)
  · exact (lindell_party1_session_view_stat_sim_le 1189 140 (1 : ZMod 7) id hcop hguard hc_lo k₁
      2).trans_eq (by norm_num)
  · exact @lindell_modulus_sizing_bound 7 1189 140 4 ⟨by norm_num⟩ hguard (by norm_num)
  · exact (lindell_malformed_c3_verify_eq_decide hcop hndvd (by norm_num)
      (by decide) (by decide) (1 : ZMod 7) id hsym hc_lo x₂ k₁ k₂ 2 1 hr_ne hs_lo_ne
      (by simpa [mul_assoc] using hne_neg_lo)).trans (by decide)
  · exact (lindell_malformed_c3_verify_eq_decide hcop hndvd (by norm_num)
      (by decide) (by decide) (1 : ZMod 7) id hsym hc_hi x₂ k₁ k₂ 2 1 hr_ne hs_hi_ne
      (by simpa [mul_assoc] using hne_neg_hi)).trans (by decide)

/-- Genuine elliptic-curve-style 2-to-1 `x`-coordinate map `a ↦ a ^ 2` on `ZMod 7`: it satisfies
`rxSquare ((-a) • 1) = rxSquare (a • 1)` (non-injective, matching `(r, s) ↔ (r, -s)` on an odd-order
curve) while still separating `x₁_lo = 2 < 4` (`true`) from `x₁_hi = 5 ≥ 4` (`false`) under
`lindell_malformed_c3_verify_eq_decide`. -/
theorem witness_lindell_ec_rxSquare_q7_N1189 :
    let rxSquare : ZMod 7 → ZMod 7 := fun a => a ^ 2
    let x₁_lo : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let x₁_hi : (ZMod 7)ˣ := Units.mk0 (5 : ZMod 7) (by decide)
    let x₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let k₁ : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let k₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let c_key_lo : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁_lo : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let c_key_hi : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁_hi : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let r : ZMod 7 := rxSquare (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7))
    (¬ Function.Injective fun a : ZMod 7 => rxSquare (a • (1 : ZMod 7))) ∧
    (ecdsaVerify (1 : ZMod 7) rxSquare (lindellJointPublicKey (1 : ZMod 7) x₁_lo x₂) 2
      (r, lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁
        (lindellMaliciousC3 1189 7 c_key_lo
          (lindellMtilde k₂ 2) (lindellVtilde k₂ x₂ r) 4 1)) = true) ∧
    (ecdsaVerify (1 : ZMod 7) rxSquare (lindellJointPublicKey (1 : ZMod 7) x₁_hi x₂) 2
      (r, lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁
        (lindellMaliciousC3 1189 7 c_key_hi
          (lindellMtilde k₂ 2) (lindellVtilde k₂ x₂ r) 4 1)) = false) := by
  intro rxSquare x₁_lo x₁_hi x₂ k₁ k₂ c_key_lo c_key_hi r
  have hc_lo : c_key_lo ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁_lo : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hc_hi : c_key_hi ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁_hi : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hsym : ∀ a b : ZMod 7, rxSquare (a • (1 : ZMod 7)) = rxSquare (b • (1 : ZMod 7)) →
      a = b ∨ a = -b := by
    intro a b hab
    simpa [rxSquare, sq_eq_sq_iff_eq_or_eq_neg] using hab
  have hr_ne : (ecdsaSign (1 : ZMod 7) rxSquare (x₁_lo * x₂) (k₁ * k₂) 2).1 ≠ 0 := by decide
  have hs_lo_ne := ecdsaSign_snd_ne_zero_zmod7 rxSquare (x₁_lo * x₂) (k₁ * k₂) 2 (by decide)
  have hs_hi_ne := ecdsaSign_snd_ne_zero_zmod7 rxSquare (x₁_hi * x₂) (k₁ * k₂) 2 (by decide)
  have hne_neg_lo : 2 * (k₁ : ZMod 7) *
      (ecdsaSign (1 : ZMod 7) rxSquare (x₁_lo * x₂) (k₁ * k₂) 2).2 ≠ (1189 : ZMod 7) :=
    two_mul_k1_ecdsaSign_ne_1189 rxSquare x₁_lo x₂ k₁ (by decide)
  have hne_neg_hi : 2 * (k₁ : ZMod 7) *
      (ecdsaSign (1 : ZMod 7) rxSquare (x₁_hi * x₂) (k₁ * k₂) 2).2 ≠ (1189 : ZMod 7) :=
    two_mul_k1_ecdsaSign_ne_1189 rxSquare x₁_hi x₂ k₁ (by decide)
  refine ⟨fun hinj => absurd (hinj (a₁ := (1 : ZMod 7)) (a₂ := (6 : ZMod 7)) (by decide))
    (by decide), ?_, ?_⟩
  · exact (lindell_malformed_c3_verify_eq_decide coprime_1189_totient (by decide) (by norm_num)
      (by decide) (by decide) (1 : ZMod 7) rxSquare hsym hc_lo x₂ k₁ k₂ 2 1 hr_ne hs_lo_ne
      hne_neg_lo).trans (by decide)
  · exact (lindell_malformed_c3_verify_eq_decide coprime_1189_totient (by decide) (by norm_num)
      (by decide) (by decide) (1 : ZMod 7) rxSquare hsym hc_hi x₂ k₁ k₂ 2 1 hr_ne hs_hi_ne
      hne_neg_hi).trans (by decide)

/-- Concrete non-vacuity witness for semi-honest Section 3B (`lindellParty2RealView`,
`lindellParty2HybridView`, and `eval_lindellParty2RealView_eq_hybrid`) at `q = 7, N = 1189`: the
real and Schnorr-HVZK hybrid view laws coincide, and any view in the hybrid support preserves
`v.state.pk = x₂ • v.state.pk1`. -/
theorem witness_lindell_party2_q7_N1189 :
    let x₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let k₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let ι : ZMod 7 ↪ ZMod 7 := Function.Embedding.refl (ZMod 7)
    ProbComp.eval (lindellParty2RealView 1189 ι (1 : ZMod 7) id x₂ k₂ 2) =
        ProbComp.eval (lindellParty2HybridView 1189 ι (1 : ZMod 7) id x₂ k₂ 2) ∧
      ∀ v ∈ (ProbComp.eval (lindellParty2HybridView 1189 ι (1 : ZMod 7) id x₂ k₂ 2)).support,
        v.state.pk = (x₂ : ZMod 7) • v.state.pk1 := by
  intro x₂ k₂ ι
  refine ⟨eval_lindellParty2RealView_eq_hybrid 1189 ι (1 : ZMod 7) id x₂ k₂ 2, fun v hv => ?_⟩
  simp only [lindellParty2HybridView, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hv
  dsimp only
  rw [smul_smul, mul_inv_cancel₀ (Units.ne_zero x₂), one_smul]

/-- **Negative boundary (guard violation causes wraparound corruption)**: setting `B_ρ = 200` at
`q = 7`, `N = 1189` violates `B_ρ * q + q ^ 2 ≤ N` (`200 * 7 + 49 = 1449 > 1189`), and at `ρ = 180`
the plaintext `180 * 7 + m̃ + ṽ * x₁ ≥ 1260` wraps around modulo `1189`, causing `lindell2PSign`
to differ from `ecdsaSign` and fail `ecdsaVerify`. -/
theorem boundary_guard_violation_corrupts_sig :
    let x₁ : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let x₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let k₁ : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let k₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let c_key : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁ : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let sig_mal := lindell2PSign 1189 (B_ρ := 200) (1 : ZMod 7) id c_key x₂ k₁ k₂ 2
      ⟨180, by omega⟩ 1
    sig_mal ≠ ecdsaSign (1 : ZMod 7) id (x₁ * x₂) (k₁ * k₂) 2 ∧
      ecdsaVerify (1 : ZMod 7) id (lindellJointPublicKey (1 : ZMod 7) x₁ x₂) 2 sig_mal = false := by
  intro x₁ x₂ k₁ k₂ c_key sig_mal
  have hc : c_key ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁ : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hdec : paillierDecrypt 1189 (1189 : ℕ).totient
      (lindellParty2Msg 1189 7 200 c_key x₂ k₂
        (id (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7))) 2 ⟨180, by omega⟩ 1) =
      ((180 * 7 + lindellMtilde k₂ 2 +
        lindellVtilde k₂ x₂ (id (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7))) *
          (x₁ : ZMod 7).val : ℕ) : ZMod 1189) :=
    paillierDecrypt_lindellEvalC3 coprime_1189_totient 7 (x₁ : ZMod 7).val _ _ 180 hc 1
  have hk2_inv : ((k₂ : ZMod 7)⁻¹) = 5 := inv_eq_of_mul_eq_one_right (by decide)
  have hk1_inv : ((k₁ : ZMod 7)⁻¹) = 4 := inv_eq_of_mul_eq_one_right (by decide)
  have hs_val : sig_mal.2 = 1 := by
    change lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁ _ = (1 : ZMod 7)
    unfold lindellParty1Finish
    rw [hdec, lindellMtilde, lindellVtilde, hk2_inv, hk1_inv]
    decide
  have hr_val : sig_mal.1 = 6 := by decide
  constructor
  · intro heq
    have hmul := congrArg (fun p : ZMod 7 × ZMod 7 => ((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) * p.2) heq
    rw [hs_val, ecdsaSign] at hmul
    dsimp only [id_eq, smul_eq_mul] at hmul
    rw [mul_one, mul_inv_cancel_left₀ (Units.ne_zero (k₁ * k₂))] at hmul
    revert hmul
    decide
  · rw [Bool.eq_false_iff, ne_eq, ecdsaVerify_eq_true_iff]
    rintro ⟨_, _, hrx⟩
    rw [ecdsaRecoverNoncePoint, lindellJointPublicKey, ecdsaPublicKey, hr_val, hs_val] at hrx
    simp only [inv_one, id_eq, smul_eq_mul] at hrx
    revert hrx
    decide

/-- **Negative boundary (degenerate zero coordinates fail verification)**: `ecdsaVerify` rejects
any pair with `r = 0` or `s = 0`. -/
theorem boundary_zero_sig_rejected :
    let Q : ZMod 7 := 6
    ecdsaVerify (1 : ZMod 7) id Q 2 (0, 1) = false ∧
      ecdsaVerify (1 : ZMod 7) id Q 2 (1, 0) = false := by
  decide

end Concrete

section WordConcrete

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Concrete Schnorr-group description `(p, q, g) = (23, 11, 2)` of prime order `q = 11`. -/
private def schnorr23 : SchnorrGroup.Desc where
  modulus := 23
  order := 11
  generatorResidue := 2
  prime_modulus := by decide
  prime_order := by decide
  one_lt_generator := by decide
  generator_lt := by decide
  generator_pow := by decide

/-- Concrete balanced Paillier modulus `N = 59 * 61 = 3599` (both primes have `size = 6`). -/
private def balMod3599 : BalancedModulus.Desc :=
  ⟨(59, 61), by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Concrete polynomial-time `LindellWordSchedule` over `schnorrGroups` at `(23, 11, 2)` with
`B_ρ = 300`, `m' = 2`, `x_corrupt = 3`, `k_corrupt = 4`. -/
private def testWordSchedule : LindellWordSchedule schnorrGroups where
  groupDesc _ := schnorr23
  rxWord _ w := ofBits w
  blindingBound _ := 300
  msg _ := 2
  corruptKeyShare _ := 3
  corruptNonceShare _ := 4
  blindingBound_pos _ := by decide
  corruptKeyShare_ne_zero _ := by decide
  corruptNonceShare_ne_zero _ := by decide
  computableInPolyTime_groupDesc := by realize_ppt
  computableInPolyTime_rxWord := by realize_ppt
  computableInPolyTime_blindingBound := by realize_ppt
  computableInPolyTime_msg := by realize_ppt
  computableInPolyTime_corruptKeyShare := by realize_ppt
  computableInPolyTime_corruptNonceShare := by realize_ppt

/-- Concrete executable check: at `q = 5, N = 11 * 13 = 143, ρ = 12` (`20 * 5 + 5 ^ 2 = 125 ≤ 143`),
`lindellWordParty1Finish` on `lindellWordScaleAddC3` agrees with
`(ecdsaWordSign 5 (2 * 3 % 5) (3 * 4 % 5) 4 1).2`. -/
theorem witness_lindell_word_exec_q5_N143 :
    let pk := encNat 143
    let sk := encProd encNat encNat (143, 10 * 12)
    let cKey := encNat (Paillier.ciphertext 143 2 1)
    let ctShift := encNat (Paillier.ciphertext 143 (12 * 5 + lindellWordMtilde 5 4 1) 1)
    let c3 := lindellWordScaleAddC3 pk cKey ctShift (lindellWordVtilde 5 4 3 4)
    lindellWordParty1Finish sk 5 3 c3 =
      (ecdsaWordSign 5 (2 * 3 % 5) (3 * 4 % 5) 4 1).2 := by
  decide

/-- Concrete word-level non-vacuity witness on `schnorrGroups` `(23, 11, 2)` and `N = 59 * 61 =
3599` (`B_ρ = 300`, `n = 6`): instantiates
`lindellWordParty1Finish_mem_support_lindellWordParty2Msg`,
`closeTo_lindellWordParty1RealView_simView`, and `isPPTOn_lindellWordParty1SimView` across the
nonempty `Paillier.encrypt` support. -/
theorem witness_lindell_word_schnorr23_N3599 :
    (ProbComp.eval (Paillier.encrypt 6 (encNat balMod3599.modulus) 3)).support.Nonempty ∧
    (∀ cKey ∈ (ProbComp.eval (Paillier.encrypt 6 (encNat balMod3599.modulus) 3)).support,
      (∀ c₃ ∈ (ProbComp.eval (lindellWordParty2Msg 6 (encNat balMod3599.modulus) 11 300 cKey
          5 8 7 2)).support,
        lindellWordParty1Finish (encProd encNat encNat (balMod3599.modulus, balMod3599.totient))
          11 4 c₃ = (ecdsaWordSign 11 (3 * 5 % 11) (4 * 8 % 11) 7 2).2) ∧
      CloseTo
        (ProbComp.eval (lindellWordParty1RealView schnorrGroups testWordSchedule 6
          (encNat balMod3599.modulus)
          (encProd encNat encNat (balMod3599.modulus, balMod3599.totient)) cKey))
        (ProbComp.eval (lindellWordParty1SimView schnorrGroups testWordSchedule 6
          (encNat balMod3599.modulus)
          (encProd encNat encNat (balMod3599.modulus, balMod3599.totient)) cKey))
        ((11 : ℝ≥0∞) / 300 + 16 / 2 ^ 6)) ∧
    IsPPTOn (encProd encUnary (encProd encBits (encProd encBits encBits)))
      encLindellParty1WordView
      (fun ⟨n, pk, sk, cK⟩ => lindellWordParty1SimView schnorrGroups testWordSchedule n pk sk cK) :=
  by
  have hguard : 300 * 11 + 11 ^ 2 ≤ balMod3599.modulus := by decide
  have hsize : 6 ≤ balMod3599.p.size ∧ 6 ≤ balMod3599.q.size := by decide
  refine ⟨PMF.support_nonempty _, fun cKey hcKey => ⟨?_, ?_⟩,
    isPPTOn_lindellWordParty1SimView schnorrGroups testWordSchedule⟩
  · intro c₃ hc₃
    let x₁ : (ZMod 11)ˣ := Units.mk0 3 (by decide)
    let k₁ : (ZMod 11)ˣ := Units.mk0 4 (by decide)
    let x₂ : (ZMod 11)ˣ := Units.mk0 5 (by decide)
    let k₂ : (ZMod 11)ˣ := Units.mk0 8 (by decide)
    have hx₁ : (x₁ : ZMod 11).val = 3 := rfl
    have hk₁ : (k₁ : ZMod 11).val = 4 := rfl
    have hx₂ : (x₂ : ZMod 11).val = 5 := rfl
    have hk₂ : (k₂ : ZMod 11).val = 8 := rfl
    have hr : (7 : ZMod 11).val = 7 := rfl
    have hm : (2 : ZMod 11).val = 2 := rfl
    rw [← hx₁] at hcKey
    rw [← hx₂, ← hk₂, ← hr, ← hm] at hc₃
    have hfin := lindellWordParty1Finish_mem_support_lindellWordParty2Msg balMod3599 6 300 hguard
      x₁ k₁ x₂ k₂ (7 : ZMod 11) (2 : ZMod 11) hcKey hc₃
    rw [hk₁] at hfin
    exact hfin.trans (congrArg Prod.snd (ecdsaWordSign_eq (x₁ * x₂) (k₁ * k₂) 7 2)).symm
  · have h3 : testWordSchedule.corruptKeyShare 6 %
        schnorrGroups.order (testWordSchedule.groupDesc 6) = 3 := rfl
    rw [← h3] at hcKey
    exact closeTo_lindellWordParty1RealView_simView schnorrGroups testWordSchedule 6 balMod3599
      hsize hguard hcKey

end WordConcrete

end CslibFrontierTests.ThresholdLindellECDSA
