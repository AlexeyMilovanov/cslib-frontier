/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.CKKS.Concrete

set_option linter.privateModule false

/-!
# Concrete Non-Vacuity Witnesses for CKKS Approximate Arithmetic FHE

Exercises the CKKS API on concrete parameters:
1. Centered lift wrap-around check (`centerLiftPoly` modulo `17`).
2. `d = 2` (`m = 1`, 1 complex slot): `decode_encode_error_le` at `Δ = 100` (`≤ 1 / 100`).
3. `d = 4` (`m = 2`, 2 complex slots): verifies cyclic slot swap under `τ_5`, encode-decode bound
   `≤ 1 / 500` at `Δ = 1000`, and end-to-end `(z₀ + z₁) * z₂` add + mul + relin + rescale
   decryption error `≤ 1 / 20` with ternary secret and non-zero fresh/KSK noise.
-/

namespace CslibFrontierTests.Crypto.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS

/-- Executable sanity check on `centerLiftPoly` centered wrap-around modulo `17`. -/
example : (centerLiftPoly (q := 17) (Negacyclic.ofCoeffs ![0, 1, 16, 8])).coeffs =
    ![0, 1, -1, 8] := by decide

/-- Concrete `d = 4` (`m = 2`, 2 complex slots) leveled CKKS parameters with constant scale
`Δ = 1000`, modulus chain `q ℓ = 10 ^ 7 * 1000 ^ ℓ`, base `2 ^ 6 = 64`, `ksLen ℓ = 4 + 2 * ℓ`,
`secretBound = 1`, `kskBound = 1`, and fresh noise bound `freshBound = 4`. -/
private noncomputable def witnessParams : LeveledParams 2 where
  q ℓ := 10 ^ 7 * 1000 ^ ℓ
  q_pos _ := by positivity
  Δ _ := 1000
  Δ_pos _ := by norm_num
  scale_step ℓ := by
    have hpos : (0 : ℝ) < (10 ^ 7 : ℝ) * (1000 : ℝ) ^ ℓ := by positivity
    push_cast [pow_succ]
    field_simp [hpos.ne']
  b := 6
  ksLen ℓ := 4 + 2 * ℓ
  q_le_gadget ℓ := by
    calc 10 ^ 7 * 1000 ^ ℓ ≤ 2 ^ 24 * (2 ^ 12) ^ ℓ :=
          Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) ℓ)
      _ = 2 ^ ((4 + 2 * ℓ) * 6) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  kskBound := 1
  secretBound := 1
  freshBound := 4

private def witnessS : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 1]
private def witnessE : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 0]

private noncomputable def witnessA (ℓ : ℕ) :
    Negacyclic (ZMod (witnessParams.q ℓ)) (2 ^ 2) :=
  Negacyclic.ofCoeffs ![3, 5, 7, 11]

private noncomputable def witnessZ₀ : Fin (2 ^ 2 / 2) → ℂ := ![1, Complex.I]
private noncomputable def witnessZ₁ : Fin (2 ^ 2 / 2) → ℂ := ![(1 / 2 : ℂ), -(1 / 2 : ℂ)]
private noncomputable def witnessZ₂ : Fin (2 ^ 2 / 2) → ℂ := ![1, -1]

private noncomputable def witnessInputs (idx : ℕ) : Fin (2 ^ 2 / 2) → ℂ :=
  match idx with | 0 => witnessZ₀ | 1 => witnessZ₁ | _ => witnessZ₂

private noncomputable def witnessInCt :
    (ℓ : ℕ) → ℕ → Ciphertext (2 ^ 2) (witnessParams.q ℓ) := fun ℓ idx =>
  encrypt (castPoly (q := witnessParams.q ℓ) witnessS) (witnessA ℓ)
    (encode (m := 2) (by decide) (witnessParams.Δ ℓ) (witnessInputs idx)) witnessE

private noncomputable def witnessRlk :
    (ℓ : ℕ) → KeySwitchKey (2 ^ 2) (witnessParams.q ℓ) (witnessParams.ksLen ℓ) := fun ℓ =>
  ⟨fun j =>
    let s' := castPoly (q := witnessParams.q ℓ) witnessS
    ⟨witnessA ℓ, witnessA ℓ * s' +
      (2 ^ (j.val * witnessParams.b) : ZMod (witnessParams.q ℓ)) • s' ^ 2 +
      castPoly (q := witnessParams.q ℓ) witnessE⟩⟩

private noncomputable def witnessRotk :
    (ℓ : ℕ) → KeySwitchKey (2 ^ 2) (witnessParams.q ℓ) (witnessParams.ksLen ℓ) := fun ℓ =>
  ⟨fun j =>
    let s' := castPoly (q := witnessParams.q ℓ) witnessS
    ⟨witnessA ℓ, witnessA ℓ * s' +
      (2 ^ (j.val * witnessParams.b) : ZMod (witnessParams.q ℓ)) •
        galoisAutomorph 5 odd_five s' +
      castPoly (q := witnessParams.q ℓ) witnessE⟩⟩

/-- Concrete non-vacuity witness at `d = 4` (`2` complex slots):
1. `canonicalEmbed_automorph_five` swaps slots `j = 0 ↔ j = 1`;
2. `decode_encode_error_le` bounds encode-decode error at `Δ = 1000` by `1 / 500`;
3. `approx_eval_error_le` evaluates `(z₀ + z₁) * z₂` (add + mul + relin + rescale) with explicit
   ternary secret, non-zero fresh/KSK noise, and final slotwise decryption error `≤ 1 / 20`. -/
theorem witness_d4 :
    let hd := pow_ne_zero 2 two_ne_zero
    let p : Negacyclic ℂ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 2, -1, 3]
    let c : Circuit 2 0 := .mulRescale (.add (.input 1 0) (.input 1 1)) (.input 1 2)
    (canonicalEmbed (2 ^ 2) hd (galoisAutomorph 5 odd_five p) ⟨0, by decide⟩ =
        canonicalEmbed (2 ^ 2) hd p ⟨1, by decide⟩ ∧
      canonicalEmbed (2 ^ 2) hd (galoisAutomorph 5 odd_five p) ⟨1, by decide⟩ =
        canonicalEmbed (2 ^ 2) hd p ⟨0, by decide⟩) ∧
    (∀ j : Fin (2 ^ 2 / 2),
      ‖decode hd 1000 (encode (m := 2) (by decide) 1000 witnessZ₀) j - witnessZ₀ j‖ ≤ 1 / 500) ∧
    (∀ j : Fin (2 ^ 2 / 2),
      ‖decrypt hd (witnessParams.Δ 0) (castPoly (q := witnessParams.q 0) witnessS)
          (c.evalCt witnessParams witnessRlk witnessRotk witnessInCt) j -
        (witnessZ₀ j + witnessZ₁ j) * witnessZ₂ j‖ ≤ 1 / 20) := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, fun j => ?_, fun j => ?_⟩
  · simpa using canonicalEmbed_automorph_five (m := 2) (by decide)
      (Negacyclic.ofCoeffs ![1, 2, -1, 3]) ⟨0, by decide⟩
  · simpa using canonicalEmbed_automorph_five (m := 2) (by decide)
      (Negacyclic.ofCoeffs ![1, 2, -1, 3]) ⟨1, by decide⟩
  · exact (decode_encode_error_le (m := 2) (by decide) (by norm_num : (0 : ℝ) < 1000)
      witnessZ₀ j).trans (by norm_num)
  · have hs_bd : ∀ i : Fin (2 ^ 2), |witnessS.coeffs i| ≤ (1 : ℕ) := fun i => by
      fin_cases i <;> decide
    have he_bd : ∀ i : Fin (2 ^ 2), |witnessE.coeffs i| ≤ (1 : ℕ) := fun i => by
      fin_cases i <;> decide
    have hkeys : witnessParams.ValidKeys witnessS witnessRlk witnessRotk :=
      ⟨hs_bd, fun _ => ⟨fun _ => witnessE,
          fun _ => by simp only [witnessRlk, Ciphertext.phase]; ring, fun _ i => he_bd i⟩,
        fun _ => ⟨fun _ => witnessE,
          fun _ => by simp only [witnessRotk, Ciphertext.phase]; ring, fun _ i => he_bd i⟩⟩
    have hinCt : witnessParams.ValidInputs (m := 2) (by decide) witnessS
        (fun _ => witnessInputs) witnessInCt := fun ℓ idx =>
      ⟨witnessE, phase_encrypt _ _ _ _, fun j' => by
        have h := norm_embedInt_le (pow_ne_zero 2 two_ne_zero) witnessE (B := 1)
          (fun i => by exact_mod_cast he_bd i) j'
        norm_num at h ⊢
        exact h⟩
    have hinMag : ∀ (_ℓ : ℕ) idx (j' : Fin (2 ^ 2 / 2)), ‖witnessInputs idx j'‖ ≤ (1 : ℝ) :=
      fun _ idx j' => match idx with
        | 0 => by fin_cases j' <;> simp [witnessInputs, witnessZ₀]
        | 1 => by fin_cases j' <;> (simp [witnessInputs, witnessZ₁]; norm_num)
        | _ + 2 => by fin_cases j' <;> simp [witnessInputs, witnessZ₂]
    let c : Circuit 2 0 := .mulRescale (.add (.input 1 0) (.input 1 1)) (.input 1 2)
    have hnowrap : witnessParams.Δ 0 * c.plainBound (fun _ _ => 1) +
        c.errorBound witnessParams (fun _ _ => 1) < (witnessParams.q 0 : ℝ) / 2 := by
      simp only [c, witnessParams, Circuit.plainBound, Circuit.errorBound]
      norm_num
    have herr_le : c.errorBound witnessParams (fun _ _ => 1) / witnessParams.Δ 0 ≤ 1 / 20 := by
      simp only [c, witnessParams, Circuit.plainBound, Circuit.errorBound]
      norm_num
    exact (approx_eval_error_le (m := 2) (by decide) witnessParams witnessS witnessRlk
      witnessRotk (fun _ => witnessInputs) (fun _ _ => 1) witnessInCt hkeys hinCt
      hinMag c hnowrap j).trans herr_le

/-- Concrete `d = 2` (`m = 1`, 1 complex slot) witness exercising `decode_encode_error_le` at
`Δ = 100` (`≤ 1 / 100`). -/
example (z : Fin (2 ^ 1 / 2) → ℂ) (j : Fin (2 ^ 1 / 2)) :
    ‖decode (pow_ne_zero 1 two_ne_zero) 100 (encode (m := 1) le_rfl 100 z) j - z j‖ ≤
      1 / 100 :=
  (decode_encode_error_le (m := 1) le_rfl (by norm_num : (0 : ℝ) < 100) z j).trans (by norm_num)

section ConcreteRegimesAndSharpness

open scoped NNReal

/-- Concrete `< 1` fresh CKKS decryption check at `m = 1`, `Δ = 100`, `q = 1009`, zero noise, and
zero secret via `encrypt_decrypt_approx_error_lt`. -/
example :
    ‖decrypt (pow_ne_zero 1 two_ne_zero) 100 (0 : Negacyclic (ZMod 1009) (2 ^ 1))
        (encrypt 0 0 (encode (m := 1) le_rfl 100 (fun _ => 1)) 0) ⟨0, by decide⟩ - 1‖ < 1 := by
  have henc : encode (m := 1) le_rfl 100 (fun _ => (1 : ℂ)) = 100 := by
    have hreal : (canonicalEmbedRealEquiv (m := 1) le_rfl).symm
        (fun _ : Fin (2 ^ 1 / 2) => (1 : ℂ)) =
        algebraMap ℝ (Negacyclic ℝ (2 ^ 1)) 1 := by
      apply (canonicalEmbedRealEquiv (m := 1) le_rfl).injective
      rw [LinearEquiv.apply_symm_apply]
      ext j; fin_cases j
      rw [canonicalEmbedRealEquiv_apply, canonicalEmbed_apply]
      simp
    ext k
    rw [coeffs_encode, hreal, Negacyclic.coeffs_algebraMap, Negacyclic.coeffs_ofNat]
    split_ifs <;> norm_num
  have hbd : ∀ i : Fin (2 ^ 1),
      |((encode (m := 1) le_rfl 100 (fun _ => (1 : ℂ)) + 0).coeffs i : ℝ)| <
        ((1009 : ℕ) : ℝ) / 2 := fun i => by
    rw [henc, add_zero]
    fin_cases i <;> (simp only [Negacyclic.coeffs_ofNat]; norm_num)
  exact encrypt_decrypt_approx_error_lt (m := 1) (q := 1009) le_rfl
    (by norm_num) 0 0 (fun _ => 1) 0 hbd (errBound := 0) (fun _ => by norm_num)
    (by norm_num) ⟨0, by decide⟩

/-- Concrete rational `EvalMod` regime check at `q = 20`, `ε = 1 / 10`, `r = 2`, `δ₀ = 1 / 1000`,
`ε_c2s = 1 / 100`, and `ε_eval = 1 / 100` (`bootstrapModUpperApprox < 1`). -/
example : bootstrapModUpperApprox 20 (1 / 10) 2 (1 / 1000) (1 / 100) (1 / 100) < 1 := by
  unfold bootstrapModUpperApprox
  norm_num

/-- Concrete `evalMod2` parity-at-one attack on `d = 2`, `q = 6` achieves exact two-message
advantage `1 / 2` and refutes any `< 1 / 4` finite-control bound at zero noise. -/
example :
    ∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      (∀ κ, WithinDistinguisherControl κ B ModuleLWE.parityAtOneDistinguisher) ∧
      ¬ Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (encodedEnsemble (fun _ => 2) (fun _ => 6) (fun _ => PMF.pure 0)
            (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
        (fun W κ => distinguishingGame
          (encodedEnsemble (fun _ => 2) (fun _ => 6) (fun _ => PMF.pure 0)
            (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ))
        WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0)) := by
  rcases ModuleLWE.exists_withinControlProfile_parityAtOne with ⟨B, hpoly, hB⟩
  refine ⟨B, hpoly, hB, ?_⟩
  exact not_ckksOneTime_controlWithin_of_evenMod_zeroNoise (fun _ => 2) (fun _ => 6)
    (fun _ => PMF.pure 0) (fun _ => 0) (fun _ => 1) 0 (by decide) (by decide)
    (by simp [ModuleLWE.evalMod2]) (by rw [map_one]; decide)
    B (hB 0) (by norm_num)

/-- Concrete client check: the parity-at-one attacker hits `1 / 4` against rank-1 `ModuleLWE` at
`d = 2, q = 6` and `coeffZeroEqZeroDistinguisher` breaks odd modulus `q = 5` at zero secret and
zero noise. -/
example :
    (ModuleLWE.advantage (PMF.pure (0 : Fin 1 → Fin 2 → ZMod 6)) (PMF.pure 0)
      (parityAtOneModuleLWEDistinguisher (fun _ => 2) (fun _ => 6) 0) = 1 / 4) ∧
    ¬ ComputationallyIndistinguishable
      (encodedEnsemble (fun _ => 2) (fun _ => 5) (fun _ => PMF.pure 0)
        (fun _ => PMF.pure 0) (fun _ => 0))
      (encodedEnsemble (fun _ => 2) (fun _ => 5) (fun _ => PMF.pure 0)
        (fun _ => PMF.pure 0) (fun _ => 1)) :=
  ⟨moduleLWE_advantage_parityAtOne_eq_quarter (fun _ => 2) (fun _ => 6)
     (fun _ => PMF.pure 0) 0 (by decide) (by decide),
   not_ckksOneTime_indistinguishable_of_zeroSecret_zeroNoise
     (fun _ => 2) (fun _ => 5) (fun _ => by decide) (fun _ => by decide)⟩

end ConcreteRegimesAndSharpness

end CslibFrontierTests.Crypto.CKKS
