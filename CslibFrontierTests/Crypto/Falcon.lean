/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Falcon.VerificationFrontend
import CslibFrontier.Crypto.Computational.Falcon.BerExp
import CslibFrontier.Crypto.Computational.Falcon.BerExpLazy
import CslibFrontier.Crypto.Computational.Falcon.Concrete

meta import CslibFrontier.Crypto.Computational.Falcon.BerExpLazy

/-!
# Falcon Signature and BerExp Sampler Tests

Consolidated tests for Falcon lattice parameters/arithmetic, BerExp, and lazy-byte BerExp.
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.Crypto.Falcon

open Cslib.Crypto.Falcon


abbrev toyParams : VerificationParams where
  n := 1
  q := 7
  squaredNormBound := 5
  q_pos := by decide

abbrev h : Polynomial toyParams := Cslib.Negacyclic.ofCoeffs fun _ => 1
abbrev c : Polynomial toyParams := Cslib.Negacyclic.ofCoeffs fun _ => 3
abbrev s₁ : IntegerPolynomial toyParams := fun _ => 2
abbrev s₂ : IntegerPolynomial toyParams := fun _ => 1
abbrev longS₂ : IntegerPolynomial toyParams := fun _ => 3

example : VerificationParams.falcon512.n = 512 ∧
    VerificationParams.falcon512.q = 12289 ∧
    VerificationParams.falcon512.squaredNormBound = 34034726 := by decide

example : VerificationParams.falcon1024.n = 1024 ∧
    VerificationParams.falcon1024.q = 12289 ∧
    VerificationParams.falcon1024.squaredNormBound = 70265242 := by decide

example : SigningRelation toyParams h c s₁ s₂ := by decide

example : IsCentered toyParams s₁ := by decide

example : pairSquaredNorm toyParams s₁ s₂ = 5 := by decide

/-- The relation witness `(2, 1)` reconstructs `2 + 1 = 3 mod 7` and meets the bound exactly. -/
example : verify toyParams h c s₂ = true :=
  verify_of_signingRelation toyParams (s₁ := s₁) (by decide) (by decide) (by decide)

/-- The decoded second component `3` reconstructs first component `0`, so its squared norm is
`9`, above the configured bound `5`. -/
example : verify toyParams h c longS₂ = false := by decide

/- ### Encoded verification frontend -/

abbrev frontendParams : VerificationParams where
  n := 2
  q := 7
  squaredNormBound := 5
  q_pos := by decide

abbrev frontendH : Polynomial frontendParams := Cslib.Negacyclic.ofCoeffs fun _ => 0

private def frontendSignedMessage : ByteString :=
  [0, 4] ++ List.replicate 40 0 ++ [7, 8, 33, 1, 128, 64]

private def frontendXof (input : ByteString) : ByteString :=
  if input = List.replicate 40 0 ++ [7, 8] then [0, 2, 0, 0] else []

/-- The coefficients `(1, 0)` occupy 18 bits; the six unused bits in the final byte are zero. -/
example : decompressCoefficients 2 [1, 128, 64] = some [1, 0] := by decide

/-- Negative zero is not a canonical coefficient encoding. -/
example : decompressCoefficients 1 [128, 128] = none := by decide

/-- A nonzero unused bit and a redundant whole byte are both rejected. -/
example : decompressCoefficients 1 [0, 192] = none ∧
    decompressCoefficients 1 [0, 128, 0] = none := by decide

example : ((parseNistSignedMessage frontendParams frontendSignedMessage).map fun signed =>
    (signed.salt.length, signed.message, signed.second 0, signed.second 1)) =
      some (40, [7, 8], 1, 0) := by decide

/-- A length claiming one extra signature byte and a degree header for `n = 4` are rejected. -/
example : parseNistSignedMessage frontendParams
      ([0, 5] ++ List.replicate 40 0 ++ [7, 8, 33, 1, 128, 64]) = none ∧
    parseNistSignedMessage frontendParams
      ([0, 4] ++ List.replicate 40 0 ++ [7, 8, 34, 1, 128, 64]) = none := by decide

/-- The first 16-bit word is rejected; the following two are reduced as the first two point
coefficients. -/
example : hashToPointCoefficients 12289 2 [255, 255, 22, 224, 85, 201] =
    some [5856, 9672] := by decide

example : hashToPointCoefficients 12289 1 [255, 255] = none ∧
    hashToPointCoefficients 0 1 [0, 0] = none ∧
    hashToPointCoefficients 12289 0 [] = none := by decide

/- The first 20 compressed-signature bytes in `falcon512-KAT.rsp`, `count = 0`, encode its first
16 coefficients and end exactly at a byte boundary. -/
example : decompressCoefficients 16
      [0x07, 0x65, 0x84, 0x3D, 0x1E, 0x46, 0x0D, 0x17, 0xA5, 0x27,
       0xD2, 0xBC, 0xA4, 0x05, 0xBD, 0x55, 0xBB, 0xC7, 0xDA, 0x09] =
    some [135, -406, 143, 158, 280, -34, -233, 39, -165, -357, 129, -189, 86, -350,
      -118, 4] := by decide +kernel

/- Python's standard SHAKE-256 applied to `falcon512-KAT.rsp`, `count = 0`'s `salt ++ message`
begins with this prefix; Algorithm 3 maps its first ten pairs to these ten coefficients. -/
example : hashToPointCoefficients 12289 10
      [0x16, 0xE0, 0x55, 0xC9, 0x01, 0x62, 0xB5, 0xFA, 0x1D, 0x15,
       0xA8, 0x8E, 0x88, 0xE0, 0xE1, 0x90, 0x00, 0x55, 0x6F, 0x02] =
    some [5856, 9672, 354, 9719, 7445, 6283, 10462, 8588, 85, 3840] := by decide +kernel

/-- The parsed `(1, 0)` and hash point `(2, 0)` have squared norm `5` for zero public key, so the
encoded frontend reaches the algebraic verifier and accepts at the bound. -/
example : verifyNistWithXof frontendParams frontendXof frontendH frontendSignedMessage = true := by
  decide


end CslibFrontierTests.Crypto.Falcon

end

section

namespace CslibFrontierTests.Crypto.FalconBerExp

open Cslib Cslib.Crypto.Falcon


private abbrev zeroThreshold : BerExpThreshold := ⟨0, by norm_num⟩
private abbrev oneThreshold : BerExpThreshold := ⟨1, by norm_num⟩
private abbrev halfThreshold : BerExpThreshold := ⟨2 ^ 63, by norm_num⟩
private abbrev maxThreshold : BerExpThreshold := ⟨2 ^ 64 - 1, by norm_num⟩

/-- The strict comparison accepts zero below threshold one, but rejects equality and every sample
at threshold zero. -/
example : berExpThresholdAccepts oneThreshold zeroThreshold.val = true ∧
    berExpThresholdAccepts oneThreshold oneThreshold.val = false ∧
    berExpThresholdAccepts zeroThreshold zeroThreshold.val = false := by decide

/-- Threshold zero has zero acceptance mass. -/
example : (ProbComp.eval (berExpThresholdCoin zeroThreshold) true).toReal = 0 := by
  rw [eval_berExpThresholdCoin_true_toReal]
  norm_num

/-- Threshold one accepts exactly one of the `2^64` uniform words. -/
example : (ProbComp.eval (berExpThresholdCoin oneThreshold) true).toReal =
    1 / (2 ^ 64 : ℝ) := by
  rw [eval_berExpThresholdCoin_true_toReal]
  norm_num

/-- The midpoint threshold is an exact fair coin. -/
example : (ProbComp.eval (berExpThresholdCoin halfThreshold) true).toReal = 1 / 2 := by
  rw [eval_berExpThresholdCoin_true_toReal]
  norm_num

/-- The maximal 64-bit threshold rejects exactly the single equal word. -/
example : (ProbComp.eval (berExpThresholdCoin maxThreshold) false).toReal =
    1 / (2 ^ 64 : ℝ) := by
  rw [eval_berExpThresholdCoin_false_toReal]
  norm_num


end CslibFrontierTests.Crypto.FalconBerExp

end

section

-- This module checks the exported Falcon API and exports no test fixtures.


namespace CslibFrontierTests.Crypto.FalconBerExpLazy

open Cslib Cslib.Crypto Cslib.Crypto.Falcon Probability

set_option linter.hashCommand false

#guard (berExpLazyTrace [16, 32] [15, 255]).accepted
#guard (berExpLazyTrace [16, 32] [15, 255]).bytesRead == 1

#guard !(berExpLazyTrace [16, 32] [17, 0]).accepted
#guard (berExpLazyTrace [16, 32] [17, 0]).bytesRead == 1

#guard (berExpLazyTrace [16, 32] [16, 31]).accepted
#guard (berExpLazyTrace [16, 32] [16, 31]).bytesRead == 2

#guard (berExpLazyTrace [1, 2, 3, 4, 5, 6, 7, 8]
  [1, 2, 3, 4, 5, 6, 7, 7]).accepted
#guard (berExpLazyTrace [1, 2, 3, 4, 5, 6, 7, 8]
  [1, 2, 3, 4, 5, 6, 7, 7]).bytesRead == 8

#guard !(berExpLazyTrace [1, 2, 3, 4, 5, 6, 7, 8]
  [1, 2, 3, 4, 5, 6, 7, 8]).accepted
#guard (berExpLazyTrace [1, 2, 3, 4, 5, 6, 7, 8]
  [1, 2, 3, 4, 5, 6, 7, 8]).bytesRead == 8

#guard (berExpLazyTrace [16, 32] [16, 31]).resources ==
  { byteDrawCount := 2, byteSubtractionCount := 2, byteComparisonCount := 2,
    randomBits := 16, oracleQueries := 0, handlerCalls := 0 }

private abbrev threshold256 : BerExpThreshold := ⟨256, by norm_num⟩
private abbrev sample255 : BerExpThreshold := ⟨255, by norm_num⟩

example : (berExpLazyTrace (natToFixedBytesBE 8 threshold256.val).toList
    (natToFixedBytesBE 8 sample255.val).toList).accepted = true := by
  rw [berExpLazyTrace64_accepted]
  decide

example : ((ProbComp.eval (berExpLazyCoin threshold256)).map
    (fun result => decide (1 < result.bytesRead))) true = (1 : ENNReal) / 2 ^ 8 := by
  exact eval_berExpLazyCoin_bytesRead_gt_one threshold256

example : ((ProbComp.eval (berExpLazyCoin threshold256)).map
    BerExpLazyResult.accepted) true = (256 : ENNReal) / 2 ^ 64 := by
  exact eval_berExpLazyCoin_accepted_true threshold256

example {result : BerExpLazyResult}
    (hresult : result ∈ (ProbComp.eval (berExpLazyCoin threshold256)).support) :
    result.resources.byteDrawCount = result.bytesRead ∧
      result.resources.byteSubtractionCount = result.bytesRead ∧
      result.resources.byteComparisonCount = result.bytesRead ∧
      result.resources.randomBits = 8 * result.bytesRead ∧
      result.resources.oracleQueries = 0 ∧
      result.resources.handlerCalls = 0 :=
  mem_support_berExpLazyCoin_resources hresult

end CslibFrontierTests.Crypto.FalconBerExpLazy

namespace CslibFrontierTests.Crypto.FalconConcrete

open Cslib Cslib.Probability Cslib.Probability.ControlTime Cslib.Crypto
open Cslib.Crypto.Falcon Turing.MultiTapeTM
open scoped NNReal

private abbrev nonCenteredParams : VerificationParams where
  n := 1
  q := 7
  squaredNormBound := 17
  q_pos := by decide

private abbrev normBallBreakParams : VerificationParams where
  n := 1
  q := 7
  squaredNormBound := 10
  q_pos := by decide

private abbrev hardUnitParams : VerificationParams where
  n := 1
  q := 7
  squaredNormBound := 1
  q_pos := by decide

private noncomputable def constFamily (P : VerificationParams) (hn : 0 < P.n) :
    FalconFamily where
  params _ := P
  n_pos _ := hn
  n_poly := by fun_prop
  q_poly := by fun_prop

private abbrev falconToy : VerificationParams := CslibFrontierTests.Crypto.Falcon.toyParams

/-- Without `4 * B < q ^ 2` (here `4 * 17 = 68 > 49 = 7 ^ 2`) and even when `s₁` is NOT centered
(`s₁ 0 = 4`), `SigningRelation` and `pairSquaredNorm ≤ B` still imply `verify = true`. -/
example :
    let h : Polynomial nonCenteredParams := 1
    let c : Polynomial nonCenteredParams := 5
    let s₁ : IntegerPolynomial nonCenteredParams := fun _ => 4
    let s₂ : IntegerPolynomial nonCenteredParams := fun _ => 1
    ¬ IsCentered nonCenteredParams s₁ ∧
      verify nonCenteredParams h c s₂ = true := by
  intro h c s₁ s₂
  refine ⟨fun hc => by have h0 := hc 0; revert h0; decide,
    verify_of_signingRelation_of_bound (s₁ := s₁) (by decide) (by decide)⟩

/-- Zero-point and shared-point verification signatures reduce to nonzero `[1 | h]` `ℓ₂`-SIS
solutions for `falconVerificationMatrix`. -/
example :
    SIS.IsEll2Solution
      (falconVerificationMatrix falconToy CslibFrontierTests.Crypto.Falcon.h)
      (Real.sqrt falconToy.squaredNormBound)
      (falconPairVec falconToy
        (reconstructFirst falconToy CslibFrontierTests.Crypto.Falcon.h 0 1) 1) ∧
    SIS.IsEll2Solution
      (falconVerificationMatrix falconToy (2 : Polynomial falconToy))
      (2 * Real.sqrt falconToy.squaredNormBound)
      (falconPairVec falconToy
        (reconstructFirst falconToy 2 0 0 - reconstructFirst falconToy 2 0 1) (0 - 1)) :=
  ⟨isEll2Solution_falconVerificationMatrix_of_verify_zero (by decide) (by decide),
    isEll2Solution_falconVerificationMatrix_of_verify_collision (by decide)
      (by decide) (by decide)⟩

/-- At `n = 1, q = 7, B = 1, h = 1`, no integer kernel vector of `[1 | 1]` has `ℓ₂`-norm `≤ 1`,
so `falconVerifyZero_control_of_ell2SIS` and `falconVerifyZeroSecure_of_ell2SISControlWithin` hold
non-vacuously with `ε = 0`. -/
example :
    (∃ _kGlue _sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (FalconFamily.falconVerifyZeroGame (constFamily hardUnitParams (by decide))
          (fun _ => PMF.pure (1 : Polynomial hardUnitParams)))
        (FalconFamily.WithinFalconZeroControl (constFamily hardUnitParams (by decide)))
        (fun _ _ => (0 : ℝ≥0))) ∧
    FalconFamily.FalconVerifyZeroSecure (constFamily hardUnitParams (by decide))
      (fun _ => PMF.pure (1 : Polynomial hardUnitParams)) := by
  let F := constFamily hardUnitParams (by decide)
  let setup : (κ : ℕ) → PMF (Polynomial (F.params κ)) := fun _ => PMF.pure 1
  have hno : ∀ z : Fin (2 * hardUnitParams.n) → ℤ,
      ¬ SIS.IsEll2Solution (falconVerificationMatrix hardUnitParams 1) (1 : ℝ) z := by
    rintro z ⟨hne, hnorm, hker⟩
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq] at hnorm
    have hsq : (z 0) ^ 2 + (z 1) ^ 2 ≤ 1 := by
      have hsum : (∑ i : Fin (2 * hardUnitParams.n),
          ‖(WithLp.toLp 2 fun i => (z i : ℝ)).ofLp i‖ ^ 2) =
          (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2 := by
        simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
      exact_mod_cast (hsum ▸ hnorm)
    have hzpair : z = falconPairVec hardUnitParams (fun _ => z 0) (fun _ => z 1) := by
      ext i; fin_cases i <;> rfl
    have hk0 : ((z 0 + z 1 : ℤ) : ZMod 7) = 0 := by
      have hrel := (falconVerificationMatrix_mulVec_eq_zero_iff hardUnitParams 1 _ _).mp
        (hzpair ▸ hker)
      have h0 := congrFun (congrArg Negacyclic.coeffs hrel) 0
      simpa [SigningRelation, reduce] using h0
    have h0l : -1 ≤ z 0 := by nlinarith
    have h0u : z 0 ≤ 1 := by nlinarith
    have h1l : -1 ≤ z 1 := by nlinarith
    have h1u : z 1 ≤ 1 := by nlinarith
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z 0 + z 1) 7).mp hk0
    have hzsum : z 0 + z 1 = 0 := by omega
    have hz1 : z 1 = 0 := by nlinarith
    have hz0 : z 0 = 0 := by omega
    exact hne (funext fun i => by fin_cases i <;> [exact hz0; exact hz1])
  have hSIS : Game.SuccWithin (F.falconParityEll2SISGame setup (fun _ => 1))
      (FalconFamily.WithinFalconSISControl F) (fun _ _ => (0 : ℝ≥0)) := by
    classical
    intro κ B S _
    have hfun : (fun z =>
        decide (SIS.IsEll2Solution (falconVerificationMatrix (F.params κ) 1) 1 z)) =
        fun _ => false :=
      funext fun z => decide_eq_false (hno z)
    simp [FalconFamily.falconParityEll2SISGame, setup, Game.succProbability, hfun]
  exact ⟨by
      obtain ⟨kGlue, sGlue, c, d, hc, hd, hzero⟩ :=
        F.falconVerifyZero_control_of_ell2SIS setup (fun _ => 1) hSIS
          (fun _ => by norm_num [F, constFamily, hardUnitParams])
      exact ⟨kGlue, sGlue, c, d, hc, hd, hzero⟩,
    F.falconVerifyZeroSecure_of_ell2SISControlWithin setup (fun _ => 1) hSIS
      (fun _ => by norm_num [F, constFamily, hardUnitParams]) (fun _ _ => negligible_zero)⟩

/-- Real uniform finite-control (`WithinFalconZeroControl`, `WithinFalconCollisionControl`,
`WithinFalconSISControl`) witnesses transfer through `exists_falconZeroToEll2_controlProfile` and
`exists_falconCollisionToEll2_controlProfile` (with `isPPT_zeroTargetSampler`) and realize all
four concrete uniform finite-control boundary refutations without vacuous `Within` predicates. -/
example (setupZ : (κ : ℕ) → PMF (Polynomial normBallBreakParams)) :
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      FalconFamily.WithinFalconSISControl (constFamily falconToy (by decide)) 0 B
        (FalconFamily.falconZeroToEll2Solver (constFamily falconToy (by decide))
          (falconQBasisZeroSolver (constFamily falconToy (by decide))))) ∧
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      FalconFamily.WithinFalconSISControl (constFamily falconToy (by decide)) 0 B
        (FalconFamily.falconCollisionToEll2Solver (constFamily falconToy (by decide))
          (zeroTargetSampler (constFamily falconToy (by decide)))
          (falconTrivialCollisionSolver (constFamily falconToy (by decide))))) ∧
    ¬ Game.SuccWithin (FalconFamily.falconVerifyZeroGame
        (constFamily normBallBreakParams (by decide)) setupZ)
      (FalconFamily.WithinFalconZeroControl (constFamily normBallBreakParams (by decide)))
      (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin (FalconFamily.falconVerifyCollisionGame
        (constFamily normBallBreakParams (by decide)) setupZ
        (zeroTargetSampler (constFamily normBallBreakParams (by decide))))
      (FalconFamily.WithinFalconCollisionControl
        (constFamily normBallBreakParams (by decide)))
      (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin (FalconFamily.falconVerifyZeroGame
        (constFamily falconToy (by decide)) (fun _ => PMF.pure 0))
      (FalconFamily.WithinFalconZeroControl (constFamily falconToy (by decide)))
      (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin (FalconFamily.falconParityEll2SISGame
        (constFamily falconToy (by decide)) (fun _ => PMF.pure 0) (fun _ => 7))
      (FalconFamily.WithinFalconSISControl (constFamily falconToy (by decide)))
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  let FT := constFamily falconToy (by decide)
  let FB := constFamily normBallBreakParams (by decide)
  obtain ⟨Bz, hBz, hwBz⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_falconQBasisZeroSolver FT)
  obtain ⟨kZ, sZ, cZ, dZ, _, _, hwrapZ⟩ := FT.exists_falconZeroToEll2_controlProfile
  obtain ⟨Bc, hBc, hwBc⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_falconTrivialCollisionSolver FT)
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, _, _, _, _, hwrapC⟩ :=
    FT.exists_falconCollisionToEll2_controlProfile (isPPT_zeroTargetSampler FT)
  obtain ⟨Bu, _, hwBu⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_falconUnitBasisZeroSolver FB)
  obtain ⟨BcB, _, hwBcB⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_falconTrivialCollisionSolver FB)
  obtain ⟨BuT, _, hwBuT⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_falconUnitBasisZeroSolver FT)
  have hmul : ComputableInPolyTime (fun κ => (FT.toSISParams).m κ) encUnary encUnary := by
    change ComputableInPolyTime (fun _ : ℕ => 2 * 1) encUnary encUnary
    fun_prop
  obtain ⟨Bs, _, hwBs⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_qBasisSolver FT.toSISParams hmul FT.q_poly)
  exact ⟨⟨wrapControlProfile kZ sZ cZ dZ Bz, polynomiallyBounded_wrapSteps hBz,
      hwrapZ 0 Bz (falconQBasisZeroSolver FT) (hwBz 0)⟩,
    ⟨samplePrepareControlProfile k₁ s₁ c₁ d₁ (wrapControlProfile k₂ s₂ c₂ d₂ Bc),
      polynomiallyBounded_samplePrepareSteps (polynomiallyBounded_wrapSteps hBc),
      hwrapC 0 Bc (falconTrivialCollisionSolver FT) (hwBc 0)⟩,
    not_falconVerifyZero_of_normBall_le_bound FB setupZ 0 Bu (by decide) (hwBu 0) (by norm_num),
    not_falconVerifyCollision_of_normBall_le_bound FB setupZ (zeroTargetSampler FB) 0 BcB
      (by decide) (hwBcB 0) (by norm_num),
    not_falconVerifyZero_of_zeroSetup FT 0 BuT (by decide) (hwBuT 0) (by norm_num),
    not_falconParityEll2SIS_of_q_le_beta FT (fun _ => PMF.pure 0) (fun _ => 7) 0 Bs
      (by simp [FT, constFamily, falconToy, CslibFrontierTests.Crypto.Falcon.toyParams]) (hwBs 0)
      (by norm_num)⟩

end CslibFrontierTests.Crypto.FalconConcrete

end
