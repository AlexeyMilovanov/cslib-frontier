/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger, Cslib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Cslib contributors
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.CompositeResiduosity.Concrete
import CslibFrontier.Crypto.Computational.Paillier.Concrete
import CslibFrontier.Crypto.Computational.Paillier.Statistical
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.NormNum.Prime

set_option linter.privateModule false

/-!
# Concrete and Boundary Tests for Paillier Encryption

Consolidates concrete witnesses for `Paillier`, `Paillier.Finite`, `Paillier.ModulusGeneration`,
`Paillier.Statistical`, and `Paillier.Concrete`:
1. [KatzLindell2020] Example 15.12 (`N = 187`), homomorphic addition modulo `143`, and message
   range boundaries (`validMessages` at `142` vs `143`).
2. Balanced-modulus predicate boundaries (`isBalancedModulusPair`) and small-`n` fallback.
3. Statistical homomorphism bound (`5 / 8` at `N = 143, n = 4`) and a concrete negative witness
   showing exact fixed-ciphertext rerandomization fails at `N = 35, n = 0` (`23 / 64` vs `1 / 32`).
4. Concrete finite-control IND-CPA non-vacuous native regime (`n = 12`), exact `advantage = 1`
   breaks on fixed `d143` and `nativeKeyGen` (`n = 0, 2`), and `factorToDCR` `WithinDCRControl`
   break.
-/

namespace CslibFrontierTests.Crypto.Paillier

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Paillier BalancedModulus
open Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal

/-! ### 1. Concrete arithmetic, homomorphism, and message-range boundaries -/

example :
    ciphertext 187 175 83 = 23911 ∧
    unitOrOne 187 83 = 83 ∧
    decryptNat 187 160 23911 = 175 ∧
    decryptNat 143 120 (ciphertext 143 5 2 * ciphertext 143 7 3 % 143 ^ 2) = 12 ∧
    decryptNat 143 120 (ciphertext 143 100 2 * ciphertext 143 50 3 % 143 ^ 2) = 7 ∧
    isBalancedModulusPair 5 7 = true ∧
    isBalancedModulusPair 5 5 = false ∧
    isBalancedModulusPair 2 3 = false ∧
    isBalancedModulusPair 5 11 = false ∧
    balancedFallback.fst * balancedFallback.snd = 35 := by
  decide

example : validMessages 0 (encNat 143) 5 142 = true ∧
    validMessages 0 (encNat 143) 5 143 = false := by
  simp only [validMessages, ofBits_encNat]
  decide

example : ProbComp.eval (genBalancedModulus 0) = PMF.pure balancedFallback ∧
    ProbComp.eval (genBalancedModulus 2) = PMF.pure balancedFallback :=
  ⟨eval_genBalancedModulus_lt_three (by decide), eval_genBalancedModulus_lt_three (by decide)⟩

example :
    ProbComp.eval (do
        let c₁ ← paillierEncrypt 143 100
        let c₂ ← paillierEncrypt 143 50
        return c₁ * c₂) =
      ProbComp.eval (paillierEncrypt 143 7) := by
  rw [eval_paillierEncrypt_mul_paillierEncrypt, show (100 + 50 : ZMod 143) = 7 by decide]

/-! ### 2. Statistical homomorphism and exact rerandomization counterexample -/

private def d143 : Desc :=
  ⟨(11, 13), ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num, by decide⟩⟩

example :
    CloseTo
      ((ProbComp.eval (do
        let ct₁ ← encrypt 4 (encNat 143) 100
        let ct₂ ← encrypt 4 (encNat 143) 50
        return addCiphertexts (encNat 143) ct₁ ct₂)).map (fun ct => ofBits ct % 7))
      ((ProbComp.eval (encrypt 4 (encNat 143) 150)).map (fun ct => ofBits ct % 7)) (5 / 8) := by
  have h := (closeTo_addCiphertexts d143 4 100 50 ⟨by decide, by decide⟩).map
    (fun ct => ofBits ct % 7)
  have herror : (10 : ℝ≥0∞) / 2 ^ 4 = 5 / 8 := by
    norm_num
    rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [show d143.modulus = 143 from rfl, herror] at h
  exact h

private def d35 : Desc :=
  ⟨(5, 7), ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num, by decide⟩⟩

private def seedCiphertext (r : Fin 64) : List Bool :=
  encNat (ciphertext 35 0 (unitOrOne 35 (r.val % 35)))

private theorem eval_encrypt35 :
    ProbComp.eval (encrypt 0 (encNat 35) 0) =
      (PMF.uniformOfFintype (Fin 64)).map seedCiphertext := by
  simp only [encrypt, ofBits_encNat, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_sampleModNat, PMF.bind_map]
  change (PMF.uniformOfFintype (Fin 64)).bind (fun r => PMF.pure (seedCiphertext r)) = _
  exact PMF.bind_pure_comp _ _

private theorem fresh_fiber : Nat.card {r : Fin 64 // seedCiphertext r = encNat 1} = 23 := by
  rw [Nat.card_eq_fintype_card]
  decide

private theorem product_fiber :
    Nat.card {r : Fin 64 //
      addCiphertexts (encNat 35) (encNat 18) (seedCiphertext r) = encNat 1} = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

private theorem fresh_mass :
    (ProbComp.eval (encrypt 0 (encNat 35) 0) (encNat 1)).toReal = 23 / 64 := by
  rw [eval_encrypt35, PMF.uniformOfFintype_map_apply, fresh_fiber]
  norm_num [ENNReal.toReal_div]

private theorem product_mass :
    (((ProbComp.eval (encrypt 0 (encNat 35) 0)).map
      (addCiphertexts (encNat 35) (encNat 18))) (encNat 1)).toReal = 1 / 32 := by
  rw [eval_encrypt35, PMF.map_comp, PMF.uniformOfFintype_map_apply]
  change ((Nat.card {r : Fin 64 //
      addCiphertexts (encNat 35) (encNat 18) (seedCiphertext r) = encNat 1} : ℝ≥0∞) /
    Fintype.card (Fin 64)).toReal = _
  rw [product_fiber]
  norm_num [ENNReal.toReal_div]

-- Exact fixed-ciphertext rerandomization fails at `N = 35, n = 0` (`23/64` vs `1/32`).
private theorem exists_fixed_ciphertext_law_ne :
    ∃ d : Desc, ∃ ct₁ ∈ (ProbComp.eval (encrypt 0 (encNat d.modulus) 0)).support,
    (ProbComp.eval (encrypt 0 (encNat d.modulus) 0)).map
      (addCiphertexts (encNat d.modulus) ct₁) ≠
        ProbComp.eval (encrypt 0 (encNat d.modulus) (0 + 0)) := by
  refine ⟨d35, encNat 18, ?_, ?_⟩
  · change encNat 18 ∈ (ProbComp.eval (encrypt 0 (encNat 35) 0)).support
    rw [eval_encrypt35, PMF.mem_support_map_iff]
    exact ⟨⟨2, by decide⟩, PMF.mem_support_uniformOfFintype _, by decide⟩
  · change (ProbComp.eval (encrypt 0 (encNat 35) 0)).map
      (addCiphertexts (encNat 35) (encNat 18)) ≠ ProbComp.eval (encrypt 0 (encNat 35) 0)
    intro h
    have hm := congrArg (fun μ : PMF (List Bool) => (μ (encNat 1)).toReal) h
    rw [product_mass, fresh_mass] at hm
    norm_num at hm

/-! ### 3. Concrete finite-control IND-CPA regime and sharpness breaks -/

-- Non-vacuous regime for `indcpaControlWithin_nativePaillier`: at `n = 12`, the additive key-gen
-- and dyadic-sampling error `(12 * n ^ 2 + 12 * n + 14) / 2 ^ n = 1886 / 4096 < 1`.
example : ((12 * 12 ^ 2 + 12 * 12 + 14 : ℕ) : ℝ≥0) / 2 ^ 12 < 1 := by norm_num

-- At `n = 0` and `n = 2`, `totientCPAAdv 5 7` breaks `nativeKeyGen` with exact advantage `1`,
-- refuting any `< 1` finite-control IND-CPA bound on `WithinStageControl` via a single polynomial
-- `StageControlProfile`.
example :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      (∀ m, WithinStageControl encNat m B (totientCPAAdv 5 7)) ∧
      ∀ {ε : ℕ → StageControlProfile → ℝ≥0}, (ε 0 B < 1 ∨ ε 2 B < 1) →
        ¬ Game.IndistinguishableWithin
          (fun adv k => ProbComp.eval (gameOn validMessages nativeKeyGen encrypt adv false k))
          (fun adv k => ProbComp.eval (gameOn validMessages nativeKeyGen encrypt adv true k))
          (WithinStageControl encNat) ε := by
  obtain ⟨B, h1, h2, hw⟩ := (isPPT_totientCPAAdv 5 7).exists_withinStageControl
  refine ⟨B, h1, h2, hw, fun hε => ?_⟩
  rcases hε with h0 | h2'
  · refine Game.IndistinguishableWithin.not_of_lt 0 B (totientCPAAdv 5 7) (hw 0) ?_
    simpa only [Encryption.advantage] using
      h0.trans_eq (advantage_nativeGame_totientCPAAdv_lt_three (by decide : 0 < 3)).symm
  · refine Game.IndistinguishableWithin.not_of_lt 2 B (totientCPAAdv 5 7) (hw 2) ?_
    simpa only [Encryption.advantage] using
      h2'.trans_eq (advantage_nativeGame_totientCPAAdv_lt_three (by decide : 2 < 3)).symm

-- At fixed modulus `d143` (`N = 143`), `totientCPAAdv d143.p d143.q` (`(11, 13)`) breaks
-- `(keyGen fun _ => pure d143)` with exact advantage `1` at every `n` via a single polynomial
-- `StageControlProfile`, and constant factorer `(11, 13)` breaks `WithinDCRControl` below
-- `1 - 143⁻¹` (in particular `1 / 2`).
example :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      (∀ m, WithinStageControl encNat m B (totientCPAAdv d143.p d143.q)) ∧
      ∀ {ε : ℕ → StageControlProfile → ℝ≥0} (n : ℕ), ε n B < 1 →
        ¬ Game.IndistinguishableWithin
          (fun adv k =>
            ProbComp.eval (gameOn validMessages (keyGen fun _ => pure d143) encrypt adv false k))
          (fun adv k =>
            ProbComp.eval (gameOn validMessages (keyGen fun _ => pure d143) encrypt adv true k))
          (WithinStageControl encNat) ε := by
  obtain ⟨B, h1, h2, hw⟩ := (isPPT_totientCPAAdv d143.p d143.q).exists_withinStageControl
  refine ⟨B, h1, h2, hw, fun n hε =>
    Game.IndistinguishableWithin.not_of_lt n B (totientCPAAdv d143.p d143.q) (hw n) ?_⟩
  have hpk : (ProbComp.eval (keyGen (fun _ => pure d143) n)).map Prod.fst =
      PMF.pure (encNat d143.modulus) := by
    simp [keyGen, ProbComp.eval_pure]
  simpa only [Encryption.advantage] using
    hε.trans_eq (advantage_gameOn_totientCPAAdv_eq_one d143 hpk).symm

example :
    ∃ b : Probability.ControlTime.ControlProfile, PolynomiallyBounded b.profile ∧
      (∀ m, WithinDCRControl m b (factorToDCR fun _ _ => pure (11, 13))) ∧
      ¬ Game.IndistinguishableWithin (dcrRealGame fun _ => PMF.pure d143)
        (dcrRandomGame fun _ => PMF.pure d143) WithinDCRControl
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨b, hb, hw⟩ := Probability.ControlTime.exists_withinControlProfile_of_isPPTOn
    (isPPTOn_factorToDCR (F := fun _ _ => pure (11, 13))
      (ComputableInPolyTime.const (11, 13)).isPPTOn)
  refine ⟨b, hb, hw, Game.IndistinguishableWithin.not_of_lt 0 b
    (factorToDCR fun _ _ => pure (11, 13)) (hw 0) (lt_of_lt_of_le ?_
      (advantage_dcrGame_factorToDCR_ge (fun _ => PMF.pure d143) (fun _ _ => pure (11, 13))
        0 143 (by decide)
        (fun d hd => by simp only [PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; rfl)
        (fun d hd ab hab => by
          simp only [PMF.support_pure, Set.mem_singleton_iff, ProbComp.eval_pure] at hd hab
          subst hd; subst hab
          exact ⟨by decide, by decide, rfl⟩)))⟩
  rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
  push_cast
  norm_num

end CslibFrontierTests.Crypto.Paillier
