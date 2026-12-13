/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Benaloh.Security
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.Tactic.NormNum.Prime

set_option linter.privateModule false

/-!
# Security and Nonvacuity Tests for Benaloh Encryption

Tests for `CslibFrontier.Crypto.Computational.Benaloh.KeyGen` and
`CslibFrontier.Crypto.Computational.Benaloh.Security`:

* Concrete `PrimeResiduosityDesc` witness `desc21` (`p = 7`, `q = 3`, `r = 3`, exercising the
  `q = 3` boundary), with `decide` checks on residuosity, message admissibility, bounded
  decryption, and ciphertext multiplication.
* Client instantiations of `isPPTOn_keyGen`, `closeTo_decrypt_encryptMsg_keyGen`, and
  `decrypt_mulCiphertexts`.
* Nonvacuity theorem `not_higherResiduosityHard_const`: `HigherResiduosityHard` fails for every
  fixed `PrimeResiduosityDesc` via `HigherResiduosityHard.modulusFactoringHard`.
-/

namespace CslibFrontierTests.Crypto.BenalohSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Benaloh
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete PrimeResiduosityDesc witness (`q = 3` boundary) and `decide` checks -/

/-- Minimal valid Benaloh descriptor `N = 7 * 3 = 21`, `r = 3`, exercising the `q = 3`
boundary of `2 < q`. -/
private def desc21 : PrimeResiduosityDesc where
  p := 7
  q := 3
  r := 3
  prime_p := by norm_num
  prime_q := by norm_num
  p_ne_q := by decide
  two_lt_q := by decide
  prime_r := by norm_num
  r_dvd_p_sub_one := ⟨2, by decide⟩
  coprime_r_p_div := by decide
  coprime_r_q_sub_one := by decide

example : isNonRthResidue 21 4 2 = true := by decide
example : isNonRthResidue 21 4 8 = false := by decide
example : isNonRthResidue 35 8 2 = true := by decide

example : validMessages 0 (publicKey 21 3 2) 1 2 = true := by decide
example : validMessages 0 (publicKey 21 3 2) 2 3 = false := by decide

example :
    decrypt (secretKey 21 3 4 2)
      (encNat (powMod 21 2 2 * powMod 21 5 3 % 21)) = some 2 := by
  decide

example :
    decrypt (secretKey 35 3 8 2)
      (mulCiphertexts (publicKey 35 3 2)
        (encNat (powMod 35 2 1 * powMod 35 4 3 % 35))
        (encNat (powMod 35 2 2 * powMod 35 11 3 % 35))) = some 0 := by
  decide

/-! ### Client instantiations of PPT, correctness, and homomorphism -/

/-- Constant `PrimeResiduosityDesc` generator always returning `d`. -/
private noncomputable def constGen (d : PrimeResiduosityDesc) :
    ℕ → ProbComp PrimeResiduosityDesc :=
  fun _ => pure d

private theorem isPPTOn_constGen (d : PrimeResiduosityDesc) :
    IsPPTOn encUnary PrimeResiduosityDesc.encPrimeResiduosityDesc (constGen d) :=
  (ComputableInPolyTime.const (encIn := encUnary)
    (encOut := PrimeResiduosityDesc.encPrimeResiduosityDesc) d).isPPTOn

example (d : PrimeResiduosityDesc) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen (constGen d)) :=
  isPPTOn_keyGen (isPPTOn_constGen d)

example (n m : ℕ) (hm : m < 3) :
    CloseTo
      (ProbComp.eval (do
        let keys ← keyGen (constGen desc21) n
        let ct ← encryptMsg n keys.1 m
        return decrypt keys.2 ct))
      (PMF.pure (some m)) ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) :=
  closeTo_decrypt_encryptMsg_keyGen (constGen desc21) n m fun d hd => by
    simp only [constGen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    exact hd ▸ hm

example :
    decrypt (secretKey 21 3 4 2)
      (mulCiphertexts (publicKey 21 3 2) (encNat 2) (encNat 4)) = some 0 :=
  decrypt_mulCiphertexts desc21 (y := 2) (ct₁ := encNat 2) (ct₂ := encNat 4) (m₁ := 1) (m₂ := 2)
    (by decide) (by decide) (by decide)

/-! ### Nonvacuity of HigherResiduosityHard -/

/-- **Nonvacuity of `HigherResiduosityHard`**: no fixed descriptor law
`fun _ => PMF.pure d` can satisfy `HigherResiduosityHard`, because the trivial factoring
algorithm returning `(d.p, d.q)` wins `modulusFactoringGame` with probability `1`. -/
private theorem not_higherResiduosityHard_const (d : PrimeResiduosityDesc) :
    ¬ HigherResiduosityHard (fun _ => PMF.pure d) := by
  intro h
  have hneg := h.modulusFactoringHard (fun _ _ => pure (d.p, d.q))
    (ComputableInPolyTime.const (encIn := encProd encUnary encNat)
      (encOut := encProd encNat encNat) (d.p, d.q)).isPPTOn
  have hone (n : ℕ) :
      Game.succProbability
        (modulusFactoringGame (fun _ => (PMF.pure d).map PrimeResiduosityDesc.modulus)
          (fun _ _ => pure (d.p, d.q)) n) = 1 := by
    simp only [modulusFactoringGame, PMF.pure_map, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.pure_bind, ProbComp.eval_pure, Game.succProbability,
      PMF.pure_apply]
    have hw : 1 < d.p ∧ 1 < d.q ∧ True := ⟨d.prime_p.one_lt, d.prime_q.one_lt, trivial⟩
    simp only [decide_eq_true hw, ↓reduceIte, ENNReal.toNNReal_one]
  simp only [hone] at hneg
  exact not_negligible_const one_ne_zero hneg

example : ¬ HigherResiduosityHard (fun _ => PMF.pure desc21) :=
  not_higherResiduosityHard_const desc21

end CslibFrontierTests.Crypto.BenalohSecurity
