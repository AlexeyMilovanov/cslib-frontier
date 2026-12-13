/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Encryption.Bitwise
public import CslibFrontier.Crypto.Computational.Encryption.Nonuniform
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Nonuniform multi-bit chosen-plaintext security of bitwise public-key encryption

Nonuniform counterpart of `CslibFrontier.Crypto.Computational.Encryption.Bitwise`: lifts
single-bit `NonuniformINDCPA` through the coordinate hybrid reduction `bitwiseToSingle`
(`advantage_bitwiseEncrypt_eq`) to multi-bit `NonuniformINDCPAOn` and `NonuniformWordINDCPA`.

Because the reduction may carry the length bound `maxLen n` in unary inside its advice word
alongside the adversary's own advice, the bounded-word hybrid step
`NonuniformINDCPA.nonuniformINDCPAOn_validBoundedWords_bitwiseEncrypt` requires only
`PolynomiallyBounded maxLen` (no computability assumption on `maxLen`).

## Main results

* `Cslib.Crypto.Encryption.NonuniformINDCPA.nonuniformINDCPAOn_validBoundedWords_bitwiseEncrypt`:
  nonuniform bitwise hybrid step for `validBoundedWords maxLen` with any `PolynomiallyBounded`
  (not necessarily computable) length cap `maxLen`.
* `Cslib.Crypto.Encryption.nonuniformWordINDCPA_of_nonuniformINDCPAOn_validBoundedWords`:
  bounded-length nonuniform security implies full `NonuniformWordINDCPA` whenever supported public
  keys have polynomially bounded length.
* `NonuniformINDCPA.nonuniformWordINDCPA_bitwiseEncrypt_of_publicKey_length_le`,
  `NonuniformINDCPA.nonuniformWordINDCPA_bitwiseEncrypt`: single-bit
  `NonuniformINDCPA` implies `NonuniformWordINDCPA` for public-key-bounded schemes and strict-PPT
  key generators.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 12.2.2 (locator not verified).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 11.2 (Attack Game 11.1, p. 436) and Section 11.3.2.
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Advised coordinate hybrid reduction -/

/-- Pack a unary length cap `maxLen n` and an adversary advice word `advice n` into a single
advice word for `advisedBitwiseToSingle`. -/
private def bitwiseHybridAdvice (maxLen : ℕ → ℕ) (advice : ℕ → List Bool) (n : ℕ) : List Bool :=
  encProd encUnary encBits (maxLen n, advice n)

private theorem polynomiallyBounded_bitwiseHybridAdvice {maxLen : ℕ → ℕ}
    {advice : ℕ → List Bool} (hmax : PolynomiallyBounded maxLen)
    (hadvice : PolynomiallyBounded (fun n => (advice n).length)) :
    PolynomiallyBounded (fun n => (bitwiseHybridAdvice maxLen advice n).length) := by
  refine (((PolynomiallyBounded.const 2).mul hmax).add (.const 1)).add hadvice
    |>.mono_of_le fun n => ?_
  dsimp only [bitwiseHybridAdvice]
  enc_len

/-- Advised single-bit coordinate-hybrid reduction wrapping an advised word adversary. The packed
advice word `a` carries `(m, innerAdv)` under `encProd encUnary encBits`: `m` is read as
`(undelimit a).length`, and `innerAdv` is read as `dropDelimited a`. -/
private noncomputable def advisedBitwiseToSingle
    (valid : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (maxLen : ℕ → List Bool → ℕ)
    (adversary : AdvisedAdversaryOf (List Bool)) : AdvisedAdversaryOf Bool where
  choose := fun ⟨⟨n, a⟩, pk⟩ =>
    (bitwiseToSingle (fun k => valid k a) encrypt (fun k => maxLen k a)
      ⟨fun k pk' => adversary.choose ((k, dropDelimited a), pk'), adversary.guess⟩).choose n pk
  guess :=
    (bitwiseToSingle (fun _ _ _ _ => false) encrypt (fun _ => 0)
      ⟨fun _ _ => pure { msg₀ := [], msg₁ := [], state := [] }, adversary.guess⟩).guess

private theorem isPPT_advisedBitwiseToSingle
    {valid : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {maxLen : ℕ → List Bool → ℕ}
    {adversary : AdvisedAdversaryOf (List Bool)}
    (hvalid : ComputableInPolyTime (fun ⟨⟨n, a⟩, pk, m₀, m₁⟩ => valid n a pk m₀ m₁)
      (encProd (encProd encUnary encBits) (encProd encBits (encProd encBits encBits))) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, k, b⟩ => encrypt n k b))
    (hmax : ComputableInPolyTime (fun ⟨n, a⟩ => maxLen n a) (encProd encUnary encBits) encUnary)
    (hadversary : adversary.IsPPT encBits) :
    (advisedBitwiseToSingle valid encrypt maxLen adversary).IsPPT encBool where
  choose := by
    have hch : IsPPTOn encAdvisedInput (encChoiceOut encBits)
        (fun ⟨⟨n, a⟩, pk⟩ => adversary.choose ((n, dropDelimited a), pk)) := by
      have _ := hadversary.choose
      unfold encAdvisedInput encAdvisedInputWith
      realize_ppt
    exact isPPTOn_bitwiseToSingle_choose_advised (guess := adversary.guess) hvalid hmax hch
  guess := isPPTOn_bitwiseToSingle_guess hencrypt hadversary.guess

private theorem withAdvice_advisedBitwiseToSingle
    (validCtx : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (maxLenCtx : ℕ → List Bool → ℕ)
    (maxLen : ℕ → ℕ)
    (advice : ℕ → List Bool)
    (adversary : AdvisedAdversaryOf (List Bool))
    (hv : ∀ n, validCtx n (bitwiseHybridAdvice maxLen advice n) = valid n)
    (hm : ∀ n, maxLenCtx n (bitwiseHybridAdvice maxLen advice n) = maxLen n) :
    (advisedBitwiseToSingle validCtx encrypt maxLenCtx adversary).withAdvice
        (bitwiseHybridAdvice maxLen advice) =
      bitwiseToSingle valid encrypt maxLen (adversary.withAdvice advice) := by
  have hchoose :
      ((advisedBitwiseToSingle validCtx encrypt maxLenCtx adversary).withAdvice
        (bitwiseHybridAdvice maxLen advice)).choose =
      (bitwiseToSingle valid encrypt maxLen (adversary.withAdvice advice)).choose := by
    funext n pk
    exact bitwiseToSingle_choose_congr (hv n) (hm n) (by
      simp [bitwiseHybridAdvice, AdvisedAdversaryOf.withAdvice])
  have hguess :
      ((advisedBitwiseToSingle validCtx encrypt maxLenCtx adversary).withAdvice
        (bitwiseHybridAdvice maxLen advice)).guess =
      (bitwiseToSingle valid encrypt maxLen (adversary.withAdvice advice)).guess :=
    bitwiseToSingle_guess_congr rfl
  rcases h1 : (advisedBitwiseToSingle validCtx encrypt maxLenCtx adversary).withAdvice
      (bitwiseHybridAdvice maxLen advice) with ⟨c₁, g₁⟩
  rcases h2 : bitwiseToSingle valid encrypt maxLen (adversary.withAdvice advice) with ⟨c₂, g₂⟩
  rw [h1, h2] at hchoose hguess
  exact congrArg₂ AdversaryOf.mk hchoose hguess

/-! ### Asymptotic nonuniform 1-bit-to-multi-bit chosen-plaintext security -/

/-- Length-bounded nonuniform bitwise hybrid step for `validBoundedWords maxLen`: for any
`PolynomiallyBounded` length cap `maxLen` (computable or not), single-bit
`NonuniformINDCPA keyGen encrypt` and strict-PPT `encrypt` imply
`NonuniformINDCPAOn (validBoundedWords maxLen) encBits keyGen (bitwiseEncrypt encrypt)`. -/
theorem NonuniformINDCPA.nonuniformINDCPAOn_validBoundedWords_bitwiseEncrypt
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {maxLen : ℕ → ℕ}
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, k, b⟩ => encrypt n k b))
    (hmax : PolynomiallyBounded maxLen)
    (h : NonuniformINDCPA keyGen encrypt) :
    NonuniformINDCPAOn (validBoundedWords maxLen) encBits keyGen (bitwiseEncrypt encrypt) := by
  intro advice hadvice adversary hadversary
  let validCtx : ℕ → List Bool → List Bool → List Bool → List Bool → Bool :=
    fun _ a _ m₀ m₁ => (m₀.length == m₁.length) && decide (m₀.length ≤ (undelimit a).length)
  let maxLenCtx : ℕ → List Bool → ℕ := fun _ a => (undelimit a).length
  have hvalidCtx : ComputableInPolyTime (fun ⟨⟨n, a⟩, pk, m₀, m₁⟩ => validCtx n a pk m₀ m₁)
      (encProd (encProd encUnary encBits) (encProd encBits (encProd encBits encBits))) encBool := by
    dsimp only [validCtx]
    realize_ppt
  have hmaxCtx : ComputableInPolyTime (fun ⟨n, a⟩ => maxLenCtx n a)
      (encProd encUnary encBits) encUnary := by
    dsimp only [maxLenCtx]
    realize_ppt
  have hvEq (n : ℕ) :
      validCtx n (bitwiseHybridAdvice maxLen advice n) = validBoundedWords maxLen n := by
    funext _ m₀ m₁
    simp [validCtx, validBoundedWords, bitwiseHybridAdvice]
  have hmEq (n : ℕ) : maxLenCtx n (bitwiseHybridAdvice maxLen advice n) = maxLen n := by
    simp [maxLenCtx, bitwiseHybridAdvice]
  have hsingle := h (bitwiseHybridAdvice maxLen advice)
    (polynomiallyBounded_bitwiseHybridAdvice hmax hadvice)
    (advisedBitwiseToSingle validCtx encrypt maxLenCtx adversary)
    (isPPT_advisedBitwiseToSingle hvalidCtx hencrypt hmaxCtx hadversary)
  change Negligible (fun n => advantage (game keyGen encrypt
    ((advisedBitwiseToSingle validCtx encrypt maxLenCtx adversary).withAdvice
      (bitwiseHybridAdvice maxLen advice))) n) at hsingle
  rw [withAdvice_advisedBitwiseToSingle validCtx (validBoundedWords maxLen) encrypt maxLenCtx
    maxLen advice adversary hvEq hmEq] at hsingle
  have hdyadic : PolynomiallyBounded (fun n => dyadicSize (maxLen n)) :=
    dyadicSize_polynomiallyBounded.comp hmax
  negligible using fun n =>
    (advantage_bitwiseEncrypt_eq (validBoundedWords maxLen) keyGen encrypt maxLen
      (adversary.withAdvice advice) n fun _ _ _ _ hv => by
        simpa only [validBoundedWords, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          using hv).le

/-- For any word encryption `encWord` and key generator `keyGen` whose supported public keys have
polynomially bounded bit-length `pkBound n`, nonuniform chosen-plaintext security on
`validBoundedWords maxLen` for every unary polynomial-time length cap `maxLen : ℕ → ℕ` implies full
`NonuniformWordINDCPA keyGen encWord`. -/
theorem nonuniformWordINDCPA_of_nonuniformINDCPAOn_validBoundedWords
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encWord : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {pkBound : ℕ → ℕ}
    (hpkBound : Cslib.PolynomiallyBounded pkBound)
    (hpkLen : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support → keys.1.length ≤ pkBound n)
    (hbounded : ∀ (maxLen : ℕ → ℕ), ComputableInPolyTime maxLen encUnary encUnary →
      NonuniformINDCPAOn (validBoundedWords maxLen) encBits keyGen encWord) :
    NonuniformWordINDCPA keyGen encWord := by
  intro advice hadvice adversary hadversary
  obtain ⟨ck, dk, hpkPoly⟩ := Cslib.polynomiallyBounded_iff_le.mp hpkBound
  obtain ⟨cv, dv, hadvPoly⟩ := Cslib.polynomiallyBounded_iff_le.mp hadvice
  obtain ⟨ca, da, hchooseLen⟩ := hadversary.choose.length_le
  let maxLen (n : ℕ) : ℕ :=
    ca * (4 * n + 2 * (cv * (n + 1) ^ dv) + 2 * (ck * (n + 1) ^ dk) + 10) ^ da
  have hmax : ComputableInPolyTime maxLen encUnary encUnary := by
    dsimp only [maxLen]
    fun_prop
  have heqGame (bit : Bool) (n : ℕ) :
      ProbComp.eval (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen
        encWord (adversary.withAdvice advice) bit n) =
      ProbComp.eval (gameOn (validBoundedWords maxLen) keyGen
        encWord (adversary.withAdvice advice) bit n) := by
    simp only [gameOn, AdvisedAdversaryOf.withAdvice, pmf_norm, apply_ite ProbComp.eval]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys =>
      Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun choice hchoice => ?_
    have hmsgLen : choice.msg₀.length ≤ maxLen n := by
      have hout := hchooseLen ((n, advice n), keys.1) choice hchoice
      have hk : keys.1.length ≤ ck * (n + 1) ^ dk := (hpkLen n keys hkeys).trans (hpkPoly n)
      have ha : (advice n).length ≤ cv * (n + 1) ^ dv := hadvPoly n
      have hin : (encAdvisedInput ((n, advice n), keys.1)).length + 1 ≤
          4 * n + 2 * (cv * (n + 1) ^ dv) + 2 * (ck * (n + 1) ^ dk) + 10 := by
        unfold encAdvisedInput encAdvisedInputWith
        enc_len
      have hm₀ : choice.msg₀.length ≤ (encChoiceOut encBits choice).length := by
        enc_len [encChoiceOut_apply, encChoiceOutFields, encMessagePair_apply]
      exact hm₀.trans (hout.trans (Nat.mul_le_mul_left ca (Nat.pow_le_pow_left hin da)))
    simp only [validBoundedWords, decide_eq_true hmsgLen, Bool.and_true]
  simpa only [heqGame] using hbounded maxLen hmax advice hadvice adversary hadversary

/-- Public-key-bounded nonuniform bitwise hybrid step: when every public key produced by `keyGen n`
has bit length at most `pkBound n` for a polynomially bounded function `pkBound`, single-bit
`NonuniformINDCPA keyGen encrypt` and strict-PPT `encrypt` imply
`NonuniformWordINDCPA keyGen (bitwiseEncrypt encrypt)`. -/
theorem NonuniformINDCPA.nonuniformWordINDCPA_bitwiseEncrypt_of_publicKey_length_le
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {pkBound : ℕ → ℕ}
    (hpkBound : Cslib.PolynomiallyBounded pkBound)
    (hpkLen : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support → keys.1.length ≤ pkBound n)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, k, b⟩ => encrypt n k b))
    (h : NonuniformINDCPA keyGen encrypt) :
    NonuniformWordINDCPA keyGen (bitwiseEncrypt encrypt) :=
  nonuniformWordINDCPA_of_nonuniformINDCPAOn_validBoundedWords hpkBound hpkLen fun _ hmax =>
    h.nonuniformINDCPAOn_validBoundedWords_bitwiseEncrypt hencrypt hmax.polynomiallyBounded

/-- Nonuniform bitwise hybrid step for strict-PPT key generation: when `keyGen` and `encrypt` are
uniform strict PPT, single-bit `NonuniformINDCPA keyGen encrypt` implies
`NonuniformWordINDCPA keyGen (bitwiseEncrypt encrypt)`. -/
theorem NonuniformINDCPA.nonuniformWordINDCPA_bitwiseEncrypt
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, k, b⟩ => encrypt n k b))
    (h : NonuniformINDCPA keyGen encrypt) :
    NonuniformWordINDCPA keyGen (bitwiseEncrypt encrypt) := by
  obtain ⟨c, d, hcap, hbound⟩ := exists_keyLength_bound hkeyGen
  exact h.nonuniformWordINDCPA_bitwiseEncrypt_of_publicKey_length_le hcap.polynomiallyBounded
    (fun n keys hkeys => (Nat.le_add_right _ _).trans (hbound n keys hkeys)) hencrypt

/- A constant single-bit ciphertext is nonuniformly `INDCPA`, and hence its bitwise encryption is
`NonuniformWordINDCPA`. -/
private example :
    NonuniformWordINDCPA (fun _ => pure ([], [])) (bitwiseEncrypt fun _ _ _ => pure []) :=
  NonuniformINDCPA.nonuniformWordINDCPA_bitwiseEncrypt
    (by realize_ppt) (by realize_ppt)
    (fun _ _ _ _ => negligible_zero.congr fun n => by simp [gameOn, Game.advantage])

end Cslib.Crypto.Encryption
