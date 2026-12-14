/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.CompositeResiduosity.Nonuniform
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Nonuniform
public import CslibFrontier.Crypto.Protocols.PIR.Computational.PaillierFamily
import CslibFrontier.Crypto.Computational.Encryption.Bitwise.Nonuniform
import CslibFrontier.Crypto.Computational.Paillier.Nonuniform

/-!
# Nonuniform Privacy of Paillier Block-Matrix Single-Server cPIR Families

Lifts single-bit and bitwise Paillier encryption (`paillierEncryptBit`, `paillierEncryptWord`) and
the growing 2D block-matrix family `paillierBlockFamily` to nonuniform security under
`NonuniformDCR`.

Because the bounded-word bitwise hybrid reduction passes the side-length cap in unary through
advice, nonuniform privacy of `paillierBlockFamily gen s B` holds for every `PolynomiallyBounded`
side-length schedule `s` without requiring `s` to be computable or placing an upper bound on
generated prime bit-lengths.

## Main results

Under `Cslib.Crypto.Protocols.PIR.Computational.NonuniformDCR`:

* `nonuniformINDCPA_paillierBit`, `nonuniformINDCPAOn_validBoundedWords_paillierBit`,
  `nonuniformWordINDCPA_paillierBit`: single-bit, length-bounded bitwise, and full word nonuniform
  IND-CPA for bitwise Paillier encryption from `NonuniformDCR`.
* `isNonuniformPrivate_paillierBlockFamily`: nonuniform query privacy of `paillierBlockFamily`
  over `Fin (s n ^ 2)` for any `PolynomiallyBounded` side length `s`.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Crypto.BalancedModulus Cslib.Probability Turing.MultiTapeTM

private def advisedBitToNat (A : Encryption.AdvisedAdversaryOf Bool) :
    Encryption.AdvisedAdversaryOf ℕ where
  choose := fun x => bitToNatChoice <$> A.choose x
  guess := A.guess

private theorem isPPT_advisedBitToNat {A : Encryption.AdvisedAdversaryOf Bool}
    (hA : A.IsPPT encBool) : (advisedBitToNat A).IsPPT encNat where
  choose := hA.choose.map computableInPolyTime_bitToNatChoice
  guess := hA.guess

namespace NonuniformDCR

/-- Single-bit nonuniform IND-CPA security of Paillier encryption (`Paillier.keyGen gen`,
`paillierEncryptBit`) from `NonuniformDCR` whenever generated primes have at least `n` bits. -/
theorem nonuniformINDCPA_paillierBit {gen : ℕ → ProbComp BalancedModulus.Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size)
    (hDCR : Cslib.Crypto.NonuniformDCR fun n => ProbComp.eval (gen n)) :
    Encryption.NonuniformINDCPA (Paillier.keyGen gen) paillierEncryptBit := by
  have hind := Paillier.NonuniformDCR.nonuniformINDCPAOn_paillier hsize hDCR
  intro advice hadvice A hA
  have hred := hind advice hadvice (advisedBitToNat A) (isPPT_advisedBitToNat hA)
  have hAdv : (advisedBitToNat A).withAdvice advice =
      bitToNatAdversary (A.withAdvice advice) := rfl
  refine hred.congr fun n => ?_
  have hgame := eval_game_bitToNatAdversary gen Paillier.validMessages n
    fun _ _ _ hpk h₀ h₁ => by
      simp only [Paillier.validMessages, decide_eq_true_eq]
      omega
  simp only [hAdv, ← hgame]

/-- Length-bounded bitwise `NonuniformINDCPAOn` for `(Paillier.keyGen gen, paillierEncryptWord)`
for any `PolynomiallyBounded` length cap `maxLen` (computable or not), from `NonuniformDCR`
without any prime-size upper bound. -/
theorem nonuniformINDCPAOn_validBoundedWords_paillierBit
    {gen : ℕ → ProbComp BalancedModulus.Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size)
    (hDCR : Cslib.Crypto.NonuniformDCR fun n => ProbComp.eval (gen n))
    {maxLen : ℕ → ℕ} (hmax : PolynomiallyBounded maxLen) :
    Encryption.NonuniformINDCPAOn (Encryption.validBoundedWords maxLen) encBits
      (Paillier.keyGen gen) paillierEncryptWord :=
  (nonuniformINDCPA_paillierBit hsize hDCR).nonuniformINDCPAOn_validBoundedWords_bitwiseEncrypt
    isPPTOn_paillierEncryptBit hmax

/-- Multi-bit `NonuniformWordINDCPA` for bitwise Paillier encryption (`Paillier.keyGen gen`,
`paillierEncryptWord`) from `NonuniformDCR` whenever generated primes have bit-length between `n`
and a `PolynomiallyBounded` cap `sizeBound n`. -/
theorem nonuniformWordINDCPA_paillierBit {gen : ℕ → ProbComp BalancedModulus.Desc}
    {sizeBound : ℕ → ℕ} (hbound : Cslib.PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ sizeBound n)
    (hDCR : Cslib.Crypto.NonuniformDCR fun n => ProbComp.eval (gen n)) :
    Encryption.NonuniformWordINDCPA (Paillier.keyGen gen) paillierEncryptWord :=
  (nonuniformINDCPA_paillierBit hsize
    hDCR).nonuniformWordINDCPA_bitwiseEncrypt_of_publicKey_length_le
    ((Cslib.PolynomiallyBounded.const 2).mul hbound)
    (fun n _ hkeys => length_paillierPublicKey_le (hupper n) hkeys)
    isPPTOn_paillierEncryptBit

/-- Nonuniform query privacy of `paillierBlockFamily` under `NonuniformDCR`, for any
`PolynomiallyBounded` side length `s` and arbitrary block-width schedule `B`, with no computability
assumption on `s` and no prime-size upper bound. -/
theorem isNonuniformPrivate_paillierBlockFamily {gen : ℕ → ProbComp BalancedModulus.Desc}
    (s B : ℕ → ℕ) (hs : PolynomiallyBounded s)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size)
    (hDCR : Cslib.Crypto.NonuniformDCR fun n => ProbComp.eval (gen n)) :
    (paillierBlockFamily gen s B).IsNonuniformPrivate fun n => encFinNat (s n ^ 2) :=
  SingleServerCPIRFamily.nonuniformINDCPAOn_isNonuniformPrivate
    (encodeIdx := fun n i => oneHotBits (s n) (flatToMatrixIdx (s n) i).2)
    (nonuniformINDCPAOn_validBoundedWords_paillierBit hsize hDCR hs)
    (fun i _ => (hs.add (.const 1)).mono_of_le fun n => by
      cases i n <;> simp [encSilentOption])
    (fun _ _ _ _ _ => by simp [Encryption.validBoundedWords])
    (fun n i => by
      rw [paillierBlockFamily, SingleServerCPIRFamily.serverQuery_ofSeq,
        SingleServerCPIR.serverQuery_comap, eval_serverQuery_paillierBlockMatrixCPIR])

end NonuniformDCR

end Cslib.Crypto.Protocols.PIR.Computational
