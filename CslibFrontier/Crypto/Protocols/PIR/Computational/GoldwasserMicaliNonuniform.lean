/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity.Nonuniform
public import CslibFrontier.Crypto.Protocols.PIR.Computational.GoldwasserMicaliFamily
public import CslibFrontier.Crypto.Protocols.PIR.Computational.GoldwasserMicaliRecursiveFamily
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Nonuniform
import CslibFrontier.Crypto.Computational.GoldwasserMicali.Nonuniform

/-!
# Nonuniform Privacy of Goldwasser–Micali Single-Server cPIR Families

Lifts the growing 2D matrix (`gmMatrixFamily`) and `d`-dimensional recursive (`gmRecursiveFamily`)
Goldwasser–Micali single-server cPIR families to `SingleServerCPIRFamily.IsNonuniformPrivate`
under `NonuniformQuadraticResiduosityHard`, for both Blum-modulus (`blumKeyGen`) and textbook
(`textbookKeyGen`) key generation.

Because plaintexts and side lengths enter the nonuniform reduction through advice and
`NonuniformQuadraticResiduosityHard` itself implies that the expected non-unit fraction is
negligible, privacy holds for every `PolynomiallyBounded` side-length schedule `s : ℕ → ℕ` without
requiring `s` to be computable or placing bit-length bounds on generated primes.

## Main results

Under `Cslib.Crypto.Protocols.PIR.Computational.NonuniformQuadraticResiduosityHard`:

* `isNonuniformPrivate_gmMatrixFamily_blum`, `isNonuniformPrivate_gmMatrixFamily_textbook`:
  nonuniform query privacy for `gmMatrixFamily` over `Fin (s n ^ 2)`.
* `isNonuniformPrivate_gmRecursiveFamily_blum`, `isNonuniformPrivate_gmRecursiveFamily_textbook`:
  nonuniform query privacy for `gmRecursiveFamily` over `Fin (s n ^ d)`.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

private theorem polynomiallyBounded_encSilentOption_of_length_eq {ι : ℕ → Type}
    {encodeIdx : ∀ n, ι n → List Bool} {len : ℕ → ℕ}
    (hlen : ∀ n (a : ι n), (encodeIdx n a).length = len n)
    (hpoly : PolynomiallyBounded len) (i : ∀ n, Option (ι n)) :
    PolynomiallyBounded (fun n => (encSilentOption encBits ((i n).map (encodeIdx n))).length) :=
  (hpoly.add (.const 1)).mono_of_le fun n => by
    cases h : i n with
    | none => simp [encSilentOption]
    | some a => simp [encSilentOption, hlen n a]

private theorem isNonuniformPrivate_gmMatrixFamily_of_boundedWords
    {keyGen : ℕ → ProbComp (List Bool × List Bool)} {s : ℕ → ℕ} (hs : PolynomiallyBounded s)
    (hword : Encryption.NonuniformINDCPAOn (Encryption.validBoundedWords s) encBits
      keyGen GoldwasserMicali.encryptWord) :
    (gmMatrixFamily keyGen s).IsNonuniformPrivate (fun n => encFinNat (s n ^ 2)) :=
  SingleServerCPIRFamily.nonuniformINDCPAOn_isNonuniformPrivate
    (encodeIdx := fun n i => gmMatrixEncodeWord s n (encFinNat (s n ^ 2) i))
    hword
    (fun i _ => polynomiallyBounded_encSilentOption_of_length_eq
      (fun _ _ => by simp [gmMatrixEncodeWord]) hs i)
    (fun _ _ _ _ _ => by simp [Encryption.validBoundedWords, gmMatrixEncodeWord])
    (eval_serverQuery_gmMatrixFamily keyGen s)

private theorem isNonuniformPrivate_gmRecursiveFamily_of_boundedWords
    {keyGen : ℕ → ProbComp (List Bool × List Bool)} (d : ℕ) {s : ℕ → ℕ}
    (hs : PolynomiallyBounded s)
    (hword : Encryption.NonuniformINDCPAOn
      (Encryption.validBoundedWords fun n => d * s n) encBits
      keyGen GoldwasserMicali.encryptWord) :
    (gmRecursiveFamily keyGen d s).IsNonuniformPrivate (fun n => encFinNat (s n ^ d)) :=
  SingleServerCPIRFamily.nonuniformINDCPAOn_isNonuniformPrivate
    (encodeIdx := fun n i => gmRecursiveEncodeWord d s n (encFinNat (s n ^ d) i))
    hword
    (fun i _ => polynomiallyBounded_encSilentOption_of_length_eq
      (fun _ _ => by simp [gmRecursiveEncodeWord, List.length_flatMap])
      ((PolynomiallyBounded.const d).mul hs) i)
    (fun _ _ _ _ _ => by
      simp [Encryption.validBoundedWords, gmRecursiveEncodeWord, List.length_flatMap])
    (eval_serverQuery_gmRecursiveFamily keyGen d s)

namespace NonuniformQuadraticResiduosityHard

open GoldwasserMicali.NonuniformQuadraticResiduosityHard

/-- Nonuniform query privacy of `gmMatrixFamily` under `blumKeyGen` from
`NonuniformQuadraticResiduosityHard`, for any `PolynomiallyBounded` side length `s` (with no
prime bit-length bounds). -/
theorem isNonuniformPrivate_gmMatrixFamily_blum
    {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hQR : Cslib.Crypto.NonuniformQuadraticResiduosityHard fun n => ProbComp.eval (gen n))
    {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    (gmMatrixFamily (GoldwasserMicali.blumKeyGen gen) s).IsNonuniformPrivate
      (fun n => encFinNat (s n ^ 2)) :=
  isNonuniformPrivate_gmMatrixFamily_of_boundedWords hs
    (nonuniformINDCPAOn_validBoundedWords_blum hblum hQR hs)

/-- Nonuniform query privacy of `gmMatrixFamily` under `textbookKeyGen` from
`NonuniformQuadraticResiduosityHard`, for any `PolynomiallyBounded` side length `s` (with no Blum
restriction or prime bit-length bounds). -/
theorem isNonuniformPrivate_gmMatrixFamily_textbook
    {gen : ℕ → ProbComp ModulusDesc}
    (hQR : Cslib.Crypto.NonuniformQuadraticResiduosityHard fun n => ProbComp.eval (gen n))
    {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    (gmMatrixFamily (GoldwasserMicali.textbookKeyGen gen) s).IsNonuniformPrivate
      (fun n => encFinNat (s n ^ 2)) :=
  isNonuniformPrivate_gmMatrixFamily_of_boundedWords hs
    (nonuniformINDCPAOn_validBoundedWords_textbook hQR hs)

/-- Nonuniform query privacy of `gmRecursiveFamily` under `blumKeyGen` from
`NonuniformQuadraticResiduosityHard`, for any fixed dimension `d` and any `PolynomiallyBounded`
side length `s` (with no prime bit-length bounds). -/
theorem isNonuniformPrivate_gmRecursiveFamily_blum
    {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hQR : Cslib.Crypto.NonuniformQuadraticResiduosityHard fun n => ProbComp.eval (gen n))
    (d : ℕ) {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    (gmRecursiveFamily (GoldwasserMicali.blumKeyGen gen) d s).IsNonuniformPrivate
      (fun n => encFinNat (s n ^ d)) :=
  isNonuniformPrivate_gmRecursiveFamily_of_boundedWords d hs
    (nonuniformINDCPAOn_validBoundedWords_blum hblum hQR
      ((PolynomiallyBounded.const d).mul hs))

/-- Nonuniform query privacy of `gmRecursiveFamily` under `textbookKeyGen` from
`NonuniformQuadraticResiduosityHard`, for any fixed dimension `d` and any `PolynomiallyBounded`
side length `s` (with no Blum restriction or prime bit-length bounds). -/
theorem isNonuniformPrivate_gmRecursiveFamily_textbook
    {gen : ℕ → ProbComp ModulusDesc}
    (hQR : Cslib.Crypto.NonuniformQuadraticResiduosityHard fun n => ProbComp.eval (gen n))
    (d : ℕ) {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    (gmRecursiveFamily (GoldwasserMicali.textbookKeyGen gen) d s).IsNonuniformPrivate
      (fun n => encFinNat (s n ^ d)) :=
  isNonuniformPrivate_gmRecursiveFamily_of_boundedWords d hs
    (nonuniformINDCPAOn_validBoundedWords_textbook hQR
      ((PolynomiallyBounded.const d).mul hs))

end NonuniformQuadraticResiduosityHard

end Cslib.Crypto.Protocols.PIR.Computational
