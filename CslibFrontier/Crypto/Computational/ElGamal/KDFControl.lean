/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.ElGamal.KDF
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-Control KDF Predicate and Constant-KDF Refutation Witness

Shared finite-control KDF definitions for `PrimeOrderGroupFamily` constructions:

* `Cslib.Crypto.PrimeOrderGroupFamily.WithinKDFControl`: finite-control concrete predicate on
  `F.KDFDistinguisher` via `F.encKDFInput`.
* `Cslib.Crypto.PrimeOrderGroupFamily.kdf_of_controlWithin`: recovers asymptotic
  `PrimeOrderGroupFamily.SecureKDF` from negligible `WithinKDFControl` bounds.
* `Cslib.Crypto.PrimeOrderGroupFamily.constKdfKEMDistinguisher` and
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_constKdfKEMDistinguisher`: shared uniform strict-PPT
  KEM distinguisher checking whether the encapsulated key equals `List.replicate k false`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.ControlTime Turing.MultiTapeTM Encryption
open scoped NNReal

/-- A key-derivation distinguisher over `F` runs within finite-control profile `B` on
`F.encKDFInput`. -/
abbrev WithinKDFControl (F : PrimeOrderGroupFamily) (n : ℕ) (B : ControlProfile)
    (distinguisher : F.KDFDistinguisher) : Prop :=
  WithinControlProfile F.encKDFInput encBool n B fun x =>
    distinguisher x.secParam x.groupParameters x.leftPublic x.rightPublic x.key

/-- Recover asymptotic `PrimeOrderGroupFamily.SecureKDF` from finite-control concrete
`WithinKDFControl` bounds that are negligible for every polynomially bounded step profile. -/
theorem kdf_of_controlWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ} {ε : ℕ → ControlProfile → ℝ≥0}
    (hKDF : Game.IndistinguishableWithin (F.kdfRealGame setup H) (F.kdfIdealGame setup msgLen)
      (WithinKDFControl F) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    F.SecureKDF setup H msgLen := by
  intro D hD
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg b hb) fun n => hKDF n b D (hw n)

/-- Constant-KDF KEM distinguisher checking whether the encapsulated key equals
`List.replicate k false`. -/
@[expose] def constKdfKEMDistinguisher (k : ℕ) : Distinguisher :=
  fun _ input => pure (decide (undelimit (dropDelimited input) = List.replicate k false))

/-- `constKdfKEMDistinguisher k` is uniform strict PPT. -/
theorem isPPT_constKdfKEMDistinguisher (k : ℕ) :
    IsPPT encBool (constKdfKEMDistinguisher k) := by
  realize_ppt [constKdfKEMDistinguisher]

end Cslib.Crypto.PrimeOrderGroupFamily
