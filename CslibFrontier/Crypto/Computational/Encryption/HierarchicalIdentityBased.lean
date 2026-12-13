/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Basic

/-!
# Hierarchical identity-based encryption (`HIBE`) interface

This module defines the generic typed hierarchical identity-based encryption (`Cslib.Crypto.HIBE`)
interface alongside `Cslib.Crypto.IBE`
(`CslibFrontier.Crypto.Computational.Encryption.IdentityBased`), extending identity-based
encryption with hierarchical list identities `List Id` and public-key delegation `delegate`.

## Scope

This module provides the scheme record and zero-error decryption correctness definitions (`Correct`,
`delegateChain`, `DelegateCorrect`) for a single typed scheme. Depth bounds or component-validity
predicates (such as forbidding zero components in BBG '05) are passed via the `ValidId` parameter
rather than fixed in the record, so both bounded-depth and unbounded-depth HIBE schemes share the
same interface. Security games and reductions live in scheme- or model-specific modules (for
example `CslibFrontier.Crypto.Computational.BBGHIBE.Security`, tracked toward `#4088`, `#5285`,
`#5293`, and `#5739`).

## Main definitions

* `Cslib.Crypto.HIBE`: typed hierarchical identity-based encryption scheme record.
* `Cslib.Crypto.HIBE.Correct`: zero-error decryption correctness for freshly generated keys.
* `Cslib.Crypto.HIBE.delegateChain`: iterated public-key delegation along a suffix of identity
  components.
* `Cslib.Crypto.HIBE.DelegateCorrect`: zero-error decryption correctness after arbitrary delegation
  chains.

## Main results

* `Cslib.Crypto.HIBE.DelegateCorrect.correct`: delegation correctness specializes (at `ext = []`) to
  fresh key-generation correctness.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability

/-- A hierarchical identity-based encryption (HIBE) scheme with master public keys `MPK`, master
secret keys `MSK`, identity components `Id`, hierarchical secret keys `SK`, messages `M`, and
ciphertexts `CT`. Decryption returns `none` for rejection. -/
structure HIBE (MPK MSK Id SK M CT : Type) where
  /-- Setup algorithm: sample a master public/secret key pair. -/
  setup : ProbComp (MPK × MSK)
  /-- Key generation algorithm: derive a secret key for a hierarchical identity from `msk`. -/
  keyGen : MSK → List Id → ProbComp SK
  /-- Delegation algorithm: derive a secret key for `ID ++ [idNext]` from `mpk` and a key for
  `ID`, without using `msk`. -/
  delegate : MPK → List Id → SK → Id → ProbComp SK
  /-- Encryption algorithm: encrypt a message to a hierarchical identity under `mpk`. -/
  encrypt : MPK → List Id → M → ProbComp CT
  /-- Deterministic decryption algorithm, returning `none` on rejection. -/
  decrypt : SK → CT → Option M

namespace HIBE

variable {MPK MSK Id SK M CT : Type}

/-- Zero-error decryption correctness of an HIBE scheme for freshly generated keys on every valid
identity `ID`. -/
@[expose] def Correct (S : HIBE MPK MSK Id SK M CT) (ValidId : List Id → Prop) : Prop :=
  ∀ keys ∈ (ProbComp.eval S.setup).support,
    ∀ ID, ValidId ID → ∀ m,
      ∀ sk ∈ (ProbComp.eval (S.keyGen keys.2 ID)).support,
        ∀ c ∈ (ProbComp.eval (S.encrypt keys.1 ID m)).support,
          S.decrypt sk c = some m

/-- Iterated delegation: extend a secret key for `ID` along a suffix `ext` of identity components
using only `mpk` and repeated calls to `S.delegate`. -/
@[expose] def delegateChain (S : HIBE MPK MSK Id SK M CT) (mpk : MPK) :
    List Id → SK → List Id → ProbComp SK
  | _, sk, [] => pure sk
  | ID, sk, x :: xs => do
    let sk' ← S.delegate mpk ID sk x
    S.delegateChain mpk (ID ++ [x]) sk' xs

/-- Zero-error decryption correctness after an arbitrary chain of `delegate` calls, whenever both
the starting identity `ID` and the extended identity `ID ++ ext` are valid. -/
@[expose] def DelegateCorrect (S : HIBE MPK MSK Id SK M CT) (ValidId : List Id → Prop) : Prop :=
  ∀ keys ∈ (ProbComp.eval S.setup).support,
    ∀ ID ext, ValidId ID → ValidId (ID ++ ext) → ∀ m,
      ∀ sk ∈ (ProbComp.eval (S.keyGen keys.2 ID)).support,
        ∀ sk' ∈ (ProbComp.eval (S.delegateChain keys.1 ID sk ext)).support,
          ∀ c ∈ (ProbComp.eval (S.encrypt keys.1 (ID ++ ext) m)).support,
            S.decrypt sk' c = some m

/-- Delegation correctness specializes (at `ext = []`) to key-generation correctness. -/
theorem DelegateCorrect.correct {S : HIBE MPK MSK Id SK M CT} {ValidId : List Id → Prop}
    (h : S.DelegateCorrect ValidId) : S.Correct ValidId := by
  intro keys hkeys ID hID m sk hsk c hc
  have hID' : ValidId (ID ++ []) := by simpa using hID
  have hsk' : sk ∈ (ProbComp.eval (S.delegateChain keys.1 ID sk [])).support := by
    simp [delegateChain]
  have hc' : c ∈ (ProbComp.eval (S.encrypt keys.1 (ID ++ []) m)).support := by
    simpa using hc
  exact h keys hkeys ID [] hID hID' m sk hsk sk hsk' c hc'

end HIBE

end Cslib.Crypto
