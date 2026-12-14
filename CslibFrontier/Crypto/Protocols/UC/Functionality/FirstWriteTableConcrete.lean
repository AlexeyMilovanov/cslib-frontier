/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Crypto.Protocols.UC.Functionality.FirstWriteTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Shared Encoding, Polytime, and Monotonicity Helpers for `insertTableIfAbsent`

Original library infrastructure (no cited theorem) consolidating the framed wire encoding,
additive bit-length bound, multi-tape polynomial-time certificate, and first-write-wins
monotonicity lifting lemma for `insertTableIfAbsent`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/FirstWriteTable.lean`) in the static-corruption,
fixed-`n`-party, pull-only UC model (`#6043`, `#11047`).

Shared by `UCSymmetricAE` (`ProtocolPPT.lean`, `Reduction.lean`), `UCPKE` (`Replay.lean`,
`CoreStep.lean`, `CoreBound.lean`, `Adversary.lean`), and `PKEConcrete.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encFirstWriteTable`: framed word encoding
  `encList (encProd encBits encBits)` for `List (List Bool × List Bool)` association tables.
* `Cslib.Crypto.Protocols.UC.FirstWriteRel`: reflexive, transitive first-write extension relation
  stating that every existing `lookup` binding is preserved.

## Main results

* `Cslib.Crypto.Protocols.UC.length_encFirstWriteTable_insertTableIfAbsent_le`: additive encoded
  bit-length bound (`≤ 4 * c.length + 2 * m.length + 3`) for `insertTableIfAbsent`.
* `Cslib.Crypto.Protocols.UC.computableInPolyTime_insertTableIfAbsent`: compositional multi-tape
  polynomial-time certificate for `insertTableIfAbsent` under `encFirstWriteTable`.
* `Cslib.Crypto.Protocols.UC.FirstWriteRel.refl`,
  `Cslib.Crypto.Protocols.UC.FirstWriteRel.trans`,
  `Cslib.Crypto.Protocols.UC.FirstWriteRel.insertTableIfAbsent`: preorder and single-step
  monotonicity laws for `FirstWriteRel`.
* `Cslib.Crypto.Protocols.UC.execMachine_firstWriteRel_of_handle`: multi-step `FirstWriteRel`
  lifting across `execMachine`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-- Wire encoding of a `List (List Bool × List Bool)` association table as a framed list of
framed `(ciphertext, plaintext)` bit-string pairs. -/
abbrev encFirstWriteTable : List (List Bool × List Bool) ↪ List Bool :=
  encList (encProd encBits encBits)

/-- Each `insertTableIfAbsent` increases the `encFirstWriteTable` bit length by at most
`4 * c.length + 2 * m.length + 3` bits. -/
theorem length_encFirstWriteTable_insertTableIfAbsent_le
    (table : List (List Bool × List Bool)) (c m : List Bool) :
    (encFirstWriteTable (insertTableIfAbsent table c m)).length ≤
      (encFirstWriteTable table).length + (4 * c.length + 2 * m.length + 3) := by
  unfold insertTableIfAbsent
  split_ifs
  · omega
  · enc_len [encFirstWriteTable]

/-- First-write-wins table insertion `insertTableIfAbsent` preserves polynomial-time computability
under `encFirstWriteTable`. -/
theorem computableInPolyTime_insertTableIfAbsent {γ : Type} {enc : γ ↪ List Bool}
    {tbl : γ → List (List Bool × List Bool)} {k v : γ → List Bool}
    (ht : ComputableInPolyTime tbl enc encFirstWriteTable)
    (hk : ComputableInPolyTime k enc encBits) (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun a => insertTableIfAbsent (tbl a) (k a) (v a))
      enc encFirstWriteTable := by
  unfold insertTableIfAbsent
  polytime

/-- Monotone first-write extension relation on association tables: every key-value binding present
in `t₁` remains bound to the same value in `t₂`. -/
@[expose] def FirstWriteRel (t₁ t₂ : List (List Bool × List Bool)) : Prop :=
  ∀ c m, t₁.lookup c = some m → t₂.lookup c = some m

namespace FirstWriteRel

/-- `FirstWriteRel` is reflexive. -/
theorem refl (t : List (List Bool × List Bool)) : FirstWriteRel t t :=
  fun _ _ h => h

/-- `FirstWriteRel` is transitive. -/
theorem trans {t₁ t₂ t₃ : List (List Bool × List Bool)}
    (h₁₂ : FirstWriteRel t₁ t₂) (h₂₃ : FirstWriteRel t₂ t₃) : FirstWriteRel t₁ t₃ :=
  fun c m h => h₂₃ c m (h₁₂ c m h)

/-- Single-step `insertTableIfAbsent` extends a table monotonically under `FirstWriteRel`. -/
theorem insertTableIfAbsent (t : List (List Bool × List Bool)) (c m : List Bool) :
    FirstWriteRel t (UC.insertTableIfAbsent t c m) :=
  fun _ _ h => lookup_insertTableIfAbsent_of_some h c m

end FirstWriteRel

/-- Lifting single-step `FirstWriteRel` preservation of `(π κ C).handle` across arbitrary
`execMachine π A κ C` executions. -/
theorem execMachine_firstWriteRel_of_handle {n : ℕ} {In Out NetQ NetR AdvQ AdvR α : Type}
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n))
    (getTable : (π κ C).State → List (List Bool × List Bool))
    (hstep : ∀ q s r, r ∈ (Machine.closeEval (((π κ C).handle q).run s)).support →
      FirstWriteRel (getTable s) (getTable r.2))
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    (st₀ : (execMachine π A κ C).State) {a : α} {st₁ : (execMachine π A κ C).State}
    (hres : (a, st₁) ∈
      (Machine.closeEval ((execMachine π A κ C).runFrom prog st₀)).support) :
    FirstWriteRel (getTable st₀.2) (getTable st₁.2) :=
  execMachine_invariant_of_mem_support_runFrom π A κ C
    (fun s s' => FirstWriteRel (getTable s) (getTable s'))
    (fun s => FirstWriteRel.refl (getTable s))
    (fun h₁₂ h₂₃ => h₁₂.trans h₂₃) hstep prog st₀ hres

end Cslib.Crypto.Protocols.UC
