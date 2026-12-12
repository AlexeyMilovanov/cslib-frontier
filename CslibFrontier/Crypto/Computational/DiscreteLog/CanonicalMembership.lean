/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable

/-!
# Canonical encoding membership predicates for prime-order group families

A `CanonicalElemMembership F` bundles a polynomial-time Boolean predicate `isElem d w` recognizing
canonical element encodings `Set.range (F.encode d)` for a `PrimeOrderGroupFamily` `F`, without
requiring a full group-element decoder or round-trip inverse laws.

Any `DecodablePrimeOrderGroupFamily` (`CslibFrontier.Crypto.Computational.DiscreteLog.Decodable`)
induces a `CanonicalElemMembership` via `(F.decode d w).isSome`
(`DecodablePrimeOrderGroupFamily.toCanonicalElemMembership`).

## Main definitions

* `Cslib.Crypto.CanonicalElemMembership`: polynomial-time canonical encoding membership predicate
  for a `PrimeOrderGroupFamily`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.toCanonicalElemMembership`: canonical membership
  witness induced by a `DecodablePrimeOrderGroupFamily`.

## Main results

* `Cslib.Crypto.CanonicalElemMembership.computableInPolyTime_isElem_app`: `fun_prop` certificate
  for applying `isElem` to polynomial-time group parameters and candidate words.
-/

@[expose] public section

namespace Cslib.Crypto

open Turing.MultiTapeTM

/-- Polynomial-time membership predicate recognizing canonical encodings `Set.range (F.encode d)`
in a `PrimeOrderGroupFamily` `F`, omitting the partial-inverse `decode` field and round-trip
equations of `DecodablePrimeOrderGroupFamily` when only canonical encoding validity is needed. -/
structure CanonicalElemMembership (F : PrimeOrderGroupFamily) where
  /-- Test whether a bit string is the canonical encoding of an element of `F.Carrier d`. -/
  isElem : F.Desc → List Bool → Bool
  /-- `isElem d w = true` if and only if `w` canonically encodes some element of `F.Carrier d`. -/
  isElem_iff : ∀ d w, isElem d w = true ↔ ∃ x : F.Carrier d, w = F.encode d x
  /-- Testing canonical membership on `(d, w)` is computable in polynomial time. -/
  computableInPolyTime_isElem :
    ComputableInPolyTime (fun p : F.Desc × List Bool => isElem p.1 p.2)
      (encProd F.encDesc encBits) encBool

namespace CanonicalElemMembership

variable {F : PrimeOrderGroupFamily} (cm : CanonicalElemMembership F)

/-- Every canonical encoding `F.encode d x` satisfies `cm.isElem d`. -/
@[simp] theorem isElem_encode (d : F.Desc) (x : F.Carrier d) :
    cm.isElem d (F.encode d x) = true :=
  (cm.isElem_iff d (F.encode d x)).mpr ⟨x, rfl⟩

/-- Canonical encoding membership testing for computed group parameters and candidate words is
computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isElem_app {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {w : α → List Bool} (hd : ComputableInPolyTime d enc F.encDesc)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => cm.isElem (d a) (w a)) enc encBool :=
  (cm.computableInPolyTime_isElem.comp (hd.prod hw)).of_enc_eq fun _ => rfl

end CanonicalElemMembership

/-- Any `DecodablePrimeOrderGroupFamily` induces a `CanonicalElemMembership` predicate on its
underlying `PrimeOrderGroupFamily` via `(F.decode d w).isSome`. -/
def DecodablePrimeOrderGroupFamily.toCanonicalElemMembership
    (F : DecodablePrimeOrderGroupFamily) :
    CanonicalElemMembership F.toPrimeOrderGroupFamily where
  isElem d w := F.isElem (d, w)
  isElem_iff d w := by
    rw [F.isElem_eq_true_iff, Set.mem_range]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, hx.symm⟩, fun ⟨x, hx⟩ => ⟨x, hx.symm⟩⟩
  computableInPolyTime_isElem := F.computableInPolyTime_isElem

end Cslib.Crypto
