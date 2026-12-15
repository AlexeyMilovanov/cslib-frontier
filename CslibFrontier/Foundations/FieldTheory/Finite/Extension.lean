/-
Copyright (c) 2026 Samuel Schlesinger, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Finite extensions of finite fields

Provides `Cslib.exists_finField_extension`, constructing for any finite field `F` and positive
degree `e` a finite extension `E / F` with `Fintype.card E = Fintype.card F ^ e` via `GaloisField`.

## Main results

* `Cslib.exists_finField_extension`: existence of a degree-`e` finite extension `E / F` with
  `Fintype.card E = Fintype.card F ^ e` for every `e > 0`.
-/

public section

namespace Cslib

/-- Every finite field `F` admits a finite extension `E / F` of cardinality `|F| ^ e` (`e > 0`)
constructed via `GaloisField`. -/
theorem exists_finField_extension (F : Type*) [Field F] [Fintype F] {e : ℕ} (he : 0 < e) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E),
      Fintype.card E = Fintype.card F ^ e := by
  obtain ⟨p, hp⟩ := CharP.exists F
  have : CharP F p := hp
  obtain ⟨n, hprime, hcardF⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hprime⟩
  let : Algebra (ZMod p) F := ZMod.algebra F p
  let E : Type := GaloisField p (n.val * e)
  have : Fintype E := Fintype.ofFinite E
  have hnm_ne : n.val * e ≠ 0 := Nat.mul_ne_zero n.ne_zero he.ne'
  have hrankF : Module.finrank (ZMod p) F = n.val := by
    have hpow := FiniteField.pow_finrank_eq_card p F
    rw [hcardF] at hpow
    exact Nat.pow_right_injective hprime.one_lt hpow
  have hrankE : Module.finrank (ZMod p) E = n.val * e := GaloisField.finrank p hnm_ne
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := F) (L := E)
    ⟨e, by rw [hrankF, hrankE]⟩
  let : Algebra F E := φ.toRingHom.toAlgebra
  refine ⟨E, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [Fintype.card_eq_nat_card, GaloisField.card p (n.val * e) hnm_ne, pow_mul, hcardF]

end Cslib
