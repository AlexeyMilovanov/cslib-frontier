/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshStep

/-!
# Admitted raw refresh words

A physical selection supplies one natural number for each region and labeled port arc.
The rectangle test and rational energy test characterize exactly the images of the finite
refresh indices, so reindexing by the accepted words preserves every summand's multiplicity.

## Main definitions

* `LegalRaw` checks the payload bound and the refresh energy inequality at one block.
* `admittedRawEquiv` identifies admitted finite payloads with legal arrays of natural numbers.
* `RawIndex.ofAdmitted` transports an enumeration of joint payloads to a `RawIndex`.

## Main results

* `RawIndex.legal_iff_existsUnique` characterizes acceptance by a unique index.
-/

public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan

open Finset PartyTensor RotationMap

variable {X K : Type*} {D : Type} {n B s d₀ C : ℕ} {rate : ℚ} [Fintype D]
  {G : RotationMap (Fin n) D} (P : BundlePlan X n)

/-- The two tests on the numeric refresh payload at one region. -/
@[expose] def LegalRaw (old : RefreshTie (Fin n) → ℕ) (d₀ : ℕ) (rate : ℚ) (C u s bound : ℕ)
    (raw : Fin n × D → ℕ) : Prop :=
  (∀ e, raw e ≤ u * bound) ∧ admitsRefresh d₀ rate C old (fun e => u * s + raw e)

/-- Erasing the bounds from the finite indices loses no accepted encodings. -/
@[expose] def admittedRawEquiv (old : RefreshTie (Fin n) → ℕ) (d₀ : ℕ) (rate : ℚ)
    (C u s bound : ℕ) :
    Admitted (D := D) old d₀ rate C u s bound ≃
      {raw : Fin n × D → ℕ // LegalRaw old d₀ rate C u s bound raw} where
  toFun t := ⟨fun e => (t.val e).val, fun e => Nat.le_of_lt_succ (t.val e).isLt, t.property⟩
  invFun r := ⟨fun e => ⟨r.val e, Nat.lt_succ_of_le (r.property.1 e)⟩, r.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (S : (z : RefreshTie (Fin n) → Fin (B + 1)) →
  RefreshTable G (fun a => s * (z a).val) K)

/-- A single enumeration of exactly the legal region arrays for the given incoming widths. -/
structure RawIndex (d₀ : ℕ) (rate : ℚ) (C : ℕ) (I : Type*) where
  /-- Grid direction chosen at each block. -/
  direction : X → RefreshTie (Fin n) → Fin (B + 1)
  /-- The direction is determined by the old widths. -/
  direction_eq (x a) : (direction x a).val = WireEnergyGrid.direction (P.blockWidth x a)
    (univ.sup (P.blockWidth x)) B s
  /-- Each index occurs exactly once among the legal arrays. -/
  rows : I ≃ ((x : X) → {raw : Fin n × D → ℕ //
    LegalRaw (P.blockWidth x) d₀ rate C (WireEnergyGrid.copies (univ.sup (P.blockWidth x)) B s)
      s (S (direction x)).bound raw})

/-- Convert an enumeration of admitted payloads into the corresponding raw word index. -/
@[expose] def RawIndex.ofAdmitted {I : Type*}
    (z : X → RefreshTie (Fin n) → Fin (B + 1))
    (hz : ∀ x a, (z x a).val = WireEnergyGrid.direction (P.blockWidth x a)
      (univ.sup (P.blockWidth x)) B s)
    (index : I ≃ ((x : X) → Admitted (D := D) (P.blockWidth x) d₀ rate C
      (WireEnergyGrid.copies (univ.sup (P.blockWidth x)) B s) s (S (z x)).bound)) :
    P.RawIndex S d₀ rate C I :=
  ⟨z, hz, index.trans (Equiv.piCongrRight fun _ => admittedRawEquiv ..)⟩

variable {P S}

/-- Legal arrays are exactly the arrays represented by a unique row. -/
theorem RawIndex.legal_iff_existsUnique {I : Type*} (idx : P.RawIndex S d₀ rate C I)
    (raw : X → Fin n × D → ℕ) :
    (∀ x, LegalRaw (P.blockWidth x) d₀ rate C
      (WireEnergyGrid.copies (univ.sup (P.blockWidth x)) B s) s (S (idx.direction x)).bound
      (raw x)) ↔ ∃! i, ∀ x, (idx.rows i x).val = raw x := by
  constructor
  · intro h
    let rows := fun x => (⟨raw x, h x⟩ : {r // LegalRaw _ _ _ _ _ _ _ r})
    refine ⟨idx.rows.symm rows, fun x => ?_, fun i hi => idx.rows.eq_symm_apply.mpr ?_⟩
    · rw [idx.rows.apply_symm_apply]
    · exact funext fun x => Subtype.ext (hi x)
  · rintro ⟨i, hi, -⟩ x
    rw [← hi x]
    exact (idx.rows i x).property

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan
