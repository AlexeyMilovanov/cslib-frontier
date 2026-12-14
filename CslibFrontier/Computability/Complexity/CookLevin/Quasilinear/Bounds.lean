/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Decode

/-!
# The variables of the quasilinear formula are below the fresh ones

The constants, the bits of the records, the arrays and the flags of the sorting networks of
`Cslib.Complexity.CookLevin.Quasilinear.Layout` are numbered below `Layout.AUX`, the first fresh
variable of the gadgets, as long as their parameters are in range.

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.Layout.vRec_lt_AUX`, `Layout.vFlag_lt_AUX`,
  `Layout.arrAt_lt_AUX`.
-/

public section

namespace Cslib.Complexity.CookLevin.Quasilinear

namespace Layout

variable (Λ : Layout)


/-- The bits of the records are below the fresh variables. -/
theorem vRec_lt_AUX {t f : ℕ} (ht : t < Λ.N) (hf : f < Λ.RB) : Λ.vRec t f < Λ.AUX := by
  have : t * Λ.RB + f < Λ.N * Λ.RB := Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt ht hf
  grind [vRec, inner]

scoped grind_pattern vRec_lt_AUX => Λ.vRec t f

/-- The arrays of the sorting networks are below the fresh variables. -/
private theorem vArr_lt_AUX {j ℓ w b : ℕ} (hj : j < Λ.k) (hℓ : ℓ < Λ.L) (hw : w < Λ.N)
    (hb : b < Λ.P) :
    Λ.vArr j ℓ w b < Λ.AUX := by
  have h1 : ((j * Λ.L + ℓ) * Λ.N + w) * Λ.P + b < Λ.k * Λ.L * Λ.N * Λ.P :=
    Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt
      (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt
        (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hj hℓ) hw) hb
  have h2 : Λ.k * Λ.L * Λ.N * Λ.P ≤ (Λ.k * Λ.L + 1) * Λ.N * (Λ.P + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
  grind [vArr, inner]

/-- The flags of the sorting networks are below the fresh variables. -/
theorem vFlag_lt_AUX {j ℓ w : ℕ} (hj : j < Λ.k) (hℓ : ℓ < Λ.L) (hw : w < Λ.N) :
    Λ.vFlag j ℓ w < Λ.AUX := by
  have h1 : (j * Λ.L + ℓ) * Λ.N + w < Λ.k * Λ.L * Λ.N :=
    Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt
      (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hj hℓ) hw
  have h2 : Λ.k * Λ.L * Λ.N ≤ (Λ.k * Λ.L + 1) * Λ.N * (Λ.P + 1) :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  grind [vFlag, inner]

scoped grind_pattern vFlag_lt_AUX => Λ.vFlag j ℓ w

/-- The payloads before the first layer are below the fresh variables. -/
private theorem pay0_lt_AUX {j t b : ℕ} (hj : j < Λ.k) (ht : t < Λ.N) (hb : b < Λ.P) :
    Λ.pay0 j t b < Λ.AUX := by
  grind [pay0]

/-- The arrays after `ℓ ≤ L` layers are below the fresh variables. -/
theorem arrAt_lt_AUX {j ℓ w b : ℕ} (hj : j < Λ.k) (hℓ : ℓ ≤ Λ.L) (hw : w < Λ.N)
    (hb : b < Λ.P) : Λ.arrAt j ℓ w b < Λ.AUX := by
  cases ℓ with
  | zero => simpa using Λ.pay0_lt_AUX hj hw hb
  | succ ℓ => simpa using Λ.vArr_lt_AUX hj hℓ hw hb

scoped grind_pattern arrAt_lt_AUX => Λ.arrAt j ℓ w b

end Layout

end Cslib.Complexity.CookLevin.Quasilinear
