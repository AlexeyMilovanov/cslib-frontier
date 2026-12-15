/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Basic

/-!
# Little-endian natural-number encoding for fixed-length byte strings

This module complements `Cslib.Crypto.natToFixedBytesBE` with little-endian encoding and decoding
between `ℕ` and `Cslib.Crypto.FixedBytes k`. Round-trip, range, and injectivity properties are
derived directly from Mathlib's `finFunctionFinEquiv` at base `2 ^ 8`.

## Main definitions

* `Cslib.Crypto.natToFixedBytesLE`: encode the low `8 * k` bits of a natural number as `k`
  little-endian bytes.
* `Cslib.Crypto.fixedBytesToNatLE`: decode a `k`-byte little-endian string into `[0, 2 ^ (8 * k))`.

## Main results

* `Cslib.Crypto.fixedBytesToNatLE_natToFixedBytesLE`: decoding inverts `natToFixedBytesLE k` below
  `2 ^ (8 * k)`.
* `Cslib.Crypto.natToFixedBytesLE_fixedBytesToNatLE`: encoding inverts `fixedBytesToNatLE`.
* `Cslib.Crypto.fixedBytesToNatLE_lt`: `fixedBytesToNatLE b < 2 ^ (8 * k)`.
* `Cslib.Crypto.natToFixedBytesLE_injOn`: `natToFixedBytesLE k` is injective on
  `Set.Iio (2 ^ (8 * k))`.
-/

public section

namespace Cslib.Crypto

/-- Encode a natural number as `k` little-endian bytes, retaining `n % 2 ^ (8 * k)`. -/
@[expose] def natToFixedBytesLE (k n : ℕ) : FixedBytes k :=
  fun i => ⟨(n / 2 ^ (8 * i.val)) % 2 ^ 8, Nat.mod_lt _ (by decide)⟩

/-- Decode a `k`-byte little-endian string as a natural number in `[0, 2 ^ (8 * k))`. -/
@[expose] def fixedBytesToNatLE {k : ℕ} (b : FixedBytes k) : ℕ :=
  ∑ i : Fin k, (b i).val * 2 ^ (8 * i.val)

private theorem fixedBytesToNatLE_eq_finFunctionFinEquiv {k : ℕ} (b : FixedBytes k) :
    fixedBytesToNatLE b = (finFunctionFinEquiv b : ℕ) := by
  simp only [fixedBytesToNatLE, finFunctionFinEquiv_apply, pow_mul]

private theorem finFunctionFinEquiv_symm_eq_natToFixedBytesLE {k n : ℕ}
    (hn : n < (2 ^ 8) ^ k) :
    finFunctionFinEquiv.symm (⟨n, hn⟩ : Fin ((2 ^ 8) ^ k)) = natToFixedBytesLE k n := by
  ext i
  simpa only [natToFixedBytesLE, pow_mul] using
    finFunctionFinEquiv_symm_apply_val (⟨n, hn⟩ : Fin ((2 ^ 8) ^ k)) i

/-- `fixedBytesToNatLE` is a left inverse of `natToFixedBytesLE k` below `2 ^ (8 * k)`. -/
theorem fixedBytesToNatLE_natToFixedBytesLE {k n : ℕ} (hn : n < 2 ^ (8 * k)) :
    fixedBytesToNatLE (natToFixedBytesLE k n) = n := by
  have hn' : n < (2 ^ 8) ^ k := by rwa [← pow_mul]
  rw [← finFunctionFinEquiv_symm_eq_natToFixedBytesLE hn', fixedBytesToNatLE_eq_finFunctionFinEquiv,
    Equiv.apply_symm_apply]

/-- `natToFixedBytesLE k` is a left inverse of `fixedBytesToNatLE`. -/
@[simp, scoped grind =] theorem natToFixedBytesLE_fixedBytesToNatLE {k : ℕ} (b : FixedBytes k) :
    natToFixedBytesLE k (fixedBytesToNatLE b) = b := by
  rw [fixedBytesToNatLE_eq_finFunctionFinEquiv,
    ← finFunctionFinEquiv_symm_eq_natToFixedBytesLE (finFunctionFinEquiv b).isLt]
  exact finFunctionFinEquiv.symm_apply_apply b

/-- `fixedBytesToNatLE` always lies strictly below `2 ^ (8 * k)`. -/
theorem fixedBytesToNatLE_lt {k : ℕ} (b : FixedBytes k) :
    fixedBytesToNatLE b < 2 ^ (8 * k) := by
  rw [fixedBytesToNatLE_eq_finFunctionFinEquiv, pow_mul]
  exact (finFunctionFinEquiv b).isLt

/-- `natToFixedBytesLE k` is injective on `Set.Iio (2 ^ (8 * k))` (in particular on `u16` for
`k = 2` and `u64` for `k = 8`). -/
theorem natToFixedBytesLE_injOn (k : ℕ) :
    Set.InjOn (natToFixedBytesLE k) (Set.Iio (2 ^ (8 * k))) := fun _ hx _ hy hxy => by
  rw [← fixedBytesToNatLE_natToFixedBytesLE hx, ← fixedBytesToNatLE_natToFixedBytesLE hy, hxy]

private example :
    natToFixedBytesLE 2 0x1234 ⟨0, by decide⟩ = 0x34 ∧
    natToFixedBytesLE 2 0x1234 ⟨1, by decide⟩ = 0x12 ∧
    fixedBytesToNatLE (natToFixedBytesLE 2 0x1234) = 0x1234 ∧
    natToFixedBytesLE 2 (2 ^ 16) = natToFixedBytesLE 2 0 := by
  decide

end Cslib.Crypto
