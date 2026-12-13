/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-time signed modular exponentiation

Total signed modular exponentiation `zpowMod N x z` computes `x ^ z mod N` on binary naturals `N`,
`x` and a sign-magnitude binary integer `z`, using `BinaryGcd.modInv x N` when `z < 0` and
delegating to `powMod` (returning `1` at the degenerate modulus `N = 0` so the algorithm is
polynomial-time on every input).

## Main definitions

* `Turing.MultiTapeTM.zpowMod`: total signed modular exponentiation modulo `N`.

## Main results

* `Turing.MultiTapeTM.zpowMod_lt`: for `0 < N`, `zpowMod N x z < N`.
* `Turing.MultiTapeTM.coprime_zpowMod`: signed modular powers preserve coprimality with `N`.
* `Turing.MultiTapeTM.natCast_zpowMod`: for `Nat.Coprime x N`, `zpowMod N x z` casts to
  `(ZMod.unitOfCoprime x hx) ^ z` in `ZMod N`.
* `Turing.MultiTapeTM.zpowMod_unit`: on a unit `x : (ZMod N)ˣ` (`NeZero N`),
  `zpowMod N (x : ZMod N).val z = ((x ^ z : (ZMod N)ˣ) : ZMod N).val`.
* `Turing.MultiTapeTM.computableInPolyTime_zpowMod`: uniform polynomial-time certificate for
  `zpowMod` over `encNat` and `encIntBin`.
-/

public section

namespace Turing.MultiTapeTM

/-- Signed modular exponentiation `x ^ z mod N`: uses `BinaryGcd.modInv x N` when `z < 0`, and
returns `1` at the degenerate modulus `N = 0`. -/
@[expose] def zpowMod (N x : ℕ) (z : ℤ) : ℕ :=
  powMod N (if z < 0 then BinaryGcd.modInv x N else x) z.natAbs

/-- For `0 < N`, `zpowMod N x z < N`. -/
theorem zpowMod_lt {N : ℕ} (hN : 0 < N) (x : ℕ) (z : ℤ) : zpowMod N x z < N := by
  rw [zpowMod, powMod_of_ne_zero hN.ne']
  exact Nat.mod_lt _ hN

/-- A signed modular power of a unit modulo `N` is a unit modulo `N`. -/
theorem coprime_zpowMod {N x : ℕ} (hx : Nat.Coprime x N) (z : ℤ) :
    Nat.Coprime (zpowMod N x z) N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [zpowMod, powMod]
  · unfold zpowMod
    split_ifs
    · exact coprime_powMod
        (Nat.coprime_of_mul_modEq_one x
          (by rw [mul_comm]; exact BinaryGcd.mul_modInv_modEq_one hN hx))
        _
    · exact coprime_powMod hx _

/-- For `Nat.Coprime x N`, `zpowMod N x z` casts to `(ZMod.unitOfCoprime x hx) ^ z` in `ZMod N`. -/
theorem natCast_zpowMod {N x : ℕ} (hx : Nat.Coprime x N) (z : ℤ) :
    ((zpowMod N x z : ℕ) : ZMod N) = ((ZMod.unitOfCoprime x hx ^ z : (ZMod N)ˣ) : ZMod N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hx1 : x = 1 := (Nat.coprime_zero_right x).mp hx
    subst hx1
    have hu1 : ZMod.unitOfCoprime 1 hx = (1 : (ZMod 0)ˣ) :=
      Units.ext (by simp [ZMod.coe_unitOfCoprime])
    simp [zpowMod, powMod, hu1]
  · rw [zpowMod, natCast_powMod hN.ne']
    split_ifs with hz
    · have hinv : ((ZMod.unitOfCoprime x hx)⁻¹ : (ZMod N)ˣ) = (BinaryGcd.modInv x N : ZMod N) :=
        Units.inv_eq_of_mul_eq_one_right (by
          rw [ZMod.coe_unitOfCoprime, ← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
          exact BinaryGcd.mul_modInv_modEq_one hN hx)
      have hzn : z = -(z.natAbs : ℤ) := by omega
      conv_rhs => rw [hzn, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, hinv]
    · have hzn : z = (z.natAbs : ℤ) := by omega
      conv_rhs => rw [hzn, zpow_natCast, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]

/-- On a unit `x : (ZMod N)ˣ` (`NeZero N`), `zpowMod N (x : ZMod N).val z` computes
`((x ^ z : (ZMod N)ˣ) : ZMod N).val`. -/
theorem zpowMod_unit {N : ℕ} [NeZero N] (x : (ZMod N)ˣ) (z : ℤ) :
    zpowMod N (x : ZMod N).val z = ((x ^ z : (ZMod N)ˣ) : ZMod N).val := by
  have hunit : ZMod.unitOfCoprime (x : ZMod N).val (ZMod.val_coe_unit_coprime x) = x := by
    ext
    simp [ZMod.coe_unitOfCoprime]
  rw [← Nat.mod_eq_of_lt (zpowMod_lt (NeZero.pos N) _ z), ← ZMod.val_natCast,
    natCast_zpowMod (ZMod.val_coe_unit_coprime x), hunit]

attribute [local fun_prop] computableInPolyTime_powMod ComputableInPolyTime.binary_modInv'

/-- Signed modular exponentiation `zpowMod` is computable in polynomial time. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_zpowMod {α : Type} {input : α ↪ List Bool}
    {N x : α → ℕ} {z : α → ℤ}
    (hN : ComputableInPolyTime N input encNat)
    (hx : ComputableInPolyTime x input encNat)
    (hz : ComputableInPolyTime z input encIntBin) :
    ComputableInPolyTime (fun a => zpowMod (N a) (x a) (z a)) input encNat := by
  realize_ppt [zpowMod]

end Turing.MultiTapeTM
