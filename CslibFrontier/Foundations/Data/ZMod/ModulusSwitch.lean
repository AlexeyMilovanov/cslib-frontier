/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Rat.Floor

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Nearest-integer modulus switching

Scale the canonical centered integer representative by the rational ratio of target to source
modulus, round to the nearest integer, and reduce modulo the target. Half-integer ties round
toward positive infinity, as in Mathlib's `round`.

## Main definitions

* `ZMod.modulusSwitch`: the canonical coefficient conversion.
* `ZMod.modulusSwitchResidue`: its integer-only implementation on a signed representative.

## Main results

* `ZMod.modulusSwitch_intCast`: for nonzero source modulus, any integer representative gives
  the same converted residue, including negative representatives and half-integer ties.
* `ZMod.modulusSwitchResidue_eq_val`: integer division realizes the canonical conversion.
* `ZMod.modulusSwitch_scale_add_eq`: switching `⌊Q / q⌋ * M + e` from modulus `Q` to `q`
  recovers `M` modulo `q` whenever `2 * (q * B_e + (Q % q) * B_M) < Q`, for `|M| ≤ B_M` and
  `|e| ≤ B_e`.
* `ZMod.modulusSwitch_halfStep_eq_one`, `ZMod.modulusSwitch_halfStep_ne_zero`: exact half-step
  `B ↦ 1 ≠ 0` rounding at the `Q = 2 * p * B` threshold (`1 < p`, `0 < B`).

This is a numerical conversion, not a ring homomorphism. The intended source and target moduli
are positive; the definition is total, and representative independence is stated for nonzero
source modulus.
No statement about plaintext preservation, hardness, or computational complexity is made.
-/

public section

namespace ZMod

/-- Nearest-integer scaling from modulus `q` to modulus `p`, using the canonical centered lift.
The rational division is total; representative independence is stated for nonzero source modulus. -/
@[expose] def modulusSwitch (p : ℕ) {q : ℕ} (x : ZMod q) : ZMod p :=
  (round ((p : ℚ) / q * x.valMinAbs) : ℤ)

/-- Rounding after scaling gives the same residue from every integer representative. -/
theorem modulusSwitch_intCast {q p : ℕ} (hq : q ≠ 0) (x : ℤ) :
    modulusSwitch p (x : ZMod q) = (round ((p : ℚ) / q * x) : ℤ) := by
  obtain ⟨k, hk⟩ := (intCast_eq_intCast_iff_dvd_sub _ _ q).mp
    (coe_valMinAbs (x : ZMod q))
  have hx : x = (x : ZMod q).valMinAbs + q * k := by omega
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hs : (p : ℚ) / q * x =
      (p : ℚ) / q * (x : ZMod q).valMinAbs + ((p : ℤ) * k : ℤ) := by
    conv_lhs => rw [hx]
    push_cast
    field_simp
  rw [hs, round_add_intCast]
  simp [modulusSwitch]

/-- Integer-only implementation of scaled nearest-integer rounding followed by reduction.
Both moduli and the signed representative are runtime arithmetic inputs. At zero source or
target modulus the formula is still total, using Lean's division and remainder conventions. -/
@[expose] def modulusSwitchResidue (q p : ℕ) (x : ℤ) : ℕ :=
  (((2 * (p : ℤ) * x + q) / (2 * (q : ℤ))) % (p : ℤ)).toNat

/-- For positive source modulus, Euclidean integer division implements nearest rounding,
including negative half-integer ties towards positive infinity. -/
theorem round_scale_eq_div {q : ℕ} (hq : 0 < q) (p : ℕ) (x : ℤ) :
    round ((p : ℚ) / q * x) = (2 * (p : ℤ) * x + q) / (2 * (q : ℤ)) := by
  rw [round_eq]
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have h : (p : ℚ) / q * x + 1 / 2 =
      ((2 * (p : ℤ) * x + q : ℤ) : ℚ) / ((2 * q : ℕ) : ℚ) := by
    push_cast
    field_simp
  rw [h, Rat.floor_intCast_div_natCast]
  norm_cast

/-- The integer-only implementation returns exactly the existing switch's canonical residue. -/
theorem modulusSwitchResidue_eq_val {q p : ℕ} (hq : 0 < q) (hp : 0 < p) (x : ℤ) :
    modulusSwitchResidue q p x = (modulusSwitch p (x : ZMod q)).val := by
  let : NeZero p := ⟨hp.ne'⟩
  rw [modulusSwitch_intCast hq.ne', round_scale_eq_div hq]
  exact (congrArg Int.toNat (val_intCast ((2 * (p : ℤ) * x + q) / (2 * (q : ℤ))))).symm

/-- **Scaled-message recovery**: for an integer message `M` with `|M| ≤ B_M` and noise `e` with
`|e| ≤ B_e`, if `2 * (q * B_e + (Q % q) * B_M) < Q` then switching `⌊Q / q⌋ * M + e` from
modulus `Q` to modulus `q` recovers `M` modulo `q`. The scaling truncation `Q % q` enters the
bound through `B_M`, so `M` need not be a canonical residue. -/
theorem modulusSwitch_scale_add_eq {Q q B_M B_e : ℕ} {M e : ℤ}
    (hM : |M| ≤ B_M) (he : |e| ≤ B_e) (hnoise : 2 * (q * B_e + (Q % q) * B_M) < Q) :
    modulusSwitch q ((((Q / q : ℕ) : ℤ) * M + e : ℤ) : ZMod Q) = (M : ZMod q) := by
  have hQ_pos : 0 < Q := by omega
  have hQ : (0 : ℚ) < (Q : ℚ) := Nat.cast_pos.mpr hQ_pos
  have hQq : (q : ℚ) * ((Q / q : ℕ) : ℚ) + ((Q % q : ℕ) : ℚ) = (Q : ℚ) := by
    exact_mod_cast Nat.div_add_mod Q q
  rw [modulusSwitch_intCast hQ_pos.ne']
  have herr_int : 2 * |(q : ℤ) * e - ((Q % q : ℕ) : ℤ) * M| < (Q : ℤ) := by
    have htri := abs_sub ((q : ℤ) * e) (((Q % q : ℕ) : ℤ) * M)
    rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg q),
      abs_of_nonneg (Int.natCast_nonneg _)] at htri
    have h1 := mul_le_mul_of_nonneg_left he (Int.natCast_nonneg q)
    have h2 := mul_le_mul_of_nonneg_left hM (Int.natCast_nonneg (Q % q))
    have hnoise' : 2 * ((q : ℤ) * B_e + ((Q % q : ℕ) : ℤ) * B_M) < (Q : ℤ) := by
      exact_mod_cast hnoise
    linarith
  have herr_q : 2 * |((q : ℤ) * e - ((Q % q : ℕ) : ℤ) * M : ℚ)| < (Q : ℚ) := by
    exact_mod_cast herr_int
  have hsplit : (q : ℚ) / (Q : ℚ) * ((((Q / q : ℕ) : ℤ) * M + e : ℤ) : ℚ) =
      (M : ℚ) + ((q : ℤ) * e - ((Q % q : ℕ) : ℤ) * M : ℚ) / (Q : ℚ) := by
    field_simp [hQ.ne']
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    linear_combination (M : ℚ) * hQq
  have habs := abs_lt.mp (show
      |((q : ℤ) * e - ((Q % q : ℕ) : ℤ) * M : ℚ)| < (Q : ℚ) / 2 by linarith)
  have hround : round ((q : ℚ) / (Q : ℚ) * ((((Q / q : ℕ) : ℤ) * M + e : ℤ) : ℚ)) = M := by
    rw [hsplit, round_eq_iff, Set.mem_Ico]
    constructor
    · have : -((1 : ℚ) / 2) ≤ ((q : ℤ) * e - ((Q % q : ℕ) : ℤ) * M : ℚ) / (Q : ℚ) := by
        rw [le_div_iff₀ hQ]
        linarith [habs.1]
      linarith
    · have : ((q : ℤ) * e - ((Q % q : ℕ) : ℤ) * M : ℚ) / (Q : ℚ) < (1 : ℚ) / 2 := by
        rw [div_lt_iff₀ hQ]
        linarith [habs.2]
      linarith
  rw [hround]

/-- Exact half-step boundary of `ZMod.modulusSwitch`: at `Q = 2 * p * B` (`0 < p`, `0 < B`),
the canonical half-step residue `B` rounds to `1 : ZMod p`. -/
theorem modulusSwitch_halfStep_eq_one {p B : ℕ} (hp : 0 < p) (hB : 0 < B) :
    ZMod.modulusSwitch p ((B : ℤ) : ZMod (2 * p * B)) = 1 := by
  let q := 2 * p * B
  have hq_pos : 0 < q := by positivity
  rw [modulusSwitch_intCast hq_pos.ne', round_scale_eq_div hq_pos]
  have hnum : 2 * (p : ℤ) * B + q = 2 * q := by dsimp only [q]; push_cast; ring
  rw [hnum, Int.ediv_self (by positivity)]
  simp

/-- Exact boundary sharpness of the strict inequality `2 * p * B + 2 * (p - 1) * (q % p) < q`:
at `q = 2 * p * B` (`q % p = 0`), a zero-plaintext noise sample of magnitude `B` rounds to
`1 ≠ 0` under `ZMod.modulusSwitch p`. -/
theorem modulusSwitch_halfStep_ne_zero {p B : ℕ} (hp : 1 < p) (hB : 0 < B) :
    ZMod.modulusSwitch p ((B : ℤ) : ZMod (2 * p * B)) ≠ 0 := by
  have : NeZero p := ⟨by omega⟩
  rw [modulusSwitch_halfStep_eq_one (by omega) hB]
  simp [ZMod.one_eq_zero_iff, hp.ne']

end ZMod
