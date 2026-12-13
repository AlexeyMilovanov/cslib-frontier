/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch
public import CslibFrontier.Foundations.Data.ZMod.ModulusSwitch

/-!
# Asymmetric RLWE Modulus Switching

Switches an RLWE ciphertext `(mask, body) ∈ R_q × R_q` coefficientwise to `R_{q_a} × R_{q_b}` with
`ZMod.modulusSwitch` (`AsymRLWECt`, `polyModSwitch`, `asymModSwitch`) and rescales it back to `R_q`
(`asymModRescale`). The rescaled phase under a secret `s` with `‖s‖_∞ ≤ B_s` is the original phase
plus the explicit integer error `asymModSwitchPhaseError`, bounded in `ℓ_∞` by
`asymModSwitchNoiseBound q qA qB d B_s = err(q, q_b) + d * err(q, q_a) * B_s`
(`asymModSwitch_phase_error_le`). Response compression in ReInsPIRe and EpochPIR uses this
step.

## Main definitions

* `Cslib.Crypto.RLWE.AsymRLWECt`, `Cslib.Crypto.RLWE.polyModSwitch`,
  `Cslib.Crypto.RLWE.asymModSwitch`, `Cslib.Crypto.RLWE.asymModRescale`: asymmetric switching
  and rescaling.
* `Cslib.Crypto.RLWE.asymModSwitchCoordErr`, `Cslib.Crypto.RLWE.asymModSwitchNoiseBound`,
  `Cslib.Crypto.RLWE.asymModSwitchPhaseError`: coordinate rounding error, closed-form noise
  bound, and exact integer phase error.

## Main results

* `Cslib.Crypto.RLWE.asymModSwitch_phase_error_le`: phase identity and `ℓ_∞` error bound.

## References

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto

/-- Asymmetrically modulus-switched RLWE ciphertext `(mask, body) ∈ R_{q_a} × R_{q_b}`. -/
@[ext]
structure AsymRLWECt (d qA qB : ℕ) where
  /-- Mask polynomial modulus-switched to `qA`. -/
  mask : Negacyclic (ZMod qA) d
  /-- Body polynomial modulus-switched to `qB`. -/
  body : Negacyclic (ZMod qB) d

/-- Coefficientwise nearest-integer modulus switch on `Negacyclic`. -/
def polyModSwitch {d q : ℕ} (q' : ℕ) (p : Negacyclic (ZMod q) d) : Negacyclic (ZMod q') d :=
  Negacyclic.ofCoeffs fun i => ZMod.modulusSwitch q' (p.coeffs i)

/-- Coefficientwise unfolding equation for `polyModSwitch`. -/
theorem polyModSwitch_coeffs {d q : ℕ} (q' : ℕ) (p : Negacyclic (ZMod q) d) (i : Fin d) :
    (polyModSwitch q' p).coeffs i = ZMod.modulusSwitch q' (p.coeffs i) := by rfl

/-- **Asymmetric RLWE modulus switch (`asymModSwitch q_a q_b`)**. -/
def asymModSwitch {d q : ℕ} (qA qB : ℕ) (ct : Ciphertext d q) : AsymRLWECt d qA qB where
  mask := polyModSwitch qA ct.mask
  body := polyModSwitch qB ct.body

/-- Unfolding equation for `(asymModSwitch qA qB ct).mask`. -/
theorem asymModSwitch_mask {d q : ℕ} (qA qB : ℕ) (ct : Ciphertext d q) :
    (asymModSwitch qA qB ct).mask = polyModSwitch qA ct.mask := by rfl

/-- Unfolding equation for `(asymModSwitch qA qB ct).body`. -/
theorem asymModSwitch_body {d q : ℕ} (qA qB : ℕ) (ct : Ciphertext d q) :
    (asymModSwitch qA qB ct).body = polyModSwitch qB ct.body := by rfl

/-- Rescale an `AsymRLWECt d qA qB` back to `Ciphertext d q` via `ZMod.modulusSwitch q`. -/
def asymModRescale {d qA qB : ℕ} (q : ℕ) (ct : AsymRLWECt d qA qB) : Ciphertext d q where
  mask := polyModSwitch q ct.mask
  body := polyModSwitch q ct.body

/-- Unfolding equation for `(asymModRescale q ct).mask`. -/
theorem asymModRescale_mask {d qA qB : ℕ} (q : ℕ) (ct : AsymRLWECt d qA qB) :
    (asymModRescale q ct).mask = polyModSwitch q ct.mask := by rfl

/-- Unfolding equation for `(asymModRescale q ct).body`. -/
theorem asymModRescale_body {d qA qB : ℕ} (q : ℕ) (ct : AsymRLWECt d qA qB) :
    (asymModRescale q ct).body = polyModSwitch q ct.body := by rfl

/-- Per-coefficient integer rounding error bound of `ZMod q → ZMod q' → ZMod q`. -/
@[expose] def asymModSwitchCoordErr (q q' : ℕ) : ℕ :=
  if q' = q then 0 else (q + q') / (2 * q')

/-- Explicit `ℓ_∞` phase error bound `B_ms = err(q, q_b) + d * err(q, q_a) * B_s`. -/
@[expose] def asymModSwitchNoiseBound (q qA qB d B_s : ℕ) : ℕ :=
  asymModSwitchCoordErr q qB + d * asymModSwitchCoordErr q qA * B_s

@[simp] theorem asymModSwitchNoiseBound_self (q d B_s : ℕ) :
    asymModSwitchNoiseBound q q q d B_s = 0 := by
  simp [asymModSwitchNoiseBound, asymModSwitchCoordErr]

private theorem round_trip_modulusSwitch_err {q q' : ℕ} (hq : 0 < q) (hq' : 0 < q') (x : ZMod q) :
    let u : ℤ := x.valMinAbs
    let uHat : ℤ := round ((q : ℚ) / q' * (round ((q' : ℚ) / q * u) : ℤ))
    ZMod.modulusSwitch q (ZMod.modulusSwitch q' x) = (uHat : ZMod q) ∧
      |(uHat : ℚ) - (u : ℚ)| ≤ (q + q' : ℚ) / (2 * q') ∧
      |uHat - u| ≤ (asymModSwitchCoordErr q q' : ℤ) := by
  dsimp only
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  set u : ℤ := x.valMinAbs
  set u' : ℤ := round ((q' : ℚ) / q * u)
  set uHat : ℤ := round ((q : ℚ) / q' * u')
  have hrat : |(uHat : ℚ) - (u : ℚ)| ≤ (q + q' : ℚ) / (2 * q') := by
    have h1 : |(uHat : ℚ) - (q : ℚ) / q' * u'| ≤ 1 / 2 :=
      abs_sub_comm ((q : ℚ) / q' * u') (uHat : ℚ) ▸ abs_sub_round ((q : ℚ) / q' * u')
    have h2 : |(u' : ℚ) - (q' : ℚ) / q * u| ≤ 1 / 2 :=
      abs_sub_comm ((q' : ℚ) / q * u) (u' : ℚ) ▸ abs_sub_round ((q' : ℚ) / q * u)
    have hrnn : (0 : ℚ) ≤ (q : ℚ) / q' := by positivity
    calc |(uHat : ℚ) - (u : ℚ)|
        = |((uHat : ℚ) - (q : ℚ) / q' * u') + (q : ℚ) / q' * ((u' : ℚ) - (q' : ℚ) / q * u)| := by
          congr 1
          field_simp
          ring
      _ ≤ |(uHat : ℚ) - (q : ℚ) / q' * u'| + (q : ℚ) / q' * |(u' : ℚ) - (q' : ℚ) / q * u| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hrnn])
      _ ≤ 1 / 2 + (q : ℚ) / q' * (1 / 2) := add_le_add h1 (mul_le_mul_of_nonneg_left h2 hrnn)
      _ = (q + q' : ℚ) / (2 * q') := by
          field_simp
          ring
  refine ⟨ZMod.modulusSwitch_intCast hq'.ne' u', hrat, ?_⟩
  unfold asymModSwitchCoordErr
  split_ifs with heq
  · have hu' : u' = u := by
      dsimp [u']
      rw [heq, div_self hq0, one_mul, round_intCast]
    have huH : uHat = u := by
      dsimp [uHat]
      rw [heq, div_self hq0, one_mul, hu', round_intCast]
    simp [huH]
  · have hnat : ((uHat - u).natAbs : ℚ) ≤ ((q + q' : ℕ) : ℚ) / ((2 * q' : ℕ) : ℚ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hrat
    have hmul : (uHat - u).natAbs * (2 * q') ≤ q + q' := by
      exact_mod_cast (le_div_iff₀ (show (0 : ℚ) < ((2 * q' : ℕ) : ℚ) by positivity)).mp hnat
    simpa only [Int.natCast_natAbs] using
      Int.ofNat_le.mpr ((Nat.le_div_iff_mul_le (by omega)).mpr hmul)

/-- Exact integer phase-error polynomial `e_ms` from asymmetric `(qA, qB)` switch + rescale. -/
@[expose] def asymModSwitchPhaseError {d q : ℕ} (qA qB : ℕ)
    (s_int : Negacyclic ℤ d) (ct : Ciphertext d q) : Negacyclic ℤ d :=
  let δ (q' : ℕ) (p : Negacyclic (ZMod q) d) : Negacyclic ℤ d := Negacyclic.ofCoeffs fun i =>
    round ((q : ℚ) / q' * (round ((q' : ℚ) / q * (p.coeffs i).valMinAbs) : ℤ)) -
      (p.coeffs i).valMinAbs
  δ qB ct.body - δ qA ct.mask * s_int

/-- Asymmetric `(qA, qB)` modulus-switch phase identity and `ℓ_∞` rounding error bound:
gives `asymModSwitchNoiseBound = err(q, qB) + d * err(q, qA) * B_s`. -/
theorem asymModSwitch_phase_error_le {d q qA qB B_s : ℕ}
    (hq : 0 < q) (hqa : 0 < qA) (hqb : 0 < qB)
    (s_int : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ B_s) (ct : Ciphertext d q) :
    let e_ms := asymModSwitchPhaseError qA qB s_int ct
    (asymModRescale q (asymModSwitch qA qB ct)).phase (castPoly (q := q) s_int) =
      ct.phase (castPoly (q := q) s_int) + castPoly e_ms ∧
    (∀ i : Fin d, |e_ms.coeffs i| ≤ asymModSwitchNoiseBound q qA qB d B_s) := by
  dsimp only
  let δ (q' : ℕ) (p : Negacyclic (ZMod q) d) : Negacyclic ℤ d := Negacyclic.ofCoeffs fun i =>
    round ((q : ℚ) / q' * (round ((q' : ℚ) / q * (p.coeffs i).valMinAbs) : ℤ)) -
      (p.coeffs i).valMinAbs
  have hpoly (q' : ℕ) (hq' : 0 < q') (p : Negacyclic (ZMod q) d) :
      polyModSwitch q (polyModSwitch q' p) = p + castPoly (δ q' p) := by
    ext i
    simp only [polyModSwitch, Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_add,
      Pi.add_apply, coeffs_mapPoly, Int.coe_castRingHom, δ]
    rw [Int.cast_sub, ZMod.coe_valMinAbs, add_sub_cancel]
    exact (round_trip_modulusSwitch_err hq hq' (p.coeffs i)).1
  have hδ_int (q' : ℕ) (hq' : 0 < q') (p : Negacyclic (ZMod q) d) (i) :
      |(δ q' p).coeffs i| ≤ (asymModSwitchCoordErr q q' : ℤ) := by
    obtain ⟨_, _, hint⟩ := round_trip_modulusSwitch_err hq hq' (p.coeffs i)
    exact hint
  refine ⟨?_, fun i => ?_⟩
  · simp only [Ciphertext.phase, asymModRescale, asymModSwitch]
    rw [hpoly qA hqa ct.mask, hpoly qB hqb ct.body]
    change ct.body + castPoly (δ qB ct.body) -
        (ct.mask + castPoly (δ qA ct.mask)) * castPoly s_int =
      ct.body - ct.mask * castPoly s_int + castPoly (δ qB ct.body - δ qA ct.mask * s_int)
    rw [map_sub, map_mul]
    ring
  · change |(δ qB ct.body - δ qA ct.mask * s_int).coeffs i| ≤ _
    rw [Negacyclic.coeffs_sub, Pi.sub_apply, Negacyclic.coeffs_mul]
    simpa only [asymModSwitchNoiseBound, Nat.cast_add, Nat.cast_mul] using (abs_sub _ _).trans
      (add_le_add (hδ_int qB hqb ct.body i) (abs_negacyclicMul_le (hδ_int qA hqa ct.mask) hs i))

end Cslib.Crypto.RLWE
