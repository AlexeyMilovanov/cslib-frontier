/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Fourier/ZMod.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Fourier.ZMod
import CslibFrontier.Foundations.Analysis.Fourier.ZModMultiples

/-!
# The discrete Fourier transform of a periodic function on `ZMod N`

For `d ∣ N`, a function `Φ : ZMod N → ℂ` is invariant under translation by `N / d` exactly when
its discrete Fourier transform `𝓕 Φ` (Mathlib's `ZMod.dft`) vanishes at every frequency `k` whose
representative `k.val` is not a multiple of `d`. In signal terms: a window of `N` samples that
holds `d` whole periods of a sequence of period `N / d` has nonzero bins only at the multiples of
`d`; at the sampling rate `f_s` these are the frequencies `f_s · j / (N / d)`, the multiples of
the inverse period.

## Main results

* `ZMod.add_eq_iff_dft_eq_zero`: `Φ (j + N / d) = Φ j` for every `j` iff `𝓕 Φ k = 0` whenever
  `¬ d ∣ k.val`.
* `ZMod.dft_window_eq_zero`: for a sequence `z : ℕ → ℂ` with period `P` and a window of
  `N = L · P` samples, `𝓕 (fun j ↦ z j.val) k = 0` whenever `¬ L ∣ k.val`.
-/

public section

namespace ZMod

open Finset

variable {N : ℕ} [NeZero N]

/-- Translating the input by `a` multiplies the transform at `k` by `stdAddChar (a * k)`. -/
private theorem dft_comp_add (Φ : ZMod N → ℂ) (a k : ZMod N) :
    𝓕 (fun j ↦ Φ (j + a)) k = stdAddChar (a * k) * 𝓕 Φ k := by
  rw [dft_apply, dft_apply, mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun j ↦ ?_
  simp only [Equiv.coe_addRight, smul_eq_mul]
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  ring

/-- For `d ∣ N`, the character `j ↦ stdAddChar ((N / d) * j)` is trivial at `k` iff `d ∣ k.val`
(`ZMod.stdAddChar_natCast_mul_eq_one_iff` for the divisor `N / d`). -/
private theorem stdAddChar_mul_eq_one_iff {d : ℕ} (hd : d ∣ N) (k : ZMod N) :
    stdAddChar (((N / d : ℕ) : ZMod N) * k) = 1 ↔ d ∣ k.val := by
  rw [stdAddChar_natCast_mul_eq_one_iff (Nat.div_dvd_of_dvd hd), Nat.div_div_self hd (NeZero.ne N)]

/-- **A function is `N / d`-periodic iff its transform lives on the multiples of `d`.** For
`d ∣ N` and `Φ : ZMod N → ℂ`, `Φ` is invariant under translation by `N / d` iff `𝓕 Φ k = 0` for
every `k` whose representative `k.val` is not a multiple of `d`. -/
theorem add_eq_iff_dft_eq_zero {d : ℕ} (hd : d ∣ N) (Φ : ZMod N → ℂ) :
    (∀ j, Φ (j + (N / d : ℕ)) = Φ j) ↔ ∀ k : ZMod N, ¬ d ∣ k.val → 𝓕 Φ k = 0 := by
  constructor
  · intro h k hk
    have e := dft_comp_add Φ (N / d : ℕ) k
    simp only [h] at e
    exact eq_zero_of_mul_eq_self_left ((stdAddChar_mul_eq_one_iff hd k).not.2 hk) e.symm
  · intro h j
    have hΦ : ∀ i, Φ i = 𝓕⁻ (𝓕 Φ) i := fun i ↦ by rw [LinearEquiv.symm_apply_apply]
    rw [hΦ, hΦ j, invDFT_apply, invDFT_apply]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    by_cases hk : d ∣ k.val
    · rw [mul_add, AddChar.map_add_eq_mul, mul_comm k ((N / d : ℕ) : ZMod N),
        (stdAddChar_mul_eq_one_iff hd k).2 hk, mul_one]
    · simp [h k hk]

/-- **Lines of a periodic sequence lie on the multiples of the inverse period.** If `z : ℕ → ℂ`
has period `P` and the window holds `L` periods (`N = L · P`), the transform of the window
`j ↦ z j.val` vanishes at every bin `k` with `¬ L ∣ k.val`. At sampling rate `f_s`, bin `k` is the
frequency `f_s · k / N`, so the nonzero bins can only lie at the frequencies `f_s · j / P`. -/
theorem dft_window_eq_zero {L P : ℕ} {z : ℕ → ℂ} (hz : Function.Periodic z P) (hN : N = L * P)
    (k : ZMod N) (hk : ¬ L ∣ k.val) : 𝓕 (fun j : ZMod N ↦ z j.val) k = 0 := by
  have hLN : L ∣ N := ⟨P, hN⟩
  refine (add_eq_iff_dft_eq_zero hLN _).1 (fun j ↦ ?_) k hk
  have hPN : P ∣ N := ⟨L, by rw [hN, mul_comm]⟩
  have hNL : N / L = P := by
    rw [hN]
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · rw [zero_mul] at hN
      exact absurd hN (NeZero.ne N)
    · exact Nat.mul_div_cancel_left P hL
  simp only [hNL, val_add, val_natCast]
  rw [← hz.map_mod_nat, ← hz.map_mod_nat j.val, Nat.mod_mod_of_dvd _ hPN, Nat.add_mod,
    Nat.mod_mod_of_dvd _ hPN, Nat.mod_self, add_zero, Nat.mod_mod]

end ZMod
