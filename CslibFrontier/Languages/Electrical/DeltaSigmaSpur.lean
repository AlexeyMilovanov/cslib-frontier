/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.DeltaSigma
public import Mathlib.Analysis.Fourier.ZMod
import CslibFrontier.Foundations.Analysis.Fourier.ZModPeriodic

/-!
# Offsets of the fractional and sub-fractional spurs of a MASH modulator

A fractional-N synthesizer with phase-detector frequency `f_PFD` divides by `N + y n` in cycle
`n`, where `y` is the output of a MASH 1-1-…-1 modulator driven by the fraction `F / M`. The
spurs that `y` produces sit at the frequencies of the lines of `y`. From the reset state,
`MASH.output_add_period` shows that `y` has period `P = MASH.period k (M / gcd F M)` (and order
`0` outputs `0`, `MASH.runOutput_nil`), so its lines can only lie at the offsets
`f_PFD · j / P`. For a fraction in lowest terms, `P = M · x`: the multiples of `f_PFD / M` are
the primary fractional spurs, and the others, at the multiples of `f_PFD / (M · x)`, are
Banerjee's *sub-fractional* spurs (p. 170).

**The spectrum.** The lines are read off a discrete Fourier transform (`ZMod.dft`, written `𝓕`)
of a window of `N` consecutive outputs, sampled at `f_PFD`; bin `j` is the offset
`f_PFD · j / N` (bins above `N / 2` are the negative offsets). A window of `L` whole periods,
`N = L · P`, resolves every line of `y`, and `MASH.dft_output_eq_zero` says that only the bins
that are multiples of `L`, the offsets `f_PFD · j / P`, can be nonzero. The statement is about
offsets only; line amplitudes, and what the loop does with them, are outside this module.

## Main results

* `MASH.dft_output_eq_zero`: from the reset state (all accumulators and registers zero), for
  every order `k`, `0 < M`, constant input `F`, start cycle `n₀` and window of `L` periods,
  the transform of the output vanishes at the bins that are not multiples of `L`: lines only
  at offsets `f_PFD · j / P`.
* `MASH.dft_output_eq_zero_period`: from the reset state, for every order `k` and any constant
  input `F`, a window of `L` unreduced periods `MASH.period k M` vanishes off the multiples of `L`
  (since `MASH.period k (M / gcd F M) ∣ MASH.period k M`; `0 < M` follows from `[NeZero N]`).
* `MASH.dft_output_eq_zero_table`: a containment step after Banerjee's Table 21.2 (p. 171;
  non-vanishing of lines on the grid remains open in #10441). From the reset state, for every
  order `k ≤ 4` and any constant input `F`, the lines can only lie on the multiples of
  `f_PFD / (M · x)` with `x` the table's sub-fractional denominator: `1` at orders 0 and 1; `2`
  at order 2 for even `M`; `2`, `3` or `6` at order 3 and `4`, `3` or `12` at order 4 as `M` has
  the factor 2, 3 or both; and `1` (no sub-fractional spurs) when `M` has neither factor. For
  `F / M` in lowest terms this grid is the table's; for other `F` it is a valid coarser grid.
  The table gives the first sub-fractional offset as the fraction `1 / x` of `f_PFD / M`.

That the sub-fractional lines do occur is a property of a particular output: by
`ZMod.add_eq_iff_dft_eq_zero`, a window of one period has a nonzero line at a bin off the
multiples of `x` iff the output is not periodic with period `M`. The example at the end of this
file checks this for Banerjee's third-order `3/10` example (p. 170).

## References

* [Banerjee2017], Ch. 21, pp. 170–171 (sub-fractional spurs, Table 21.2) and pp. 179–181
  (Table 21.7, the repeat lengths behind them).
-/

public section

namespace Cslib.Electrical.DeltaSigma.MASH

open ZMod

/-- **Lines only at `f_PFD · j / P`.** For every order `k`, `0 < M` and constant input `F`, let
`P = MASH.period k (M / gcd F M)`, the period of the output from the reset state (all
accumulators and registers zero; `MASH.output_add_period`). The discrete Fourier transform of a
window of `N = L · P` consecutive outputs of that run, starting at any cycle `n₀`, vanishes at
every bin `j` that is not a multiple of `L`. With the outputs sampled at `f_PFD`, bin `j` is the
offset `f_PFD · j / N`; so the spurs of the modulator can only lie at the offsets `f_PFD · j / P`
([Banerjee2017], pp. 170–171). This is containment only: it does not say which of those lines
are nonzero. (`0 < M` rules out Lean's `M / gcd 0 0 = 0`; order `0` has output `0` by
`MASH.runOutput_nil`.) -/
theorem dft_output_eq_zero {M : ℕ} (hM : 0 < M) (F : ℕ) {k : ℕ} {N L : ℕ} [NeZero N]
    (hN : N = L * period k (M / Nat.gcd F M)) (n₀ : ℕ) (j : ZMod N) (hj : ¬ L ∣ j.val) :
    𝓕 (fun i : ZMod N ↦
      ((runOutput (step M) (fun _ ↦ F) (reset k) (n₀ + i.val) : ℤ) : ℂ)) j = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [reset, List.replicate_zero, runOutput_nil, Int.cast_zero]
    exact congrFun (map_zero 𝓕) j
  exact dft_window_eq_zero
    (z := fun n ↦ ((runOutput (step M) (fun _ ↦ F) (reset k) (n₀ + n) : ℤ) : ℂ))
    (fun n ↦ by simp only [← add_assoc, output_add_period hM F hk (n₀ + n)]) hN j hj

/-- **Coarser spur grid for every order `k`.** From the reset state, for every order `k`, constant
input `F` and window of `N = L · MASH.period k M` consecutive outputs starting at cycle `n₀`, the
discrete Fourier transform vanishes at every bin `j` not divisible by `L`. Because
`MASH.period k (M / gcd F M) ∣ MASH.period k M`, the unreduced modulus `M` yields a valid
spur-support containment grid for all `k` and `F` without requiring `F / M` in lowest terms
(`0 < M` follows from `[NeZero N]` and `hN`). -/
theorem dft_output_eq_zero_period {M F k N L : ℕ} [NeZero N]
    (hN : N = L * period k M) (n₀ : ℕ) (j : ZMod N) (hj : ¬ L ∣ j.val) :
    𝓕 (fun i : ZMod N ↦
      ((runOutput (step M) (fun _ ↦ F) (reset k) (n₀ + i.val) : ℤ) : ℂ)) j = 0 := by
  have hM : 0 < M := Nat.pos_of_ne_zero fun h => NeZero.ne N (by simp [hN, period, h])
  obtain ⟨q, hq⟩ : period k (M / Nat.gcd F M) ∣ period k M :=
    Nat.mul_dvd_mul (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right F M))
      (Nat.gcd_dvd_gcd_of_dvd_right _
        (pow_dvd_pow_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right F M)) k))
  refine dft_output_eq_zero hM F (L := L * q) ?_ n₀ j fun h => hj ((dvd_mul_right L q).trans h)
  rw [hN, hq]
  ring

/-- A containment step after Banerjee's Table 21.2 ([Banerjee2017], p. 171; not the full table
claim, as non-vanishing of lines on the grid is not decided here and remains tracked in #10441).
For every order `k ≤ 4`, any fraction `F / M` and the run from the reset state, let `x` be the
table's entry: the product of `2` (order 2 or 3) or `4` (order 4) if `M` is even, and of `3`
(order 3 or 4) if `3 ∣ M`. The transform of a window of `N = L · M · x` consecutive outputs
vanishes at every bin that is not a multiple of `L`: the lines can only lie on the multiples of
`f_PFD / (M · x)`. For `x = 1` (orders 0 and 1, order 2 with `M` odd, and every order with `M`
prime to 6) there are no sub-fractional spurs: only the multiples of `f_PFD / M`. For `F / M` in
lowest terms this grid is the table's; for other `F` it is still a valid, coarser-than-needed grid
(`MASH.dft_output_eq_zero_period`). The book reports the table from simulation and proves it in
its appendix through the repeat lengths (Table 21.7, pp. 179–181); here the containment step
follows from `MASH.dft_output_eq_zero_period` and `MASH.period_eq`. -/
theorem dft_output_eq_zero_table {M F k : ℕ} (hk4 : k ≤ 4) {N L : ℕ} [NeZero N]
    (hN : N = L * (M * ((if 2 ∣ M then (if k = 4 then 4 else if 2 ≤ k then 2 else 1) else 1) *
      (if 3 ∣ M ∧ 3 ≤ k then 3 else 1))))
    (n₀ : ℕ) (j : ZMod N) (hj : ¬ L ∣ j.val) :
    𝓕 (fun i : ZMod N ↦
      ((runOutput (step M) (fun _ ↦ F) (reset k) (n₀ + i.val) : ℤ) : ℂ)) j = 0 := by
  refine dft_output_eq_zero_period (L := L) ?_ n₀ j hj
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simpa [period] using hN
  · rw [hN, ← mul_assoc M, ← period_eq hk1 hk4]

/-- p. 170, `3/10` at third order (a repeat length of 20, not 10): the window of the first 20
outputs, one period, has a nonzero line at an odd bin, an odd multiple of `f_PFD / 20`, because
`y 10 = −2 ≠ 0 = y 0` (`ZMod.add_eq_iff_dft_eq_zero` with `d = 2`). -/
private example : ∃ j : ZMod 20, ¬ 2 ∣ j.val ∧
    𝓕 (fun i : ZMod 20 ↦ ((runOutput (step 10) (fun _ ↦ 3) (reset 3) i.val : ℤ) : ℂ)) j ≠ 0 := by
  by_contra h
  push Not at h
  have h10 := (add_eq_iff_dft_eq_zero (N := 20) (d := 2) (by norm_num) _).2 h 0
  have e : runOutput (step 10) (fun _ ↦ 3) (reset 3) 10 = -2 ∧
      runOutput (step 10) (fun _ ↦ 3) (reset 3) 0 = 0 := by
    decide +kernel
  simp only [zero_add, show (((20 / 2 : ℕ) : ZMod 20)).val = 10 from rfl, val_zero, e.1,
    e.2] at h10
  norm_num at h10

end Cslib.Electrical.DeltaSigma.MASH
