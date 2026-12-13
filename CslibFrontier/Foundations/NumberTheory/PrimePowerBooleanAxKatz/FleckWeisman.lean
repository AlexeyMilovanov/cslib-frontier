/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Prime.Defs

import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.CyclotomicQuotient
import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.LucasCarry
import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.SignedAxKatz
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fleck–Weisman Unit-Exactness and Block-`OR` Optimality

This module establishes the matching upper bounds (non-divisibility by the next prime power) for
both the Fleck–Weisman congruence and the signed Boolean Ax–Katz theorem, strictly without `Real`
or analytic imports:

* An explicit integer-valued trace functional `cycTrace p e : CycPow p (p ^ (e - 1)) →+ ℤ` on the
  prime-power cyclotomic quotient `ℤ[T] / (Φ_{p^e}(T))`, with closed-form evaluation on powers
  `ζ ^ s`.
* Unit-exactness of Fleck–Weisman's congruence (`exists_fleckSum_not_prime_pow_succ_dvd`) for
  every prime `p`, every `e ≥ 1`, and every `m : ℕ`.
* Disjoint block-`OR` lifting (`sum_sign_block_or_fiber`) certifying exact `p`-adic valuation
  attainment in `prime_pow_dvd_signedBoolZeroSum` for every `(p, e ≥ 1, d ≥ 1, n)`
  (`exists_signedBoolZeroSum_exact_valuation`).

## Main results

* `Cslib.NumberTheory.BooleanAxKatz.exists_fleckSum_not_prime_pow_succ_dvd`: for every `(p, e ≥ 1,
  m)`, some residue `c < p ^ e` attains the exact Fleck–Weisman `p`-adic valuation.
* `Cslib.NumberTheory.BooleanAxKatz.exists_signedBoolZeroSum_exact_valuation`: for every
  `(p, e ≥ 1, d ≥ 1, n)`, a disjoint block-`OR` polynomial of total degree `≤ d` attains exact
  `p`-adic valuation in `signedBoolZeroSum`.

## Implementation notes

The cyclotomic trace `cycTrace p e` is defined directly on normal-form polynomial remainders
`cycToPoly` without passing through field extensions or embeddings into `ℂ`. Exact valuation
attainment for `exists_fleckSum_not_prime_pow_succ_dvd` compares `cycTrace p e (α * (1 - ζ) ^ m)`
computed directly via ramification against its expansion in terms of `fleckSum (p ^ e) m c` and
lower-level `fleckSum (p ^ (e - 1)) m r`.

## References

* A. Fleck, *Sitzungsber. Berliner Math. Ges.* **13** (1913), 2–6.
* C. S. Weisman, *Some congruences for binomial coefficients*, *Michigan Math. J.* **24**(2) (1977),
  141–151.
* Z.-W. Sun and D. Wan, *On Fleck quotients*, *Acta Arith.* **127**(4) (2007), 337–363
  (DOI `10.4064/aa127-4-3`).
-/

assert_not_exists Real

public section

namespace Cslib.NumberTheory.BooleanAxKatz

open Finset MvPolynomial

/-! ### Cyclotomic trace on `ℤ[T] / (Φ_{p^e}(T))` and Fleck–Weisman exactness -/

private noncomputable def cycTrace (p e : ℕ) [hp : Fact p.Prime] :
    CycPow p (p ^ (e - 1)) →+ ℤ where
  toFun x :=
    let f := cycToPoly p (p ^ (e - 1)) hp.out.two_le (pow_pos hp.out.pos _) x
    (((p - 1) * p ^ (e - 1) : ℕ) : ℤ) * f.coeff 0 -
      ((p ^ (e - 1) : ℕ) : ℤ) * ∑ j ∈ Ico 1 (p - 1), f.coeff (j * p ^ (e - 1))
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add, Polynomial.coeff_add, sum_add_distrib]
    ring

private theorem cycZeta_pow_mod_prime_pow {p e : ℕ} (he : 1 ≤ e) (s : ℕ) :
    cycZeta p (p ^ (e - 1)) ^ s = cycZeta p (p ^ (e - 1)) ^ (s % p ^ e) := by
  let q := p ^ (e - 1)
  have hpe : p * q = p ^ e := mul_pow_sub_one (by omega) p
  have hdiv : p * q * (s / (p * q)) + s % p ^ e = s := by
    rw [hpe]
    exact Nat.div_add_mod s (p ^ e)
  calc cycZeta p (p ^ (e - 1)) ^ s
      = cycZeta p q ^ (p * q * (s / (p * q)) + s % p ^ e) := by rw [hdiv]
    _ = (cycZeta p q ^ (p * q)) ^ (s / (p * q)) * cycZeta p q ^ (s % p ^ e) := by
        rw [pow_add, pow_mul]
    _ = cycZeta p (p ^ (e - 1)) ^ (s % p ^ e) := by
        rw [cycZeta_pow_mul_eq_one, one_pow, one_mul]

private theorem fleckSum_one_eq_zero {m : ℕ} (hm : 1 ≤ m) (c : ℕ) :
    fleckSum 1 m c = 0 := by
  simp only [fleckSum, Nat.mod_one, filter_true]
  have hbin : ((1 : ℤ) + (-1)) ^ m =
      ∑ w ∈ range (m + 1), (if w % 2 = 0 then (1 : ℤ) else -1) * (m.choose w : ℤ) := by
    rw [add_comm, add_pow]
    refine sum_congr rfl fun w _ => ?_
    rw [one_pow, mul_one, neg_one_pow_eq_ite]
  rw [← hbin, add_neg_cancel, zero_pow (by omega)]

section CyclotomicTrace

variable {p e : ℕ} [hp : Fact p.Prime]

private theorem cycTrace_zsmul (c : ℤ) (x : CycPow p (p ^ (e - 1))) :
    cycTrace p e ((c : CycPow p (p ^ (e - 1))) * x) = c * cycTrace p e x := by
  have h := map_zsmul (cycTrace p e) c x
  simpa only [zsmul_eq_mul, Int.cast_id] using h

private theorem cycToPoly_cycZeta_pow_of_lt {m : ℕ} (hm : m < (p - 1) * p ^ (e - 1)) :
    cycToPoly p (p ^ (e - 1)) hp.out.two_le (pow_pos hp.out.pos _)
      (cycZeta p (p ^ (e - 1)) ^ m) = Polynomial.X ^ m := by
  let q := p ^ (e - 1)
  have hqpos : 1 ≤ q := pow_pos hp.out.pos _
  have hmon := monic_cycPowPoly p q hp.out.two_le hqpos
  have hdeg_phi := natDegree_cycPowPoly p q hp.out.two_le hqpos
  change cycToPoly p q hp.out.two_le hqpos (Ideal.Quotient.mk _ (Polynomial.X ^ m)) = _
  rw [cycToPoly_mk]
  refine (Polynomial.modByMonic_eq_self_iff hmon).mpr ?_
  rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg_phi]
  exact WithBot.coe_lt_coe.mpr hm

private theorem cycTrace_cycZeta_pow (he : 1 ≤ e) (s : ℕ) :
    cycTrace p e (cycZeta p (p ^ (e - 1)) ^ s) =
      (if p ^ e ∣ s then (p ^ e : ℤ) else 0) -
        (if p ^ (e - 1) ∣ s then (p ^ (e - 1) : ℤ) else 0) := by
  let q := p ^ (e - 1)
  let φ := (p - 1) * q
  have hqpos : 1 ≤ q := pow_pos hp.out.pos _
  have hpe : p * q = p ^ e := mul_pow_sub_one (by omega) p
  have hpe_pos : 0 < p ^ e := pow_pos hp.out.pos e
  let r := s % p ^ e
  have hr_lt : r < p ^ e := Nat.mod_lt s hpe_pos
  have hdvd_pe : p ^ e ∣ s ↔ r = 0 := Nat.dvd_iff_mod_eq_zero
  have hdvd_q : p ^ (e - 1) ∣ s ↔ q ∣ r := by
    have hqd : q ∣ p ^ e := ⟨p, by rw [mul_comm, hpe]⟩
    change q ∣ s ↔ q ∣ s % p ^ e
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd s hqd]
  rw [cycZeta_pow_mod_prime_pow he s, if_congr hdvd_pe rfl rfl, if_congr hdvd_q rfl rfl]
  change cycTrace p e (cycZeta p (p ^ (e - 1)) ^ r) =
    (if r = 0 then (p ^ e : ℤ) else 0) - (if q ∣ r then (p ^ (e - 1) : ℤ) else 0)
  by_cases hr0 : r = 0
  · -- Case `r = 0`: `ζ ^ 0 = 1` has trace `φ = p ^ e - p ^ (e - 1)`
    rw [hr0]
    have h0 := cycToPoly_cycZeta_pow_of_lt (p := p) (e := e)
      (Nat.mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) hqpos)
    dsimp only [cycTrace, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [h0]
    simp only [pow_zero, Polynomial.coeff_one, ↓reduceIte, dvd_zero]
    have hsum0 : ∑ j ∈ Ico 1 (p - 1), (if j * p ^ (e - 1) = 0 then (1 : ℤ) else 0) = 0 := by
      refine sum_eq_zero fun j hj => ite_eq_right ?_
      have hj1 : 1 ≤ j := (mem_Ico.mp hj).left
      have hpos : 0 < j * p ^ (e - 1) := Nat.mul_pos hj1 hqpos
      omega
    rw [hsum0, mul_zero, sub_zero, mul_one]
    have hpeZ : (p ^ e : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hpe.symm
    have hφZ : (φ : ℤ) = ((p : ℤ) - 1) * (q : ℤ) := by
      simp only [φ, Nat.cast_mul, Nat.cast_sub hp.out.one_le, Nat.cast_one]
    change (φ : ℤ) = (p ^ e : ℤ) - (q : ℤ)
    linarith
  · rw [ite_eq_right hr0, zero_sub]
    by_cases hr_small : r < φ
    · -- Case `0 < r < φ`: `X ^ r` is already reduced modulo `Φ_{p^e}`
      have htp := cycToPoly_cycZeta_pow_of_lt (p := p) (e := e) hr_small
      dsimp only [cycTrace, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [htp]
      simp only [Polynomial.coeff_X_pow]
      rw [ite_eq_right (Ne.symm hr0), mul_zero, zero_sub]
      by_cases hqr : q ∣ r
      · rw [ite_eq_left hqr]
        rcases hqr with ⟨j₀, hj₀⟩
        have hj₀_mem : j₀ ∈ Ico 1 (p - 1) := by
          rw [mem_Ico]
          refine ⟨?_, ?_⟩
          · by_contra h0
            have : j₀ = 0 := by omega
            rw [this, mul_zero] at hj₀
            exact hr0 hj₀
          · have : j₀ * q < (p - 1) * q := by
              rw [mul_comm, ← hj₀]
              exact hr_small
            exact Nat.lt_of_mul_lt_mul_right this
        rw [sum_eq_single j₀]
        · have hj0_eq : j₀ * p ^ (e - 1) = r := by
            change j₀ * q = r
            rw [hj₀, mul_comm]
          rw [ite_eq_left hj0_eq, mul_one, Nat.cast_pow]
        · intro j _ hne
          rw [ite_eq_right]
          intro h
          have h' : j * q = j₀ * q := by
            have h1 : j * q = r := h
            rw [h1, hj₀, mul_comm]
          exact hne (Nat.eq_of_mul_eq_mul_right hqpos h')
        · intro hnot
          exact absurd hj₀_mem hnot
      · rw [ite_eq_right hqr, neg_zero]
        have hsum0 : ∑ j ∈ Ico 1 (p - 1), (if j * p ^ (e - 1) = r then (1 : ℤ) else 0) = 0 := by
          refine sum_eq_zero fun j _ => ite_eq_right ?_
          intro h
          exact hqr ⟨j, by rw [← h, mul_comm]⟩
        rw [hsum0, mul_zero, neg_zero]
    · -- Case `φ ≤ r < p ^ e`: reduce `ζ ^ r = -∑_{j < p - 1} ζ ^ (j * q + t)` where `t = r - φ`
      push Not at hr_small
      let t := r - φ
      have hφ_add : φ + q = p ^ e := by
        calc (p - 1) * q + q = (p - 1 + 1) * q := by ring
          _ = p * q := by rw [Nat.sub_add_cancel hp.out.one_le]
          _ = p ^ e := hpe
      have ht_lt : t < q := by omega
      have hred : cycZeta p (p ^ (e - 1)) ^ r =
          -∑ j ∈ range (p - 1), cycZeta p (p ^ (e - 1)) ^ (j * q + t) := by
        have hphi_eq : cycZeta p (p ^ (e - 1)) ^ φ =
            -∑ j ∈ range (p - 1), cycZeta p (p ^ (e - 1)) ^ (j * q) := by
          have h0 : ∑ j ∈ range (p - 1 + 1), cycZeta p q ^ (j * q) = 0 := by
            rw [Nat.sub_add_cancel hp.out.one_le]
            exact cycZeta_sum_eq_zero p q
          rw [sum_range_succ] at h0
          exact eq_neg_of_add_eq_zero_right h0
        have hr_split : φ + t = r := Nat.add_sub_of_le hr_small
        calc cycZeta p q ^ r = cycZeta p q ^ φ * cycZeta p q ^ t := by
              rw [← pow_add, hr_split]
          _ = (-(∑ j ∈ range (p - 1), cycZeta p q ^ (j * q))) * cycZeta p q ^ t := by
              rw [hphi_eq]
          _ = -((∑ j ∈ range (p - 1), cycZeta p q ^ (j * q)) * cycZeta p q ^ t) := by ring
          _ = -(∑ j ∈ range (p - 1), cycZeta p q ^ (j * q) * cycZeta p q ^ t) := by rw [sum_mul]
          _ = -∑ j ∈ range (p - 1), cycZeta p q ^ (j * q + t) := by
              congr 1
              exact sum_congr rfl fun j _ => (pow_add _ _ _).symm
      have hpoly_eq : cycToPoly p (p ^ (e - 1)) hp.out.two_le hqpos (cycZeta p (p ^ (e - 1)) ^ r) =
          -∑ j ∈ range (p - 1), Polynomial.X ^ (j * q + t) := by
        rw [hred, map_neg, map_sum]
        congr 1
        refine sum_congr rfl fun j hj => cycToPoly_cycZeta_pow_of_lt (p := p) (e := e) ?_
        have hj' : j + 1 ≤ p - 1 := mem_range.mp hj
        have hmul : (j + 1) * q ≤ (p - 1) * q := Nat.mul_le_mul_right q hj'
        have hadd : j * q + q = (j + 1) * q := by ring
        change j * q + t < (p - 1) * q
        omega
      dsimp only [cycTrace, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [hpoly_eq]
      simp only [Polynomial.coeff_neg, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
      by_cases ht0 : t = 0
      · have hr_eq : r = φ := by omega
        have hqr : q ∣ r := ⟨p - 1, by rw [hr_eq, mul_comm]⟩
        rw [ite_eq_left hqr]
        have hc0 : ∑ j ∈ range (p - 1), (if 0 = j * q + t then (1 : ℤ) else 0) = 1 := by
          rw [ht0, sum_eq_single 0]
          · simp
          · intro j _ hne
            rw [ite_eq_right]
            have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hne
            have hmul : 1 * q ≤ j * q := Nat.mul_le_mul_right q hj1
            omega
          · intro hnot
            exact absurd (mem_range.mpr (Nat.sub_pos_of_lt hp.out.one_lt)) hnot
        have hcj : ∀ j ∈ Ico 1 (p - 1),
            -(∑ k ∈ range (p - 1), (if j * p ^ (e - 1) = k * q + t then (1 : ℤ) else 0)) = -1 := by
          intro j hj
          rw [ht0]
          have hjlt : j < p - 1 := (mem_Ico.mp hj).right
          rw [sum_eq_single j]
          · simp [q]
          · intro k _ hne
            rw [ite_eq_right]
            intro h
            have h' : j * q = k * q := by omega
            exact hne (Nat.eq_of_mul_eq_mul_right hqpos h').symm
          · intro hnot
            exact absurd (mem_range.mpr hjlt) hnot
        rw [hc0, sum_congr rfl hcj, sum_const, Nat.card_Ico, nsmul_eq_mul]
        have hp2 := hp.out.two_le
        have hφZ : (φ : ℤ) = ((p : ℤ) - 1) * (q : ℤ) := by
          simp only [φ, Nat.cast_mul, Nat.cast_sub hp.out.one_le, Nat.cast_one]
        have hicoZ : ((p - 1 - 1 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
        change (φ : ℤ) * -1 - (q : ℤ) * (((p - 1 - 1 : ℕ) : ℤ) * -1) = -(q : ℤ)
        rw [hφZ, hicoZ]
        ring
      · have hqr : ¬ q ∣ r := by
          intro h
          have h1 : q ∣ φ := ⟨p - 1, by rw [mul_comm]⟩
          have h2 : q ∣ t := Nat.dvd_sub h h1
          exact absurd (Nat.le_of_dvd (by omega) h2) (not_le.mpr ht_lt)
        rw [ite_eq_right hqr, neg_zero]
        have hc0 : ∑ j ∈ range (p - 1), (if 0 = j * q + t then (1 : ℤ) else 0) = 0 :=
          sum_eq_zero fun j _ => ite_eq_right (by omega)
        have hcj : ∀ j ∈ Ico 1 (p - 1),
            -(∑ k ∈ range (p - 1), (if j * p ^ (e - 1) = k * q + t then (1 : ℤ) else 0)) = 0 := by
          intro j _
          rw [neg_eq_zero]
          refine sum_eq_zero fun k _ => ite_eq_right ?_
          intro h
          have hmod := congr_arg (· % q) h
          change j * q % q = (k * q + t) % q at hmod
          rw [Nat.mul_mod_left, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht_lt] at hmod
          exact ht0 hmod.symm
        rw [hc0, sum_congr rfl hcj]
        simp

private theorem one_sub_cycZeta_pow_eq_sum_fleckSum (he : 1 ≤ e) (m : ℕ) :
    (1 - cycZeta p (p ^ (e - 1))) ^ m =
      ∑ c ∈ range (p ^ e), (fleckSum (p ^ e) m c : CycPow p (p ^ (e - 1))) *
        cycZeta p (p ^ (e - 1)) ^ c := by
  let q := p ^ (e - 1)
  let ζ := cycZeta p q
  have hpe_pos : 0 < p ^ e := pow_pos hp.out.pos e
  have hbin : (1 - ζ) ^ m =
      ∑ w ∈ range (m + 1),
        (((if w % 2 = 0 then (1 : ℤ) else -1) * (m.choose w : ℤ) : ℤ) : CycPow p q) * ζ ^ w := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine sum_congr rfl fun w _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul ζ, mul_pow, neg_one_pow_eq_ite,
      Int.cast_mul, Int.cast_natCast]
    by_cases hw : w % 2 = 0
    · rw [ite_eq_left hw, ite_eq_left hw, Int.cast_one]
      ring
    · rw [ite_eq_right hw, ite_eq_right hw, Int.cast_neg, Int.cast_one]
      ring
  rw [hbin]
  have hfib := sum_fiberwise_of_maps_to (s := range (m + 1)) (t := range (p ^ e))
    (g := fun w => w % p ^ e) (fun w _ => mem_range.mpr (Nat.mod_lt w hpe_pos))
    (fun w =>
      (((if w % 2 = 0 then (1 : ℤ) else -1) * (m.choose w : ℤ) : ℤ) : CycPow p q) * ζ ^ w)
  rw [← hfib]
  refine sum_congr rfl fun c hc => ?_
  have hc_lt : c < p ^ e := mem_range.mp hc
  simp only [fleckSum, Nat.mod_eq_of_lt hc_lt, Int.cast_sum, sum_mul]
  refine sum_congr rfl fun w hw => ?_
  have hwm : w % p ^ e = c := (mem_filter.mp hw).right
  rw [cycZeta_pow_mod_prime_pow he w, hwm]

private theorem cycTrace_witness_eval (he : 1 ≤ e) :
    cycTrace p e (cycZeta p (p ^ (e - 1)) ^ (p ^ e - p ^ (e - 1)) *
      (1 - cycZeta p (p ^ (e - 1))) ^ (p ^ (e - 1) - 1)) = -(p ^ (e - 1) : ℤ) := by
  let q := p ^ (e - 1)
  let ζ := cycZeta p q
  have hqpos : 1 ≤ q := pow_pos hp.out.pos _
  have hpe : p * q = p ^ e := mul_pow_sub_one (by omega) p
  have hpe_sub_q : p ^ e - q = (p - 1) * q := by
    have : (p - 1) * q + q = p ^ e := by
      calc (p - 1) * q + q = (p - 1 + 1) * q := by ring
        _ = p * q := by rw [Nat.sub_add_cancel hp.out.one_le]
        _ = p ^ e := hpe
    omega
  have hphi_pos : 1 ≤ (p - 1) * q := Nat.mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) hqpos
  have hq_lt_pe : q < p ^ e := by omega
  have hbin : ζ ^ (p ^ e - q) * (1 - ζ) ^ (q - 1) =
      ∑ j ∈ range q,
        (((-1 : ℤ) ^ j * ((q - 1).choose j : ℤ) : ℤ) : CycPow p q) * ζ ^ (p ^ e - q + j) := by
    rw [sub_eq_add_neg, add_comm, add_pow, mul_sum, Nat.sub_add_cancel hqpos]
    refine sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul ζ, mul_pow, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast, pow_add]
    ring
  rw [hbin, map_sum]
  have hterm : ∀ j ∈ range q,
      cycTrace p e
        (((((-1 : ℤ) ^ j * ((q - 1).choose j : ℤ) : ℤ) : CycPow p q)) *
          ζ ^ (p ^ e - q + j)) = if j = 0 then -(q : ℤ) else 0 := by
    intro j hj
    have hjlt : j < q := mem_range.mp hj
    rw [cycTrace_zsmul, cycTrace_cycZeta_pow he]
    have hnot_pe : ¬ p ^ e ∣ p ^ e - q + j := by
      intro h
      have hpos : 0 < p ^ e - q + j := by omega
      have := Nat.le_of_dvd hpos h
      omega
    have hq_eq : p ^ (e - 1) = q := rfl
    rw [hq_eq, ite_eq_right hnot_pe, zero_sub]
    by_cases hj0 : j = 0
    · subst hj0
      have hqd : q ∣ p ^ e - q + 0 := by
        rw [add_zero, hpe_sub_q]
        exact dvd_mul_left q (p - 1)
      rw [ite_eq_left hqd]
      simp [q]
    · have hnot_q : ¬ q ∣ p ^ e - q + j := by
        intro h
        have h1 : q ∣ p ^ e - q := by
          rw [hpe_sub_q]
          exact dvd_mul_left q (p - 1)
        have h2 : q ∣ j := (Nat.dvd_add_right h1).mp h
        exact absurd (Nat.le_of_dvd (by omega) h2) (not_le.mpr hjlt)
      rw [ite_eq_right hnot_q, ite_eq_right hj0]
      simp
  rw [sum_congr rfl hterm, sum_ite_eq' (range q) 0, ite_eq_left (mem_range.mpr hqpos)]
  simp [q]

private theorem sum_fleckSum_of_dvd_add (he : 1 ≤ e) (m a : ℕ) :
    ∑ c ∈ (range (p ^ e)).filter (fun c => p ^ (e - 1) ∣ a + c), fleckSum (p ^ e) m c =
      fleckSum (p ^ (e - 1)) m ((p ^ (e - 1) - a % p ^ (e - 1)) % p ^ (e - 1)) := by
  let q := p ^ (e - 1)
  let ra := (q - a % q) % q
  have hqpos : 1 ≤ q := pow_pos hp.out.pos _
  have hpe : p * q = p ^ e := mul_pow_sub_one (by omega) p
  have hpe_pos : 0 < p ^ e := pow_pos hp.out.pos e
  have hqd : q ∣ p ^ e := ⟨p, by rw [mul_comm, hpe]⟩
  have hcond : ∀ c ∈ range (p ^ e), q ∣ a + c ↔ c % q = ra % q := by
    intro c _
    have hlt : a % q < q := Nat.mod_lt a hqpos
    have hram : ra % q = ra := Nat.mod_mod _ _
    rw [hram]
    constructor
    · intro hdvd
      have h0 : (a % q + c % q) % q = 0 := by
        rw [← Nat.add_mod]
        exact Nat.mod_eq_zero_of_dvd hdvd
      by_cases ha0 : a % q = 0
      · simp only [ra, ha0, Nat.sub_zero, Nat.mod_self]
        simpa only [ha0, zero_add, Nat.mod_mod] using h0
      · have h1 : ra = q - a % q := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have hclt : c % q < q := Nat.mod_lt c hqpos
        have hdiv := Nat.div_add_mod (a % q + c % q) q
        rw [h0, add_zero] at hdiv
        have hge1 : 1 ≤ (a % q + c % q) / q := by
          by_contra hlt1
          have h0' : (a % q + c % q) / q = 0 := Nat.eq_zero_of_le_zero <| by
            have := Nat.zero_le ((a % q + c % q) / q)
            omega
          rw [h0', mul_zero] at hdiv
          omega
        have hlt2 : (a % q + c % q) / q < 2 := by
          rw [Nat.div_lt_iff_lt_mul hqpos]
          omega
        have hq1 : (a % q + c % q) / q = 1 := by omega
        rw [hq1, mul_one] at hdiv
        omega
    · intro hmod
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
      by_cases ha0 : a % q = 0
      · simp [ra, ha0]
      · have h1 : ra = q - a % q := Nat.mod_eq_of_lt (by omega)
        rw [h1, Nat.add_sub_of_le (Nat.le_of_lt hlt), Nat.mod_self]
  simp only [fleckSum]
  have hfib := sum_fiberwise_of_maps_to
    (s := (range (m + 1)).filter (fun w => w % q = ra % q))
    (t := (range (p ^ e)).filter (fun c => q ∣ a + c))
    (g := fun w => w % p ^ e)
    (fun w hw => by
      rw [mem_filter]
      refine ⟨mem_range.mpr (Nat.mod_lt w hpe_pos), ?_⟩
      rw [hcond (w % p ^ e) (mem_range.mpr (Nat.mod_lt w hpe_pos)), Nat.mod_mod_of_dvd w hqd]
      exact (mem_filter.mp hw).right)
    (fun w => (if w % 2 = 0 then (1 : ℤ) else -1) * (m.choose w : ℤ))
  rw [← hfib]
  refine sum_congr rfl fun c hc => ?_
  have hclt : c < p ^ e := mem_range.mp (mem_filter.mp hc).left
  have hcq : c % q = ra % q := (hcond c (mem_filter.mp hc).left).mp (mem_filter.mp hc).right
  congr 1
  ext w
  simp only [mem_filter, Nat.mod_eq_of_lt hclt]
  constructor
  · rintro ⟨hw, hwm⟩
    exact ⟨⟨hw, by rw [← Nat.mod_mod_of_dvd w hqd, hwm, hcq]⟩, hwm⟩
  · rintro ⟨⟨hw, _⟩, hwm⟩
    exact ⟨hw, hwm⟩

/-- **Unit-exactness of Fleck–Weisman's congruence:** for every prime `p`, every `e ≥ 1`, and every
`m : ℕ`, there exists a residue `c < p ^ e` for which `fleckSum (p ^ e) m c` is not divisible by
`(p : ℤ) ^ ((m - (p ^ e - 1) + (p - 1) * p ^ (e - 1) - 1) / ((p - 1) * p ^ (e - 1)) + 1)`. -/
theorem exists_fleckSum_not_prime_pow_succ_dvd (he : 1 ≤ e) (m : ℕ) :
    ∃ c < p ^ e,
      ¬ (p : ℤ) ^ ((m - (p ^ e - 1) + (p - 1) * p ^ (e - 1) - 1) /
          ((p - 1) * p ^ (e - 1)) + 1) ∣ fleckSum (p ^ e) m c := by
  let q := p ^ (e - 1)
  let φ := (p - 1) * q
  let μ := (m - (p ^ e - 1) + φ - 1) / φ
  change ∃ c < p ^ e, ¬ (p : ℤ) ^ (μ + 1) ∣ fleckSum (p ^ e) m c
  have hpe_pos : 0 < p ^ e := pow_pos hp.out.pos e
  have hqpos : 1 ≤ q := pow_pos hp.out.pos (e - 1)
  have hφ_pos : 1 ≤ φ := Nat.mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) hqpos
  by_cases hsmall : m < p ^ e
  · -- Small regime `m < p ^ e`: `μ = 0` and `fleckSum (p ^ e) m 0 = 1`
    refine ⟨0, hpe_pos, ?_⟩
    have hμ0 : μ = 0 := by
      have h1 : m - (p ^ e - 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
      simp only [μ, h1, zero_add]
      exact Nat.div_eq_of_lt (by omega)
    have hfl : fleckSum (p ^ e) m 0 = 1 := by
      simp only [fleckSum, Nat.zero_mod]
      rw [sum_eq_single 0]
      · simp
      · intro w hw hne
        have hw1 := mem_range.mp (mem_filter.mp hw).left
        have hw2 := (mem_filter.mp hw).right
        have : w % p ^ e = w := Nat.mod_eq_of_lt (by omega)
        exact absurd (this.symm.trans hw2) hne
      · intro hnot
        have hmem : 0 ∈ (range (m + 1)).filter (fun w => w % p ^ e = 0) :=
          mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ m), Nat.zero_mod (p ^ e)⟩
        exact absurd hmem hnot
    rw [hμ0, zero_add, pow_one, hfl]
    intro hdvd
    have := Int.le_of_dvd zero_lt_one hdvd
    have := hp.out.two_le
    omega
  · -- Large regime `m ≥ p ^ e`: compare `cycTrace (α * (1 - ζ)^m)` directly vs. via Fleck sums
    push Not at hsmall
    by_contra hall
    push Not at hall
    let ζ := cycZeta p q
    have hpe : p * q = p ^ e := mul_pow_sub_one (by omega) p
    have hφ_add : φ + q = p ^ e := by
      calc (p - 1) * q + q = (p - 1 + 1) * q := by ring
        _ = p * q := by rw [Nat.sub_add_cancel hp.out.one_le]
        _ = p ^ e := hpe
    have hμ_eq : μ = (m - q) / φ := by
      simp only [μ]
      congr 1
      omega
    have hμ_pos : 1 ≤ μ := by
      rw [hμ_eq]
      exact (Nat.le_div_iff_mul_le hφ_pos).mpr (by omega)
    have hm_le : m ≤ (μ + 1) * φ + (q - 1) := by
      have hdiv := Nat.div_add_mod (m - q) φ
      have hlt := Nat.mod_lt (m - q) hφ_pos
      rw [← hμ_eq] at hdiv
      have : m - q < (μ + 1) * φ := by nlinarith
      omega
    let k := (μ + 1) * φ + (q - 1) - m
    obtain ⟨u, _, hpu⟩ := prime_eq_one_sub_cycZeta_pow_mul_unit (p := p) (e := e) he
    let α : CycPow p q := u ^ (μ + 1) * ζ ^ (p ^ e - q) * (1 - ζ) ^ k
    -- Direct trace evaluation: `cycTrace p e (α * (1 - ζ) ^ m) = -(p : ℤ) ^ (μ + e)`
    have hprod : α * (1 - ζ) ^ m =
        ((p : CycPow p q) ^ (μ + 1)) * (ζ ^ (p ^ e - q) * (1 - ζ) ^ (q - 1)) := by
      calc α * (1 - ζ) ^ m
          = u ^ (μ + 1) * ζ ^ (p ^ e - q) * (1 - ζ) ^ (k + m) := by
              rw [pow_add]
              ring
        _ = u ^ (μ + 1) * ζ ^ (p ^ e - q) * (1 - ζ) ^ ((μ + 1) * φ + (q - 1)) := by
            rw [Nat.sub_add_cancel hm_le]
        _ = ((1 - ζ) ^ φ * u) ^ (μ + 1) * (ζ ^ (p ^ e - q) * (1 - ζ) ^ (q - 1)) := by
            rw [pow_add, mul_pow, pow_mul]
            ring
        _ = (p : CycPow p q) ^ (μ + 1) * (ζ ^ (p ^ e - q) * (1 - ζ) ^ (q - 1)) := by rw [← hpu]
    have hlhs : cycTrace p e (α * (1 - ζ) ^ m) = -(p : ℤ) ^ (μ + e) := by
      rw [hprod]
      have hcast : (p : CycPow p q) ^ (μ + 1) = (((p : ℤ) ^ (μ + 1) : ℤ) : CycPow p q) := by simp
      rw [hcast, cycTrace_zsmul, cycTrace_witness_eval he]
      have hpow_e : (p : ℤ) ^ (μ + 1) * (p ^ (e - 1) : ℤ) = (p : ℤ) ^ (μ + e) := by
        rw [← pow_add]
        congr 1
        omega
      linarith
    -- Expansion via Fleck sums shows `(p : ℤ) ^ (μ + e + 1) ∣ cycTrace p e (α * (1 - ζ) ^ m)`
    have hrhs_dvd : (p : ℤ) ^ (μ + e + 1) ∣ cycTrace p e (α * (1 - ζ) ^ m) := by
      let f := cycToPoly p q hp.out.two_le hqpos α
      have hα : α = ∑ a ∈ range (f.natDegree + 1), (f.coeff a : CycPow p q) * ζ ^ a := by
        have hmk : Ideal.Quotient.mk (Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ))) f = α :=
          cycToPoly_mk_self p q hp.out.two_le hqpos α
        rw [← hmk]
        conv_lhs => rw [f.as_sum_range]
        rw [map_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
      rw [hα, one_sub_cycZeta_pow_eq_sum_fleckSum he m, sum_mul, map_sum]
      refine Finset.dvd_sum fun a _ => ?_
      rw [mul_sum, map_sum]
      have hsplit : ∑ c ∈ range (p ^ e),
          cycTrace p e ((f.coeff a : CycPow p q) * ζ ^ a *
            ((fleckSum (p ^ e) m c : CycPow p q) * ζ ^ c)) =
          f.coeff a * ((p ^ e : ℤ) *
              ∑ c ∈ (range (p ^ e)).filter (fun c => p ^ e ∣ a + c), fleckSum (p ^ e) m c -
            (q : ℤ) *
              ∑ c ∈ (range (p ^ e)).filter (fun c => q ∣ a + c), fleckSum (p ^ e) m c) := by
        have h1 : ∀ c ∈ range (p ^ e),
            cycTrace p e ((f.coeff a : CycPow p q) * ζ ^ a *
              ((fleckSum (p ^ e) m c : CycPow p q) * ζ ^ c)) =
            f.coeff a * ((if p ^ e ∣ a + c then (p ^ e : ℤ) * fleckSum (p ^ e) m c else 0) -
              (if q ∣ a + c then (q : ℤ) * fleckSum (p ^ e) m c else 0)) := by
          intro c _
          have hrearr : (f.coeff a : CycPow p q) * ζ ^ a *
              ((fleckSum (p ^ e) m c : CycPow p q) * ζ ^ c) =
              ((f.coeff a * fleckSum (p ^ e) m c : ℤ) : CycPow p q) * ζ ^ (a + c) := by
            rw [Int.cast_mul, pow_add]
            ring
          rw [hrearr, cycTrace_zsmul, cycTrace_cycZeta_pow he]
          change (f.coeff a * fleckSum (p ^ e) m c) *
            ((if p ^ e ∣ a + c then (p ^ e : ℤ) else 0) -
              (if q ∣ a + c then (q : ℤ) else 0)) = _
          split_ifs <;> ring
        rw [sum_congr rfl h1, ← mul_sum, sum_sub_distrib, ← sum_filter, ← sum_filter,
          ← mul_sum, ← mul_sum]
      rw [hsplit]
      refine dvd_mul_of_dvd_right (dvd_sub ?_ ?_) _
      · have h1 : (p : ℤ) ^ (μ + 1) ∣
            ∑ c ∈ (range (p ^ e)).filter (fun c => p ^ e ∣ a + c), fleckSum (p ^ e) m c :=
          Finset.dvd_sum fun c hc => hall c (mem_range.mp (mem_filter.mp hc).left)
        have h2 : (p : ℤ) ^ (μ + e + 1) = (p ^ e : ℤ) * (p : ℤ) ^ (μ + 1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [h2]
        exact mul_dvd_mul_left _ h1
      · rw [sum_fleckSum_of_dvd_add he m a]
        let ra := (q - a % q) % q
        by_cases he1 : e = 1
        · subst he1
          have hq1 : p ^ (1 - 1) = 1 := by simp
          have hmpos : 1 ≤ m := by
            have := hp.out.two_le
            omega
          simp only [q, hq1, fleckSum_one_eq_zero hmpos, mul_zero, dvd_zero]
        · have he2 : 1 ≤ e - 1 := by omega
          have hprev := prime_pow_dvd_fleckSum (p := p) (e := e - 1) he2 m ra
          let φ' := (p - 1) * p ^ (e - 1 - 1)
          let μ' := (m - (p ^ (e - 1) - 1) + φ' - 1) / φ'
          have hφ_rel : φ = p * φ' := by
            have hq_split : p * p ^ (e - 1 - 1) = p ^ (e - 1) := mul_pow_sub_one (by omega) p
            calc φ = (p - 1) * p ^ (e - 1) := rfl
              _ = (p - 1) * (p * p ^ (e - 1 - 1)) := by rw [hq_split]
              _ = p * φ' := by
                  dsimp only [φ']
                  ring
          have hφ'_pos : 1 ≤ φ' :=
            Nat.mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) (pow_pos hp.out.pos (e - 1 - 1))
          have hμ'_ge : μ + 2 ≤ μ' := by
            have hmq : μ * φ ≤ m - q := by
              rw [hμ_eq]
              exact Nat.div_mul_le_self (m - q) φ
            have hnum : (μ * p + 1) * φ' ≤ m - (q - 1) + φ' - 1 := by
              have hq1 : 1 ≤ q := hqpos
              have : m - (q - 1) + φ' - 1 = (m - q) + φ' := by omega
              rw [this, hφ_rel] at *
              nlinarith
            have hle1 : μ * p + 1 ≤ μ' := (Nat.le_div_iff_mul_le hφ'_pos).mpr hnum
            have : 2 ≤ p := hp.out.two_le
            nlinarith
          have hdiv_fl : (p : ℤ) ^ (μ + 2) ∣ fleckSum q m ra :=
            (pow_dvd_pow (p : ℤ) hμ'_ge).trans hprev
          have hpow_eq : (p : ℤ) ^ (μ + e + 1) = (q : ℤ) * (p : ℤ) ^ (μ + 2) := by
            simp only [q, Nat.cast_pow, ← pow_add]
            congr 1
            omega
          rw [hpow_eq]
          exact mul_dvd_mul_left _ hdiv_fl
    -- Contradiction: `p ^ (μ + e + 1) ∣ -(p ^ (μ + e))`
    rw [hlhs] at hrhs_dvd
    have habs : p ^ (μ + e + 1) ∣ p ^ (μ + e) := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hrhs_dvd
      simpa only [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast] using h1
    have hle := Nat.le_of_dvd (pow_pos hp.out.pos (μ + e)) habs
    have hlt : p ^ (μ + e) < p ^ (μ + e + 1) :=
      Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self _)
    omega

end CyclotomicTrace

/-! ### Disjoint block-`OR` lifting and exact valuation attainment -/

private theorem sum_sign_block_or_fiber {n m : ℕ}
    (B : Fin m → Finset (Fin n))
    (hdisj : ∀ t₁ t₂ : Fin m, t₁ ≠ t₂ → Disjoint (B t₁) (B t₂))
    (hcov : ∀ v : Fin n, ∃ t : Fin m, v ∈ B t)
    (hne : ∀ t : Fin m, (B t).Nonempty)
    (y : Fin m → Bool) :
    ∑ x ∈ univ.filter (fun x : Fin n → Bool =>
      ∀ t : Fin m, decide (∃ v ∈ B t, x v = true) = y t),
      (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) =
    if boolCubeWeight y % 2 = 0 then (1 : ℤ) else -1 := by
  classical
  -- Factor `(-1) ^ wt(x)` across the disjoint covering blocks `B t`
  have hpart : ∀ x : Fin n → Bool,
      (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) =
        ∏ t : Fin m, (-1 : ℤ) ^ ((B t).filter fun v => x v = true).card := by
    intro x
    have hwt_eq : boolCubeWeight x = ∑ t : Fin m, ((B t).filter fun v => x v = true).card := by
      simp only [boolCubeWeight]
      have huniv : (univ : Finset (Fin n)) = univ.biUnion B := by
        ext v
        simp only [mem_univ, mem_biUnion, true_and, true_iff]
        exact hcov v
      conv_lhs => rw [huniv, filter_biUnion]
      exact card_biUnion fun t₁ _ t₂ _ hne' =>
        Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hdisj t₁ t₂ hne')
    rw [← neg_one_pow_eq_ite, hwt_eq, prod_pow_eq_pow_sum]
  rw [sum_congr rfl fun x _ => hpart x]
  let equiv := partitionBoolEquiv B hdisj hcov
  let fiber := fun t : Fin m =>
    (univ : Finset ({v : Fin n // v ∈ B t} → Bool)).filter
      (fun g => decide (∃ v : {v : Fin n // v ∈ B t}, g v = true) = y t)
  have hsum_eq :
      ∑ x ∈ univ.filter (fun x : Fin n → Bool =>
        ∀ t : Fin m, decide (∃ v ∈ B t, x v = true) = y t),
        ∏ t : Fin m, (-1 : ℤ) ^ ((B t).filter fun v => x v = true).card =
      ∑ f ∈ Fintype.piFinset fiber,
        ∏ t : Fin m,
          (-1 : ℤ) ^ (univ.filter fun v : {v : Fin n // v ∈ B t} => f t v = true).card := by
    refine sum_nbij' equiv equiv.symm ?_ ?_ (fun x _ => equiv.left_inv x)
      (fun f _ => equiv.right_inv f) ?_
    · intro x hx
      rw [Fintype.mem_piFinset]
      intro t
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have h := (mem_filter.mp hx).right t
      simpa [equiv, partitionBoolEquiv] using h
    · intro f hf
      rw [mem_filter]
      refine ⟨mem_univ _, fun t => ?_⟩
      have h := (mem_filter.mp (Fintype.mem_piFinset.mp hf t)).right
      have hval : ∀ (v : Fin n) (hv : v ∈ B t), equiv.symm f v = f t ⟨v, hv⟩ := fun v hv =>
        congr_fun (congr_fun (equiv.right_inv f) t) ⟨v, hv⟩
      have heq : (∃ v ∈ B t, equiv.symm f v = true) ↔
          ∃ v : {v : Fin n // v ∈ B t}, f t v = true := by
        constructor
        · rintro ⟨v, hv, hxv⟩
          exact ⟨⟨v, hv⟩, (hval v hv).symm.trans hxv⟩
        · rintro ⟨⟨v, hv⟩, hfv⟩
          exact ⟨v, hv, (hval v hv).trans hfv⟩
      simpa only [heq] using h
    · intro x _
      refine prod_congr rfl fun t _ => ?_
      congr 1
      refine card_nbij'
        (fun v => if h : v ∈ B t then ⟨v, h⟩ else ⟨(hne t).choose, (hne t).choose_spec⟩)
        (fun v => v.val) ?_ ?_ ?_ ?_
      · intro v hv
        rw [mem_coe, mem_filter] at hv ⊢
        simp [equiv, partitionBoolEquiv, hv.left, hv.right]
      · intro v hv
        rw [mem_coe, mem_filter] at hv ⊢
        exact ⟨v.property, hv.right⟩
      · intro v hv
        rw [mem_coe, mem_filter] at hv
        simp [hv.left]
      · intro v _
        simp [v.property]
  have hprod_sum :
      ∏ t : Fin m,
        ∑ g ∈ fiber t,
          (-1 : ℤ) ^ (univ.filter fun v : {v : Fin n // v ∈ B t} => g v = true).card =
      ∑ f ∈ Fintype.piFinset fiber,
        ∏ t : Fin m,
          (-1 : ℤ) ^ (univ.filter fun v : {v : Fin n // v ∈ B t} => f t v = true).card :=
    Finset.prod_univ_sum fiber _
  rw [hsum_eq, ← hprod_sum]
  -- Evaluate each block factor: `+1` when `y t = false`, `-1` when `y t = true`
  have hfac : ∀ t : Fin m,
      ∑ g ∈ fiber t,
        (-1 : ℤ) ^ (univ.filter fun v : {v : Fin n // v ∈ B t} => g v = true).card =
      (-1 : ℤ) ^ (if y t = true then 1 else 0) := by
    intro t
    cases hyt : y t
    · have hsingle : fiber t = {fun _ => false} := by
        ext g
        simp only [fiber, hyt, mem_filter, mem_univ, true_and, mem_singleton,
          decide_eq_false_iff_not, not_exists]
        constructor
        · intro h
          ext v
          cases hg : g v <;> simp_all
        · rintro rfl v
          simp
      rw [hsingle, sum_singleton]
      simp
    · have htotal := sum_neg_one_pow_card_eq_zero (hne t)
      have hcompl : fiber t = univ.erase (fun _ => false) := by
        ext g
        simp only [fiber, hyt, mem_filter, mem_univ, true_and, mem_erase, ne_eq,
          decide_eq_true_eq, and_true]
        constructor
        · rintro ⟨v, hv⟩ hfalse
          have hfv := congr_fun hfalse v
          simp [hv] at hfv
        · intro hne_f
          by_contra hnone
          push Not at hnone
          apply hne_f
          funext v
          cases hgv : g v
          · rfl
          · exact absurd hgv (hnone v)
      rw [hcompl]
      have hadd := add_sum_erase (univ : Finset ({v : Fin n // v ∈ B t} → Bool))
        (fun g => (-1 : ℤ) ^ (univ.filter fun v => g v = true).card) (mem_univ (fun _ => false))
      rw [htotal] at hadd
      have hzero : (-1 : ℤ) ^ (univ.filter fun v : {v : Fin n // v ∈ B t} => false = true).card =
          1 := by simp
      rw [hzero] at hadd
      simp only [↓reduceIte, pow_one]
      linarith
  rw [prod_congr rfl fun t _ => hfac t, prod_pow_eq_pow_sum]
  have hwt : ∑ t : Fin m, (if y t = true then 1 else 0) = boolCubeWeight y := by
    rw [boolCubeWeight, card_filter]
  rw [hwt, neg_one_pow_eq_ite]

/-- **Unit-exact block-`OR` optimality of signed Boolean Ax–Katz:** for every prime `p`, every
`e ≥ 1`, every `d ≥ 1`, and every `n : ℕ`, there exists `P : MvPolynomial (Fin n) (ZMod (p ^ e))`
with `P.totalDegree ≤ d` attaining exact `p`-adic valuation
`μ = (n - (p ^ e - 1) * d + (p - 1) * p ^ (e - 1) * d - 1) / ((p - 1) * p ^ (e - 1) * d)`
of `signedBoolZeroSum`. -/
theorem exists_signedBoolZeroSum_exact_valuation {p e d : ℕ} [hp : Fact p.Prime]
    (he : 1 ≤ e) (hd : 1 ≤ d) (n : ℕ) :
    ∃ P : MvPolynomial (Fin n) (ZMod (p ^ e)),
      P.totalDegree ≤ d ∧
      (p : ℤ) ^ ((n - (p ^ e - 1) * d + (p - 1) * p ^ (e - 1) * d - 1) /
          ((p - 1) * p ^ (e - 1) * d)) ∣
        signedBoolZeroSum (m := fun _ : Fin 1 => p ^ e) (fun _ => P) ∧
      ¬ (p : ℤ) ^ ((n - (p ^ e - 1) * d + (p - 1) * p ^ (e - 1) * d - 1) /
          ((p - 1) * p ^ (e - 1) * d) + 1) ∣
        signedBoolZeroSum (m := fun _ : Fin 1 => p ^ e) (fun _ => P) := by
  let φ := (p - 1) * p ^ (e - 1)
  let μ := (n - (p ^ e - 1) * d + φ * d - 1) / (φ * d)
  change ∃ P : MvPolynomial (Fin n) (ZMod (p ^ e)),
    P.totalDegree ≤ d ∧
    (p : ℤ) ^ μ ∣ signedBoolZeroSum (m := fun _ : Fin 1 => p ^ e) (fun _ => P) ∧
    ¬ (p : ℤ) ^ (μ + 1) ∣ signedBoolZeroSum (m := fun _ : Fin 1 => p ^ e) (fun _ => P)
  have : Fact (1 < p ^ e) := ⟨one_lt_pow₀ hp.out.one_lt (by omega)⟩
  let m := (n + d - 1) / d
  have hφ_pos : 1 ≤ φ :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) (pow_pos hp.out.pos (e - 1))
  have hμ_eq : (m - (p ^ e - 1) + φ - 1) / φ = μ :=
    ceil_div_block_eq n d (p ^ e - 1) φ hd hφ_pos
  obtain ⟨c, _, hc_ndvd⟩ := exists_fleckSum_not_prime_pow_succ_dvd (p := p) (e := e) he m
  rw [hμ_eq] at hc_ndvd
  have hc_dvd : (p : ℤ) ^ μ ∣ fleckSum (p ^ e) m c := by
    rw [← hμ_eq]
    exact prime_pow_dvd_fleckSum he m c
  -- Build `P = -c + ∑_{t < m} OR(B t)` over `m = ⌈n / d⌉` disjoint blocks of size `≤ d`
  let B : Fin m → Finset (Fin n) := fun t => univ.filter (fun v : Fin n => v.val / d = t.val)
  let P : MvPolynomial (Fin n) (ZMod (p ^ e)) :=
    -C (c : ZMod (p ^ e)) + ∑ t : Fin m, (1 - ∏ v ∈ B t, (1 - X v))
  have hPdeg : P.totalDegree ≤ d := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_neg, totalDegree_C]
      exact Nat.zero_le d
    · refine totalDegree_finsetSum_le fun t _ =>
        (totalDegree_block_or_le (R := ZMod (p ^ e)) (B t)).trans
          (Fin.card_filter_div_eq_le (by omega) t.val)
  have hPsum : signedBoolZeroSum (m := fun _ : Fin 1 => p ^ e) (fun _ => P) =
      fleckSum (p ^ e) m c := by
    let proj : (Fin n → Bool) → (Fin m → Bool) := fun x t => decide (∃ v ∈ B t, x v = true)
    have hev : ∀ x : Fin n → Bool,
        evalOnBool P x = 0 ↔ boolCubeWeight (proj x) % p ^ e = c % p ^ e := by
      intro x
      have hPev : evalOnBool P x =
          ((boolCubeWeight (proj x) : ℕ) : ZMod (p ^ e)) - (c : ZMod (p ^ e)) := by
        simp only [P, evalOnBool, map_add, map_neg, eval_C, map_sum]
        rw [sub_eq_neg_add]
        congr 1
        rw [sum_congr rfl fun t _ => eval_block_or (R := ZMod (p ^ e)) (B t) x,
          boolCubeWeight, card_filter, Nat.cast_sum]
        refine sum_congr rfl fun t _ => by
          dsimp only [proj]
          by_cases h : ∃ v ∈ B t, x v = true <;> simp [h]
      rw [hPev, sub_eq_zero, ZMod.natCast_eq_natCast_iff']
    rw [signedBoolZeroSum_single_eq P hev, ← sum_fiberwise (g := proj) univ]
    have hbyy : ∀ y : Fin m → Bool,
        ∑ x ∈ univ.filter (fun x : Fin n → Bool => proj x = y),
          (if boolCubeWeight (proj x) % p ^ e = c % p ^ e then
            (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) else 0) =
        if boolCubeWeight y % p ^ e = c % p ^ e then
          (if boolCubeWeight y % 2 = 0 then (1 : ℤ) else -1) else 0 := by
      intro y
      by_cases hy : boolCubeWeight y % p ^ e = c % p ^ e
      · rw [ite_eq_left hy]
        have h1 : ∀ x ∈ univ.filter (fun x : Fin n → Bool => proj x = y),
            (if boolCubeWeight (proj x) % p ^ e = c % p ^ e then
              (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) else 0) =
            (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) := by
          intro x hx
          rw [(mem_filter.mp hx).right, ite_eq_left hy]
        rw [sum_congr rfl h1]
        have hfilt : univ.filter (fun x : Fin n → Bool => proj x = y) =
            univ.filter (fun x : Fin n → Bool =>
              ∀ t : Fin m, decide (∃ v ∈ B t, x v = true) = y t) := by
          ext x
          simp [proj, funext_iff]
        rw [hfilt]
        exact sum_sign_block_or_fiber B (fun _ _ hne => disjoint_filter_div_eq hne)
          (fun v => ⟨⟨v.val / d, Nat.div_lt_add_sub_one_div v.isLt (by omega)⟩,
            mem_filter.mpr ⟨mem_univ v, rfl⟩⟩)
          (fun t => nonempty_filter_div_eq hd t) y
      · rw [ite_eq_right hy]
        refine sum_eq_zero fun x hx => ?_
        rw [(mem_filter.mp hx).right, ite_eq_right hy]
    rw [sum_congr rfl fun y _ => hbyy y]
    exact sum_ite_boolCubeWeight_mod_eq_fleckSum (p ^ e) m c
  exact ⟨P, hPdeg, hPsum.symm ▸ hc_dvd, hPsum.symm ▸ hc_ndvd⟩

end Cslib.NumberTheory.BooleanAxKatz
