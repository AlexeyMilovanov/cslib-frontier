/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Cornacchia's Euclidean Algorithm and Prime Representations `x² + d y² = p`

Computable (`0` `noncomputable` public definitions) formalization of Cornacchia's (1908) Euclidean
descent solver for prime representations `x² + d y² = p`, with a zero-`Real`, zero-`Complex` public
import closure:

* Computable Euclidean descent `cornacchiaLoop`, `cornacchiaStep`, and verified wrapper
  `cornacchia`, with constructive (choice-free) soundness `cornacchia_sound`.
* Complete prime `iff` characterization `cornacchia_iff` for every prime `p` and `1 ≤ d < p` via
  pure-`ℕ` continuant invariants (G. Cornacchia 1908; A. Nitaj 1995).
* Unconditional correctness `cornacchiaStep_spec_of_le_three` and exact congruence/uniqueness
  characterizations for `d ∈ {1, 2, 3}` (Fermat, Euler), together with the class-number-`2`
  obstruction at `(p, d) = (7, 5)`.

## Main definitions

* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchiaLoop`: extended Euclidean worker
  terminating at the first remainder `b` with `b² < p`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchiaStep`: candidate `(x, y)` for
  `x² + d y² = p` produced from a modular root `r² ≡ -d (mod p)`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchia`: verified computable solver
  returning `some (x, y)` iff `(x, y)` solves `x² + d y² = p`.

## Main results

* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchia_sound`: constructive soundness of
  `cornacchia`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchia_iff`: complete solvability `iff`
  characterization for primes `p` and `1 ≤ d < p`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchiaStep_spec_of_le_three`: unconditional
  correctness of `cornacchiaStep` for `d ∈ {1, 2, 3}`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchia_seven_five_counterexample`:
  class-number-`2` counterexample at `(p, d) = (7, 5)`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.prime_eq_sq_add_sq_iff_and_unique`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.prime_eq_sq_add_two_mul_sq_iff_and_unique`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.prime_eq_sq_add_three_mul_sq_iff_and_unique`:
  exact congruence and uniqueness characterizations for `x² + d y² = p` (`d ∈ {1, 2, 3}`).

## Implementation notes

The Euclidean loop invariant and termination output are packaged in `Prop`-valued structures
`CornacchiaLoopState` and `CornacchiaOutput` so the induction tracks pure-`ℕ` Bezout/continuant
identities `a * tb + b * ta = p` alongside a signed congruence `p ∣ a - sgnA * ta * r` without
introducing `Real` or floating-point square roots. `cornacchia_sound` avoids classical choice so
downstream axiom audits remain choice-free.

## References

* G. Cornacchia, *Su di un metodo per la risoluzione in numeri interi dell'equazione
  `∑_{h=0}^n C_h x^{n-h} y^h = P`*, Giorn. Mat. Battaglini **46** (1908), 33–90.
* A. Nitaj, *L'algorithme de Cornacchia*, Expo. Math. **13** (1995), no. 4, 358–365.
-/

public section

namespace Cslib.NumberTheory.QuadraticFormsAndFourSquares

/-! ### Arithmetic helpers -/

private theorem nat_mul_lt_of_sq_lt {a b p : ℕ} (ha : a ^ 2 < p) (hb : b ^ 2 < p) :
    a * b < p := by
  rw [← pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)]
  calc
    (a * b) ^ 2 = a ^ 2 * b ^ 2 := mul_pow a b 2
    _ < p * p := Nat.mul_lt_mul_of_lt_of_lt ha hb
    _ = p ^ 2 := (sq p).symm

private theorem sq_mod_four (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases (n % 4) <;> decide

private theorem sq_mod_eight (n : ℕ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  rw [Nat.pow_mod]
  have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
  interval_cases (n % 8) <;> decide

private theorem sq_mod_three (n : ℕ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  rw [Nat.pow_mod]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases (n % 3) <;> decide

private theorem brahmagupta_mul_eq {d p x₁ y₁ x₂ y₂ : ℕ}
    (h2 : x₂ ^ 2 + d * y₂ ^ 2 = p) (hsum : x₁ * y₂ + y₁ * x₂ = p) :
    ((x₁ : ℤ) ^ 2 + (d : ℤ) * (y₁ : ℤ) ^ 2) * (p : ℤ) =
      ((x₁ : ℤ) * (x₂ : ℤ) - (d : ℤ) * (y₁ : ℤ) * (y₂ : ℤ)) ^ 2 + (d : ℤ) * (p : ℤ) ^ 2 := by
  have h2Z : (x₂ : ℤ) ^ 2 + (d : ℤ) * (y₂ : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h2
  have hsZ : (x₁ : ℤ) * (y₂ : ℤ) + (y₁ : ℤ) * (x₂ : ℤ) = (p : ℤ) := by exact_mod_cast hsum
  linear_combination
    ((x₁ : ℤ) ^ 2 + (d : ℤ) * (y₁ : ℤ) ^ 2) * h2Z.symm +
    (d : ℤ) * ((x₁ : ℤ) * (y₂ : ℤ) + (y₁ : ℤ) * (x₂ : ℤ) + (p : ℤ)) * hsZ

private theorem prime_sol_pos {p d x y : ℕ} (hp : p.Prime) (hd1 : 1 ≤ d) (hdp : d < p)
    (h : x ^ 2 + d * y ^ 2 = p) : 1 ≤ x ∧ 1 ≤ y := by
  constructor
  · by_contra h0
    have hx0 : x = 0 := by omega
    rw [hx0] at h
    rcases hp.eq_one_or_self_of_dvd d ⟨y ^ 2, by omega⟩ with rfl | rfl
    · exact hp.not_isSquare ⟨y, by nlinarith⟩
    · omega
  · by_contra h0
    have hy0 : y = 0 := by omega
    rw [hy0] at h
    exact hp.not_isSquare ⟨x, by nlinarith⟩

/-! ### Cornacchia's Euclidean solver and loop invariants -/

/-- Extended Euclidean worker for Cornacchia's algorithm, terminating at the first `b² < p`. -/
@[expose] def cornacchiaLoop (p a b ta tb : ℕ) : ℕ × ℕ :=
  if _ : 1 ≤ b ∧ p ≤ b * b then
    cornacchiaLoop p b (a % b) tb (ta + a / b * tb)
  else
    (b, tb)
termination_by b
decreasing_by exact Nat.mod_lt a ‹1 ≤ b ∧ p ≤ b * b›.left

/-- Cornacchia's computable candidate `(x, y)` for `x² + d y² = p` from a root `r² ≡ -d (mod p)`. -/
@[expose] def cornacchiaStep (p r : ℕ) : ℕ × ℕ :=
  cornacchiaLoop p p r 0 1

/-- Verified computable Cornacchia solver returning `some (x, y)` iff `(x, y)` solves
`x² + d y² = p`. -/
@[expose] def cornacchia (p d r : ℕ) : Option (ℕ × ℕ) :=
  let xy := cornacchiaStep p r
  if xy.fst ^ 2 + d * xy.snd ^ 2 = p then some xy else none

/-- Soundness of `cornacchia`: any `some (x, y)` output solves `x² + d y² = p`. -/
theorem cornacchia_sound {p d r x y : ℕ} (h : cornacchia p d r = some (x, y)) :
    x ^ 2 + d * y ^ 2 = p := by
  unfold cornacchia at h
  generalize cornacchiaStep p r = xy at h
  rcases xy with ⟨x', y'⟩
  dsimp only at h
  split_ifs at h with hEq
  rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
  exact hEq

/-- Loop invariant maintained at each Euclidean step of `cornacchiaLoop p a b ta tb`. -/
private structure CornacchiaLoopState (p r a b ta tb : ℕ) (sgnA sgnB : ℤ) : Prop where
  bezout : a * tb + b * ta = p
  p_le_a_sq : p ≤ a * a
  one_le_b : 1 ≤ b
  one_le_tb : 1 ≤ tb
  b_lt_a : b < a
  coprime : Nat.gcd a b = 1
  tb_of_ta_zero : ta = 0 → tb = 1
  sgnA_pm_one : sgnA = 1 ∨ sgnA = -1
  sgnB_eq : sgnB = -sgnA
  congA : (p : ℤ) ∣ (a : ℤ) - sgnA * (ta : ℤ) * (r : ℤ)
  congB : (p : ℤ) ∣ (b : ℤ) - sgnB * (tb : ℤ) * (r : ℤ)

/-- Termination guarantees for the pair `xy = cornacchiaLoop p a b ta tb` and its preceding
Euclidean state `(rk, tk)`. -/
private structure CornacchiaOutput (p r : ℕ) (xy : ℕ × ℕ) (rk tk : ℕ) (sgn : ℤ) : Prop where
  bezout : rk * xy.snd + xy.fst * tk = p
  x_sq_lt : xy.fst ^ 2 < p
  p_le_rk_sq : p ≤ rk ^ 2
  one_le_x : 1 ≤ xy.fst
  one_le_y : 1 ≤ xy.snd
  y_sq_lt : xy.snd ^ 2 < p
  sgn_pm_one : sgn = 1 ∨ sgn = -1
  cong : (p : ℤ) ∣ (xy.fst : ℤ) - sgn * (xy.snd : ℤ) * (r : ℤ)

private theorem cornacchiaLoop_invariants {p r : ℕ} (hp : 2 ≤ p) :
    ∀ b a ta tb : ℕ, ∀ sgnA sgnB : ℤ,
      CornacchiaLoopState p r a b ta tb sgnA sgnB →
      ∃ rk tk : ℕ, ∃ sgn : ℤ, CornacchiaOutput p r (cornacchiaLoop p a b ta tb) rk tk sgn := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a ta tb sgnA sgnB hst
    have hsgnB : sgnB = 1 ∨ sgnB = -1 := by
      have := hst.sgnA_pm_one
      have := hst.sgnB_eq
      omega
    rw [cornacchiaLoop]
    by_cases hcond : 1 ≤ b ∧ p ≤ b * b
    · -- Recursive step: preserve the Bezout, coprimality, and modular-root invariants.
      rw [dite_eq_left hcond]
      have hmod_pos : 1 ≤ a % b := by
        by_contra h0
        have hgb : Nat.gcd a b = b := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero (by omega))
        have hb2 : 2 ≤ b := by nlinarith [hcond.right]
        have := hst.coprime
        omega
      have hmod_lt : a % b < b := Nat.mod_lt a hst.one_le_b
      have hdiv_ge : 1 ≤ a / b := Nat.div_pos (le_of_lt hst.b_lt_a) hst.one_le_b
      have hlin' : b * (ta + a / b * tb) + a % b * tb = p := by
        have hdiv : a / b * b + a % b = a := Nat.div_add_mod' a b
        nlinarith [hst.bezout]
      have hgcd' : Nat.gcd b (a % b) = 1 := by
        rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hst.coprime
      have hdvdB' : (p : ℤ) ∣ ((a % b : ℕ) : ℤ) -
          (-sgnB) * ((ta + a / b * tb : ℕ) : ℤ) * (r : ℤ) := by
        rcases hst.congA with ⟨kA, hkA⟩
        rcases hst.congB with ⟨kB, hkB⟩
        refine ⟨kA - ((a / b : ℕ) : ℤ) * kB, ?_⟩
        have hdivZ : ((a / b : ℕ) : ℤ) * (b : ℤ) + ((a % b : ℕ) : ℤ) = (a : ℤ) := by
          exact_mod_cast Nat.div_add_mod' a b
        rw [Nat.cast_add, Nat.cast_mul, hst.sgnB_eq]
        rw [hst.sgnB_eq] at hkB
        linear_combination hkA - ((a / b : ℕ) : ℤ) * hkB + hdivZ
      exact ih (a % b) hmod_lt b tb (ta + a / b * tb) sgnB (-sgnB)
        ⟨hlin', hcond.right, hmod_pos, by nlinarith [hst.one_le_tb], hmod_lt, hgcd',
          fun h => absurd h (Nat.ne_of_gt hst.one_le_tb), hsgnB, rfl, hst.congB, hdvdB'⟩
    · -- Base step: `b² < p` holds, and `a * tb + b * ta = p` with `a² ≥ p` forces `tb² < p`.
      rw [dite_eq_right hcond]
      have hb_lt : b ^ 2 < p := by
        have hnot : ¬ p ≤ b * b := fun h => hcond ⟨hst.one_le_b, h⟩
        nlinarith
      have ha_sq : p ≤ a ^ 2 := by nlinarith [hst.p_le_a_sq]
      have htb_lt : tb ^ 2 < p := by
        by_cases hta : ta = 0
        · rw [hst.tb_of_ta_zero hta]
          omega
        · have hbta : 1 ≤ b * ta := Nat.mul_pos hst.one_le_b (by omega)
          have hatb_lt : a * tb < p := by linarith [hst.bezout]
          have hsq' : a ^ 2 * tb ^ 2 < p ^ 2 :=
            mul_pow a tb 2 ▸ Nat.pow_lt_pow_left hatb_lt (by decide : 2 ≠ 0)
          exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ ha_sq)
            (sq p ▸ hsq') : p * tb ^ 2 < p * p)
      exact ⟨a, ta, sgnB, ⟨hst.bezout, hb_lt, ha_sq, hst.one_le_b, hst.one_le_tb, htb_lt,
        hsgnB, hst.congB⟩⟩

section CornacchiaPrime

variable {p d r : ℕ}

private theorem cornacchiaStep_invariants (hp : p.Prime) (hd1 : 1 ≤ d) (hdp : d < p)
    (hr : r < p) (hdvd : p ∣ r ^ 2 + d) :
    ∃ rk tk : ℕ, ∃ sgn : ℤ,
      CornacchiaOutput p r (cornacchiaStep p r) rk tk sgn ∧
      p ∣ (cornacchiaStep p r).fst ^ 2 + d * (cornacchiaStep p r).snd ^ 2 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0] at hdvd
    have hpd : p ∣ d := by simpa only [zero_pow (by decide : 2 ≠ 0), zero_add] using hdvd
    have hle : p ≤ d := Nat.le_of_dvd (by omega) hpd
    omega
  have hgcd : Nat.gcd p r = 1 :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr1 hr)).gcd_eq_one
  obtain ⟨rk, tk, sgn, hout⟩ :=
    cornacchiaLoop_invariants (r := r) hp2 r p 0 1 (-1) 1
      ⟨by ring, by nlinarith, hr1, le_rfl, hr, hgcd, fun _ => rfl,
        Or.inr rfl, by decide, ⟨1, by ring⟩, ⟨0, by ring⟩⟩
  refine ⟨rk, tk, sgn, hout, ?_⟩
  -- Deduce `p ∣ x² + d y²` from `x ≡ sgn * y * r (mod p)` and `r² + d ≡ 0 (mod p)`.
  change p ∣ (cornacchiaLoop p p r 0 1).fst ^ 2 + d * (cornacchiaLoop p p r 0 1).snd ^ 2
  have hcong := hout.cong
  have hsgn := hout.sgn_pm_one
  generalize cornacchiaLoop p p r 0 1 = xy at hcong ⊢
  have hdvdZ : (p : ℤ) ∣ (xy.fst : ℤ) ^ 2 + (d : ℤ) * (xy.snd : ℤ) ^ 2 := by
    rcases hcong with ⟨k1, hk1⟩
    rcases hdvd with ⟨k2, hk2⟩
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hk2Z : (r : ℤ) ^ 2 + (d : ℤ) = (p : ℤ) * (k2 : ℤ) := by exact_mod_cast hk2
    refine ⟨k1 * ((xy.fst : ℤ) + sgn * (xy.snd : ℤ) * (r : ℤ)) + (xy.snd : ℤ) ^ 2 * (k2 : ℤ), ?_⟩
    linear_combination
      ((xy.fst : ℤ) + sgn * (xy.snd : ℤ) * (r : ℤ)) * hk1 +
      (xy.snd : ℤ) ^ 2 * hk2Z +
      ((xy.snd : ℤ) * (r : ℤ)) ^ 2 * hsgn2
  exact_mod_cast hdvdZ

private theorem cornacchiaStep_eq_of_exists_sol (hp : p.Prime) (hd1 : 1 ≤ d)
    (hdp : d < p) (hr : r < p) (hdvd : p ∣ r ^ 2 + d)
    (hsol : ∃ x₀ y₀ : ℕ, x₀ ^ 2 + d * y₀ ^ 2 = p) :
    (cornacchiaStep p r).fst ^ 2 + d * (cornacchiaStep p r).snd ^ 2 = p := by
  -- Phase 1: Establish positivity, square bounds, and coprimality for the witness `(x₀, y₀)`.
  obtain ⟨x₀, y₀, hxy₀⟩ := hsol
  obtain ⟨hx₀1, hy₀1⟩ := prime_sol_pos hp hd1 hdp hxy₀
  have hx₀_sq : x₀ ^ 2 < p := by nlinarith
  have hy₀_sq : y₀ ^ 2 < p := by nlinarith
  have hcop_xdy : Nat.Coprime x₀ (d * y₀) := by
    by_contra hnc
    set q := (Nat.gcd x₀ (d * y₀)).minFac
    have hqP : q.Prime := Nat.minFac_prime hnc
    have hqg : q ∣ Nat.gcd x₀ (d * y₀) := Nat.minFac_dvd _
    have hqx : q ∣ x₀ := dvd_trans hqg (Nat.gcd_dvd_left _ _)
    have hqdy : q ∣ d * y₀ := dvd_trans hqg (Nat.gcd_dvd_right _ _)
    have hqp : q ∣ p := by
      rw [← hxy₀]
      exact dvd_add (dvd_trans hqx (dvd_pow_self _ (by decide)))
        (dvd_trans hqdy ⟨y₀, by ring⟩)
    rcases hp.eq_one_or_self_of_dvd q hqp with hq1 | hqp_eq
    · exact hqP.ne_one hq1
    · rw [hqp_eq] at hqx
      have hpx₀ : p ≤ x₀ := Nat.le_of_dvd (by omega) hqx
      nlinarith
  have hcop_xy : Nat.Coprime x₀ y₀ := hcop_xdy.coprime_mul_left_right
  -- Phase 2: Relate the modular root `r` to `± x₀ / y₀` modulo `p`.
  have heps : ∃ eps : ℤ, (eps = 1 ∨ eps = -1) ∧
      (p : ℤ) ∣ (r : ℤ) * (y₀ : ℤ) - eps * (x₀ : ℤ) := by
    have hmul : (p : ℤ) ∣ ((r : ℤ) * (y₀ : ℤ) - (x₀ : ℤ)) * ((r : ℤ) * (y₀ : ℤ) + (x₀ : ℤ)) := by
      rcases hdvd with ⟨k, hk⟩
      have hkZ : (r : ℤ) ^ 2 + (d : ℤ) = (p : ℤ) * (k : ℤ) := by exact_mod_cast hk
      have hxyZ : (x₀ : ℤ) ^ 2 + (d : ℤ) * (y₀ : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hxy₀
      refine ⟨(k : ℤ) * (y₀ : ℤ) ^ 2 - 1, ?_⟩
      linear_combination (y₀ : ℤ) ^ 2 * hkZ - hxyZ
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hmul with h1 | h2
    · exact ⟨1, Or.inl rfl, by simpa only [one_mul] using h1⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      convert h2 using 1
      ring
  -- Phase 3: Combine Cornacchia's loop congruence with the witness congruence.
  obtain ⟨rk, tk, sgn, hout, hdvd_sol⟩ := cornacchiaStep_invariants hp hd1 hdp hr hdvd
  generalize cornacchiaStep p r = xy at hout hdvd_sol ⊢
  rcases xy with ⟨x, y⟩
  obtain ⟨hlin, hx2, hrk2, hx1, hy1, hy2, hsgn, hcong⟩ := hout
  dsimp only at hlin hx2 hx1 hy1 hy2 hcong hdvd_sol ⊢
  obtain ⟨eps, heps_val, heps_dvd⟩ := heps
  set del : ℤ := sgn * eps
  have hdel_val : del = 1 ∨ del = -1 := by
    rcases hsgn with rfl | rfl <;> rcases heps_val with rfl | rfl <;> norm_num [del]
  have hdel_dvd : (p : ℤ) ∣ (x : ℤ) * (y₀ : ℤ) - del * ((y : ℤ) * (x₀ : ℤ)) := by
    rcases hcong with ⟨k1, hk1⟩
    rcases heps_dvd with ⟨k2, hk2⟩
    refine ⟨k1 * (y₀ : ℤ) + sgn * (y : ℤ) * k2, ?_⟩
    dsimp only [del]
    linear_combination (y₀ : ℤ) * hk1 + sgn * (y : ℤ) * hk2
  have hxy0_lt : x * y₀ < p := nat_mul_lt_of_sq_lt hx2 hy₀_sq
  have hyx0_lt : y * x₀ < p := nat_mul_lt_of_sq_lt hy2 hx₀_sq
  rcases hdel_val with hdel1 | hdelm1
  · -- Case 1 (`del = 1`): `x * y₀ = y * x₀` forces `(x, y) = (x₀, y₀)`.
    rw [hdel1, one_mul] at hdel_dvd
    have heqZ : (x : ℤ) * (y₀ : ℤ) = (y : ℤ) * (x₀ : ℤ) := by
      rcases hdel_dvd with ⟨k, hk⟩
      have hk0 : k = 0 := by nlinarith
      nlinarith
    have heq : x * y₀ = y * x₀ := by exact_mod_cast heqZ
    have hx₀_dvd : x₀ ∣ x := hcop_xy.dvd_of_dvd_mul_right ⟨y, by linarith⟩
    rcases hx₀_dvd with ⟨c, hc⟩
    have hyc : y = c * y₀ :=
      (Nat.mul_left_cancel (by omega : 0 < x₀) (by nlinarith : x₀ * (c * y₀) = x₀ * y)).symm
    have hcdvd : c ∣ p := by
      rw [← hlin, hc, hyc]
      exact ⟨rk * y₀ + x₀ * tk, by ring⟩
    have hc_pos : 1 ≤ c := by nlinarith
    have hc_lt : c < p := by nlinarith
    rcases hp.eq_one_or_self_of_dvd c hcdvd with hc1 | hcp
    · rw [hc, hyc, hc1, mul_one, one_mul]
      exact hxy₀
    · omega
  · -- Case 2 (`del = -1`): `x * y₀ + y * x₀ = p`.
    rw [hdelm1] at hdel_dvd
    have hsum_dvd : (p : ℤ) ∣ (x : ℤ) * (y₀ : ℤ) + (y : ℤ) * (x₀ : ℤ) := by
      convert hdel_dvd using 1
      ring
    have hsum_eq : x * y₀ + y * x₀ = p := by
      rcases hsum_dvd with ⟨k, hk⟩
      have hpos : (0 : ℤ) < (x : ℤ) * (y₀ : ℤ) + (y : ℤ) * (x₀ : ℤ) := by
        have hxy1 : 1 ≤ x * y₀ := Nat.mul_pos hx1 hy₀1
        omega
      have hup : (x : ℤ) * (y₀ : ℤ) + (y : ℤ) * (x₀ : ℤ) < 2 * (p : ℤ) := by
        exact_mod_cast (by omega : x * y₀ + y * x₀ < 2 * p)
      have hp_pos : (0 : ℤ) < (p : ℤ) := by
        have := hp.two_le
        omega
      have hk1 : k = 1 := by nlinarith only [hk, hpos, hup, hp_pos]
      exact_mod_cast
        (by rw [hk, hk1, mul_one] : (x : ℤ) * (y₀ : ℤ) + (y : ℤ) * (x₀ : ℤ) = (p : ℤ))
    by_cases hd1_eq : d = 1
    · rw [hd1_eq] at hdvd_sol ⊢
      rcases hdvd_sol with ⟨m, hm⟩
      have hpos : 1 ≤ x ^ 2 + 1 * y ^ 2 := by nlinarith only [hx1, hy1]
      have hlt : x ^ 2 + 1 * y ^ 2 < 2 * p := by omega
      have hm1 : m = 1 := by nlinarith only [hm, hpos, hlt]
      rw [hm, hm1, mul_one]
    · -- For `d ≥ 2`, Brahmagupta forces `x = d * y₀` and `y = x₀`, clashing with `x² < p`.
      have hd2 : 2 ≤ d := by omega
      have hbrah := brahmagupta_mul_eq hxy₀ hsum_eq
      have hge : d * p ≤ x ^ 2 + d * y ^ 2 := by
        have hsqnn : 0 ≤ ((x : ℤ) * (x₀ : ℤ) - (d : ℤ) * (y : ℤ) * (y₀ : ℤ)) ^ 2 := sq_nonneg _
        have hdp2 : (d : ℤ) * (p : ℤ) ^ 2 = (d : ℤ) * (p : ℤ) * (p : ℤ) := by ring
        have hgeZ : (d : ℤ) * (p : ℤ) * (p : ℤ) ≤
            ((x : ℤ) ^ 2 + (d : ℤ) * (y : ℤ) ^ 2) * (p : ℤ) := by
          linarith only [hbrah, hsqnn, hdp2]
        exact_mod_cast le_of_mul_le_mul_right hgeZ (by omega : (0 : ℤ) < (p : ℤ))
      have hlt : x ^ 2 + d * y ^ 2 < (d + 1) * p := by
        have hdy : d * y ^ 2 < d * p := Nat.mul_lt_mul_of_pos_left hy2 (by omega)
        have hdp' : (d + 1) * p = p + d * p := by ring
        omega
      rcases hdvd_sol with ⟨m, hm⟩
      have hm_eq : m = d := by
        have hdm : d ≤ m := Nat.le_of_mul_le_mul_left (by linarith only [hge, hm] : p * d ≤ p * m)
          hp.pos
        have hmd : m < d + 1 :=
          Nat.lt_of_mul_lt_mul_left (by linarith only [hlt, hm] : p * m < p * (d + 1))
        omega
      have hxd_eq : x ^ 2 + d * y ^ 2 = d * p := by rw [hm, hm_eq, mul_comm]
      have hxx0 : x * x₀ = d * y * y₀ := by
        have hxdZ : (x : ℤ) ^ 2 + (d : ℤ) * (y : ℤ) ^ 2 = (d : ℤ) * (p : ℤ) := by
          exact_mod_cast hxd_eq
        have hdp2 : ((x : ℤ) ^ 2 + (d : ℤ) * (y : ℤ) ^ 2) * (p : ℤ) = (d : ℤ) * (p : ℤ) ^ 2 := by
          rw [hxdZ]
          ring
        have hsq0 : ((x : ℤ) * (x₀ : ℤ) - (d : ℤ) * (y : ℤ) * (y₀ : ℤ)) ^ 2 = 0 := by
          linarith only [hbrah, hdp2]
        exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hy_eq : y = x₀ := by
        have hmul : y * p = x₀ * p := by
          calc
            y * p = y * (x₀ ^ 2 + d * y₀ ^ 2) := by rw [hxy₀]
            _ = (d * y * y₀) * y₀ + y * x₀ * x₀ := by ring
            _ = (x * x₀) * y₀ + y * x₀ * x₀ := by rw [← hxx0]
            _ = x₀ * (x * y₀ + y * x₀) := by ring
            _ = x₀ * p := by rw [hsum_eq]
        exact Nat.mul_right_cancel (by omega) hmul
      have hx_eq : x = d * y₀ := by
        rw [hy_eq] at hxx0
        exact Nat.mul_right_cancel (by omega : 0 < x₀) (by linarith : x * x₀ = (d * y₀) * x₀)
      -- Use the Bezout relation with `rk > x₀` to deduce `x₀ ≤ y₀`, contradicting `x = d * y₀`.
      have hrk_gt : x₀ < rk :=
        (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
          (lt_of_lt_of_le hx₀_sq hrk2)
      have hsub_eq : (rk - x₀) * x₀ + d * y₀ * tk = d * y₀ * y₀ := by
        have hlin' : rk * x₀ + d * y₀ * tk = x₀ ^ 2 + d * y₀ ^ 2 := by
          rw [hxy₀, ← hlin, hy_eq, hx_eq]
        zify [le_of_lt hrk_gt]
        have hlinZ : (rk : ℤ) * (x₀ : ℤ) + (d : ℤ) * (y₀ : ℤ) * (tk : ℤ) =
            (x₀ : ℤ) ^ 2 + (d : ℤ) * (y₀ : ℤ) ^ 2 := by exact_mod_cast hlin'
        linarith only [hlinZ]
      have hdy_pos : 0 < d * y₀ := Nat.mul_pos (by omega) hy₀1
      have htk_le : tk ≤ y₀ := Nat.le_of_mul_le_mul_left (by omega : d * y₀ * tk ≤ d * y₀ * y₀)
        hdy_pos
      have hfac : (rk - x₀) * x₀ = (d * y₀) * (y₀ - tk) := by
        zify [le_of_lt hrk_gt, htk_le]
        zify [le_of_lt hrk_gt] at hsub_eq
        linarith only [hsub_eq]
      have hdy_dvd : d * y₀ ∣ rk - x₀ := hcop_xdy.symm.dvd_of_dvd_mul_right ⟨y₀ - tk, hfac⟩
      have hdy_le : d * y₀ ≤ rk - x₀ := Nat.le_of_dvd (by omega) hdy_dvd
      have hx0_le : x₀ ≤ y₀ :=
        Nat.le_of_mul_le_mul_left
          (le_trans (Nat.mul_le_mul_right _ hdy_le) (by omega : (rk - x₀) * x₀ ≤ d * y₀ * y₀))
          hdy_pos
      have hcontra : d * (d - 1) * y₀ ^ 2 < x₀ ^ 2 := by
        have h1 : (d * y₀) ^ 2 < x₀ ^ 2 + d * y₀ ^ 2 := by
          rw [← hx_eq, hxy₀]
          exact hx2
        zify [show 1 ≤ d by omega]
        have h1Z : ((d : ℤ) * (y₀ : ℤ)) ^ 2 < (x₀ : ℤ) ^ 2 + (d : ℤ) * (y₀ : ℤ) ^ 2 := by
          exact_mod_cast h1
        have hring : (d : ℤ) * ((d : ℤ) - 1) * (y₀ : ℤ) ^ 2 =
            ((d : ℤ) * (y₀ : ℤ)) ^ 2 - (d : ℤ) * (y₀ : ℤ) ^ 2 := by ring
        linarith only [h1Z, hring]
      have h2d : 2 ≤ d * (d - 1) := le_trans hd2 (Nat.le_mul_of_pos_right d (by omega : 1 ≤ d - 1))
      have h2y : 2 * y₀ ^ 2 ≤ d * (d - 1) * y₀ ^ 2 := Nat.mul_le_mul_right _ h2d
      have hx2y : x₀ ^ 2 ≤ y₀ ^ 2 := Nat.pow_le_pow_left hx0_le 2
      have hy0sq : 1 ≤ y₀ ^ 2 := Nat.one_le_pow 2 y₀ hy₀1
      omega

/-- **Cornacchia's (1908) Complete `iff` Theorem:** for every prime `p` and `1 ≤ d < p`,
`x² + d y² = p` is solvable in `ℕ` iff some root `1 ≤ r < p` of `r² + d ≡ 0 (mod p)` causes
`cornacchia p d r` to output a verified solution. -/
theorem cornacchia_iff (hp : p.Prime) (hd1 : 1 ≤ d) (hdp : d < p) :
    (∃ x y : ℕ, x ^ 2 + d * y ^ 2 = p) ↔
      ∃ r : ℕ, 1 ≤ r ∧ r < p ∧ p ∣ r ^ 2 + d ∧ (cornacchia p d r).isSome = true := by
  constructor
  · rintro ⟨x₀, y₀, hxy₀⟩
    obtain ⟨hx₀1, hy₀1⟩ := prime_sol_pos hp hd1 hdp hxy₀
    have hx₀_lt : x₀ < p := by nlinarith
    have hy₀_lt : y₀ < p := by nlinarith
    have : Fact p.Prime := ⟨hp⟩
    have hx₀_ne : (x₀ : ZMod p) ≠ 0 := fun h0 =>
      Nat.not_dvd_of_pos_of_lt hx₀1 hx₀_lt ((ZMod.natCast_eq_zero_iff x₀ p).mp h0)
    have hy₀_ne : (y₀ : ZMod p) ≠ 0 := fun h0 =>
      Nat.not_dvd_of_pos_of_lt hy₀1 hy₀_lt ((ZMod.natCast_eq_zero_iff y₀ p).mp h0)
    set rZ : ZMod p := (x₀ : ZMod p) * (y₀ : ZMod p)⁻¹
    set r : ℕ := rZ.val
    have hr_lt : r < p := ZMod.val_lt rZ
    have hrZ_ne : rZ ≠ 0 := mul_ne_zero hx₀_ne (inv_ne_zero hy₀_ne)
    have hr1 : 1 ≤ r := by
      by_contra h0
      have hval0 : rZ.val = 0 := by omega
      apply hrZ_ne
      rw [← ZMod.natCast_zmod_val rZ, hval0, Nat.cast_zero]
    -- Show `p ∣ r² + d` by clearing `(y₀ : ZMod p)²`.
    have hdvd : p ∣ r ^ 2 + d := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      have hr_cast : (r : ZMod p) = rZ := ZMod.natCast_zmod_val rZ
      rw [hr_cast]
      have hxyZ : (x₀ : ZMod p) ^ 2 + (d : ZMod p) * (y₀ : ZMod p) ^ 2 = 0 := by
        have hcast : ((x₀ ^ 2 + d * y₀ ^ 2 : ℕ) : ZMod p) = (p : ZMod p) := by rw [hxy₀]
        push_cast at hcast
        rw [ZMod.natCast_self] at hcast
        exact hcast
      have hmul : (rZ ^ 2 + (d : ZMod p)) * (y₀ : ZMod p) ^ 2 = 0 := by
        dsimp only [rZ]
        calc
          (((x₀ : ZMod p) * (y₀ : ZMod p)⁻¹) ^ 2 + (d : ZMod p)) * (y₀ : ZMod p) ^ 2
            = (x₀ : ZMod p) ^ 2 * ((y₀ : ZMod p)⁻¹ * (y₀ : ZMod p)) ^ 2 +
              (d : ZMod p) * (y₀ : ZMod p) ^ 2 := by ring
          _ = (x₀ : ZMod p) ^ 2 + (d : ZMod p) * (y₀ : ZMod p) ^ 2 := by
              rw [inv_mul_cancel₀ hy₀_ne, one_pow, mul_one]
          _ = 0 := hxyZ
      exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hy₀_ne)
    have hstep := cornacchiaStep_eq_of_exists_sol hp hd1 hdp hr_lt hdvd ⟨x₀, y₀, hxy₀⟩
    refine ⟨r, hr1, hr_lt, hdvd, ?_⟩
    unfold cornacchia
    dsimp only
    rw [ite_eq_left hstep]
    rfl
  · rintro ⟨r, _, _, _, hsome⟩
    rcases Option.isSome_iff_exists.mp hsome with ⟨⟨x, y⟩, hxy⟩
    exact ⟨x, y, cornacchia_sound hxy⟩

/-- For `d ∈ {1, 2, 3}` and `d < p`, `cornacchiaStep p r` unconditionally solves `x² + d y² = p`
for every root `r < p` of `p ∣ r² + d`. -/
theorem cornacchiaStep_spec_of_le_three (hp : p.Prime) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hdp : d < p) (hr : r < p) (hdvd : p ∣ r ^ 2 + d) :
    (cornacchiaStep p r).fst ^ 2 + d * (cornacchiaStep p r).snd ^ 2 = p := by
  obtain ⟨_, _, _, hout, hdvd_sol⟩ := cornacchiaStep_invariants hp hd1 hdp hr hdvd
  rcases hdvd_sol with ⟨m, hm⟩
  have hx2 := hout.x_sq_lt
  have hy2 := hout.y_sq_lt
  have hx1 := hout.one_le_x
  have hy1 := hout.one_le_y
  have hm_pos : 1 ≤ m := by
    have : 1 ≤ (cornacchiaStep p r).fst ^ 2 + d * (cornacchiaStep p r).snd ^ 2 := by nlinarith
    nlinarith
  have hm_le : m ≤ d := by nlinarith
  interval_cases d
  · have hm1 : m = 1 := by omega
    rw [hm, hm1, mul_one]
  · interval_cases m
    · rw [hm, mul_one]
    · -- `x² + 2 y² = 2 p` gives `2 ∣ x`, yielding a solution `y² + 2 (x/2)² = p`.
      have h2 : 2 ∣ (cornacchiaStep p r).fst ^ 2 := ⟨p - (cornacchiaStep p r).snd ^ 2, by omega⟩
      have hx_even : 2 ∣ (cornacchiaStep p r).fst := Nat.prime_two.dvd_of_dvd_pow h2
      rcases hx_even with ⟨x', hx'⟩
      exact cornacchiaStep_eq_of_exists_sol hp hd1 hdp hr hdvd
        ⟨(cornacchiaStep p r).snd, x', by nlinarith⟩
  · interval_cases m
    · rw [hm, mul_one]
    · -- `x² + 3 y² = 2 p` is impossible modulo 4 since `p > 3` is odd.
      exfalso
      set x := (cornacchiaStep p r).fst
      set y := (cornacchiaStep p r).snd
      have hx2p : x ^ 2 + 3 * y ^ 2 = 2 * p := by linarith
      have hx2m := sq_mod_four x
      have hy2m := sq_mod_four y
      have h4 : 4 ∣ 2 * p := by
        rw [← hx2p]
        omega
      rcases hp.eq_one_or_self_of_dvd 2 (by omega : 2 ∣ p) with h1 | h2 <;> omega
    · -- `x² + 3 y² = 3 p` gives `3 ∣ x`, yielding a solution `y² + 3 (x/3)² = p`.
      have h3 : 3 ∣ (cornacchiaStep p r).fst ^ 2 := ⟨p - (cornacchiaStep p r).snd ^ 2, by omega⟩
      have hx3 : 3 ∣ (cornacchiaStep p r).fst := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3
      rcases hx3 with ⟨x', hx'⟩
      exact cornacchiaStep_eq_of_exists_sol hp hd1 hdp hr hdvd
        ⟨(cornacchiaStep p r).snd, x', by nlinarith⟩

end CornacchiaPrime

/-- Class-number-`2` obstruction at `(p, d) = (7, 5)`: `7 ∣ 3² + 5` yet `x² + 5 y² = 7` has no
solution and `cornacchia 7 5 3 = none`. -/
theorem cornacchia_seven_five_counterexample :
    7 ∣ 3 ^ 2 + 5 ∧ cornacchia 7 5 3 = none ∧ ¬ ∃ x y : ℕ, x ^ 2 + 5 * y ^ 2 = 7 := by
  have hstep : cornacchiaStep 7 3 = (1, 2) := by
    unfold cornacchiaStep
    rw [cornacchiaLoop, dite_eq_left (by decide)]
    rw [cornacchiaLoop, dite_eq_right (by decide)]
  have hnone : cornacchia 7 5 3 = none := by
    unfold cornacchia
    rw [hstep]
    exact ite_eq_right (by decide)
  refine ⟨by decide, hnone, ?_⟩
  rintro ⟨x, y, hxy⟩
  have hy : y ≤ 1 := by nlinarith
  have hx : x ≤ 2 := by nlinarith
  interval_cases y <;> interval_cases x <;> omega

/-! ### Exact prime representations `x² + d y² = p` for `d ∈ {1, 2, 3}` -/

private theorem exists_sq_eq_neg_three_zmod {p : ℕ} (hp : p.Prime) (hp3mod : p % 3 = 1) :
    ∃ r : ZMod p, r ^ 2 = -(3 : ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h3div : 3 / 2 * (p / 2) = p / 2 := by omega
  have hsq : (-1 : ℤ) ^ (p / 2) * (-1) ^ (3 / 2 * (p / 2)) = 1 := by
    rw [h3div, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have hpmod3 : (p : ℤ) % (3 : ℕ) = 1 := by exact_mod_cast hp3mod
  have hleg : legendreSym p (-3) = 1 :=
    calc
      legendreSym p (-3) = ZMod.χ₄ p * legendreSym p (3 : ℕ) := legendreSym.at_neg hp2 3
      _ = (-1 : ℤ) ^ (p / 2) * ((-1) ^ (3 / 2 * (p / 2)) * legendreSym 3 p) := by
          rw [ZMod.χ₄_eq_neg_one_pow hp_odd,
            legendreSym.quadratic_reciprocity' (p := 3) (q := p) (by decide) hp2]
      _ = ((-1 : ℤ) ^ (p / 2) * (-1) ^ (3 / 2 * (p / 2))) * legendreSym 3 p := by ring
      _ = legendreSym 3 p := by rw [hsq, one_mul]
      _ = legendreSym 3 ((p : ℤ) % (3 : ℕ)) := legendreSym.mod 3 p
      _ = 1 := by rw [hpmod3, legendreSym.at_one]
  have hm3_ne : ((-3 : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_neg, neg_ne_zero]
    exact mod_cast ZMod.prime_ne_zero p 3 hp3
  obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff p hm3_ne).mp hleg
  exact ⟨r, (sq r).trans (hr.symm.trans (by norm_num))⟩

private theorem prime_sq_add_mul_sq_unique {p d x₁ y₁ x₂ y₂ : ℕ} (hp : p.Prime)
    (hd1 : 1 ≤ d) (hdp : d < p) (h1 : x₁ ^ 2 + d * y₁ ^ 2 = p) (h2 : x₂ ^ 2 + d * y₂ ^ 2 = p) :
    (x₁ = x₂ ∧ y₁ = y₂) ∨ (d = 1 ∧ x₁ = y₂ ∧ y₁ = x₂) := by
  -- Cross-multiply the two representations to force `p ∣ (x₁ y₂ - x₂ y₁)(x₁ y₂ + x₂ y₁)`.
  obtain ⟨hx₁1, hy₁1⟩ := prime_sol_pos hp hd1 hdp h1
  obtain ⟨hx₂1, hy₂1⟩ := prime_sol_pos hp hd1 hdp h2
  have hlt1 : x₁ * y₂ < p := nat_mul_lt_of_sq_lt (by nlinarith) (by nlinarith)
  have hlt2 : x₂ * y₁ < p := nat_mul_lt_of_sq_lt (by nlinarith) (by nlinarith)
  have hdvd : (p : ℤ) ∣ ((x₁ : ℤ) * (y₂ : ℤ) - (x₂ : ℤ) * (y₁ : ℤ)) *
      ((x₁ : ℤ) * (y₂ : ℤ) + (x₂ : ℤ) * (y₁ : ℤ)) := by
    have h1Z : (x₁ : ℤ) ^ 2 + (d : ℤ) * (y₁ : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h1
    have h2Z : (x₂ : ℤ) ^ 2 + (d : ℤ) * (y₂ : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h2
    refine ⟨(y₂ : ℤ) ^ 2 - (y₁ : ℤ) ^ 2, ?_⟩
    linear_combination (y₂ : ℤ) ^ 2 * h1Z - (y₁ : ℤ) ^ 2 * h2Z
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd with hsub | hadd
  · -- Branch 1: `p ∣ x₁ y₂ - x₂ y₁` forces `x₁ y₂ = x₂ y₁`, hence `(x₁, y₁) = (x₂, y₂)`.
    left
    rcases hsub with ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    have heq : x₁ * y₂ = x₂ * y₁ := by exact_mod_cast (by nlinarith : (x₁ : ℤ) * y₂ = x₂ * y₁)
    have hmul : p * y₂ ^ 2 = p * y₁ ^ 2 := by
      calc
        p * y₂ ^ 2 = (x₁ ^ 2 + d * y₁ ^ 2) * y₂ ^ 2 := by rw [h1]
        _ = (x₁ * y₂) ^ 2 + d * y₁ ^ 2 * y₂ ^ 2 := by ring
        _ = (x₂ * y₁) ^ 2 + d * y₁ ^ 2 * y₂ ^ 2 := by rw [heq]
        _ = (x₂ ^ 2 + d * y₂ ^ 2) * y₁ ^ 2 := by ring
        _ = p * y₁ ^ 2 := by rw [h2]
    have hy_eq : y₁ = y₂ :=
      Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.mul_left_cancel (by omega) hmul).symm
    rw [hy_eq] at h1
    exact ⟨Nat.pow_left_injective (by decide : 2 ≠ 0) (by omega : x₁ ^ 2 = x₂ ^ 2), hy_eq⟩
  · -- Branch 2: `p ∣ x₁ y₂ + x₂ y₁` forces `x₁ y₂ + x₂ y₁ = p`, which forces `d = 1` and swap.
    right
    rcases hadd with ⟨k, hk⟩
    have hk1 : k = 1 := by nlinarith
    have hsum : x₁ * y₂ + x₂ * y₁ = p := by
      exact_mod_cast (by nlinarith : (x₁ : ℤ) * y₂ + x₂ * y₁ = p)
    have hbrah : (p : ℤ) ^ 2 = ((x₁ : ℤ) * (x₂ : ℤ) - (d : ℤ) * (y₁ : ℤ) * (y₂ : ℤ)) ^ 2 +
        (d : ℤ) * (p : ℤ) ^ 2 := by
      have h1Z : (x₁ : ℤ) ^ 2 + (d : ℤ) * (y₁ : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h1
      have h := brahmagupta_mul_eq h2 (by linarith only [hsum] : x₁ * y₂ + y₁ * x₂ = p)
      rwa [h1Z, ← sq] at h
    have hd_eq : d = 1 := by
      have hge : (d : ℤ) * (p : ℤ) ^ 2 ≤ (p : ℤ) ^ 2 := by
        nlinarith [sq_nonneg ((x₁ : ℤ) * (x₂ : ℤ) - (d : ℤ) * (y₁ : ℤ) * (y₂ : ℤ))]
      have hp_pos : (0 : ℤ) < (p : ℤ) := by
        have := hp.two_le
        omega
      have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
      have hd_le : (d : ℤ) ≤ 1 := by nlinarith
      omega
    rw [hd_eq, one_mul] at h1 h2
    have hsq0 : ((x₁ : ℤ) - (y₂ : ℤ)) ^ 2 + ((y₁ : ℤ) - (x₂ : ℤ)) ^ 2 = 0 := by
      have h1Z : (x₁ : ℤ) ^ 2 + (y₁ : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h1
      have h2Z : (x₂ : ℤ) ^ 2 + (y₂ : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h2
      have hsZ : (x₁ : ℤ) * (y₂ : ℤ) + (x₂ : ℤ) * (y₁ : ℤ) = (p : ℤ) := by exact_mod_cast hsum
      linear_combination h1Z + h2Z - 2 * hsZ
    have hsq1 : ((x₁ : ℤ) - (y₂ : ℤ)) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((x₁ : ℤ) - (y₂ : ℤ)), sq_nonneg ((y₁ : ℤ) - (x₂ : ℤ))]
    have hsq2 : ((y₁ : ℤ) - (x₂ : ℤ)) ^ 2 = 0 := by linarith
    have hx1y2 : (x₁ : ℤ) - (y₂ : ℤ) = 0 := sq_eq_zero_iff.mp hsq1
    have hy1x2 : (y₁ : ℤ) - (x₂ : ℤ) = 0 := sq_eq_zero_iff.mp hsq2
    exact ⟨hd_eq, by omega, by omega⟩

private theorem exists_prime_rep_of_zmod_root {p d : ℕ} (hp : p.Prime) (hd1 : 1 ≤ d)
    (hd3 : d ≤ 3) (hdp : d < p) (hroot : ∃ r : ZMod p, r ^ 2 = -(d : ZMod p)) :
    ∃ x y : ℕ, x ^ 2 + d * y ^ 2 = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨rZ, hrZ⟩ := hroot
  set r : ℕ := rZ.val
  have hr_cast : (r : ZMod p) = rZ := ZMod.natCast_zmod_val rZ
  have hdvd : p ∣ r ^ 2 + d := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hr_cast, hrZ]
    ring
  exact ⟨(cornacchiaStep p r).fst, (cornacchiaStep p r).snd,
    cornacchiaStep_spec_of_le_three hp hd1 hd3 hdp (ZMod.val_lt rZ) hdvd⟩

/-- Fermat's two-square `iff` with swap uniqueness: `p = x² + y² ↔ p = 2 ∨ p % 4 = 1`. -/
theorem prime_eq_sq_add_sq_iff_and_unique {p : ℕ} (hp : p.Prime) :
    ((∃ x y : ℕ, x ^ 2 + y ^ 2 = p) ↔ p = 2 ∨ p % 4 = 1) ∧
    ∀ x₁ y₁ x₂ y₂ : ℕ, x₁ ^ 2 + y₁ ^ 2 = p → x₂ ^ 2 + y₂ ^ 2 = p →
      (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
  constructor
  · constructor
    · rintro ⟨x, y, hxy⟩
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · right
        have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
        have hx2m := sq_mod_four x
        have hy2m := sq_mod_four y
        omega
    · rintro (rfl | hp4)
      · exact ⟨1, 1, by norm_num⟩
      · have : Fact p.Prime := ⟨hp⟩
        obtain ⟨r, hr⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
        obtain ⟨x, y, hxy⟩ := exists_prime_rep_of_zmod_root hp le_rfl (by decide) hp.one_lt
          ⟨r, by rw [sq, ← hr, Nat.cast_one]⟩
        exact ⟨x, y, by simpa only [one_mul] using hxy⟩
  · intro x₁ y₁ x₂ y₂ h1 h2
    have h1' : x₁ ^ 2 + 1 * y₁ ^ 2 = p := by simpa only [one_mul] using h1
    have h2' : x₂ ^ 2 + 1 * y₂ ^ 2 = p := by simpa only [one_mul] using h2
    rcases prime_sq_add_mul_sq_unique hp le_rfl hp.one_lt h1' h2' with h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h

/-- `p = x² + 2 y² ↔ p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3`, with strict uniqueness in `ℕ × ℕ`. -/
theorem prime_eq_sq_add_two_mul_sq_iff_and_unique {p : ℕ} (hp : p.Prime) :
    ((∃ x y : ℕ, x ^ 2 + 2 * y ^ 2 = p) ↔ p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3) ∧
    ∀ x₁ y₁ x₂ y₂ : ℕ, x₁ ^ 2 + 2 * y₁ ^ 2 = p → x₂ ^ 2 + 2 * y₂ ^ 2 = p →
      x₁ = x₂ ∧ y₁ = y₂ := by
  have hp2_le := hp.two_le
  constructor
  · constructor
    · rintro ⟨x, y, hxy⟩
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · right
        have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
        have hy2m := sq_mod_four y
        have hx2mod := sq_mod_eight x
        have hy2mod : (2 * y ^ 2) % 8 = 0 ∨ (2 * y ^ 2) % 8 = 2 := by omega
        omega
    · rintro (rfl | hp8)
      · exact ⟨0, 1, by norm_num⟩
      · have : Fact p.Prime := ⟨hp⟩
        obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_two_iff (by omega : p ≠ 2)).mpr hp8
        exact exists_prime_rep_of_zmod_root hp (by decide) (by decide) (by omega)
          ⟨r, (sq r).trans (hr.symm.trans (by norm_num))⟩
  · intro x₁ y₁ x₂ y₂ h1 h2
    by_cases hp2 : p = 2
    · rw [hp2] at h1 h2
      have : y₁ ≤ 1 := by nlinarith
      have : y₂ ≤ 1 := by nlinarith
      have : x₁ ≤ 1 := by nlinarith
      have : x₂ ≤ 1 := by nlinarith
      interval_cases y₁ <;> interval_cases y₂ <;> interval_cases x₁ <;> interval_cases x₂ <;> omega
    · rcases prime_sq_add_mul_sq_unique hp (by decide) (by omega) h1 h2 with h | ⟨hd1, _⟩
      · exact h
      · omega

/-- `p = x² + 3 y² ↔ p = 3 ∨ p % 3 = 1`, with strict uniqueness in `ℕ × ℕ`. -/
theorem prime_eq_sq_add_three_mul_sq_iff_and_unique {p : ℕ} (hp : p.Prime) :
    ((∃ x y : ℕ, x ^ 2 + 3 * y ^ 2 = p) ↔ p = 3 ∨ p % 3 = 1) ∧
    ∀ x₁ y₁ x₂ y₂ : ℕ, x₁ ^ 2 + 3 * y₁ ^ 2 = p → x₂ ^ 2 + 3 * y₂ ^ 2 = p →
      x₁ = x₂ ∧ y₁ = y₂ := by
  have hp2_le := hp.two_le
  constructor
  · constructor
    · rintro ⟨x, y, hxy⟩
      by_cases hp3 : p = 3
      · exact Or.inl hp3
      · right
        have hndvd : p % 3 ≠ 0 := by
          intro h0
          rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3
          · omega
          · exact hp3 h3.symm
        have hx2m := sq_mod_three x
        omega
    · rintro (rfl | hp3mod)
      · exact ⟨0, 1, by norm_num⟩
      · exact exists_prime_rep_of_zmod_root hp (by decide) le_rfl (by omega)
          (exists_sq_eq_neg_three_zmod hp hp3mod)
  · intro x₁ y₁ x₂ y₂ h1 h2
    by_cases h3p : 3 < p
    · rcases prime_sq_add_mul_sq_unique hp (by decide) h3p h1 h2 with h | ⟨hd1, _⟩
      · exact h
      · omega
    · have hp_cases : p = 2 ∨ p = 3 := by omega
      rcases hp_cases with rfl | rfl <;>
        · have : y₁ ≤ 1 := by nlinarith
          have : y₂ ≤ 1 := by nlinarith
          have : x₁ ≤ 1 := by nlinarith
          have : x₂ ≤ 1 := by nlinarith
          interval_cases y₁ <;> interval_cases y₂ <;> interval_cases x₁ <;>
            interval_cases x₂ <;> omega

end Cslib.NumberTheory.QuadraticFormsAndFourSquares
