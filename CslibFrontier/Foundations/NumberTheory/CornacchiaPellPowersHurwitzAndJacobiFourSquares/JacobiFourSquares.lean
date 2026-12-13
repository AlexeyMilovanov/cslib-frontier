/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Foundations.NumberTheory.CornacchiaPellPowersHurwitzAndJacobiFourSquares.HurwitzModPrime
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Jacobi's Exact Four-Square Counting Formula

Computable (`0` `noncomputable` public definitions) formalization of C. G. J. Jacobi's (1829) exact
four-square counting formula `r₄(n) = 8 ∑_{d ∣ n, ¬ 4 ∣ d} d`, with a zero-`Real`, zero-`Complex`
public import closure:

* Computable `Finset` of signed integer four-square representations `fourSquareReps n` and exact
  count `fourSquareCount n = r₄(n)` with base value `fourSquareCount_zero`.
* Exact odd formula `fourSquareCount_odd` (`r₄(u) = 8 σ₁(u)`), even formula
  `fourSquareCount_two_pow_mul_odd` (`r₄(2^k · u) = 24 σ₁(u)`), unified formula
  `jacobi_fourSquareCount`, and coprime multiplicativity `fourSquareCount_coprime_mul`.

## Main definitions

* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareReps`: computable `Finset` of signed
  integer solutions `a² + b² + c² + d² = n`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareCount`: Jacobi's counting function
  `r₄(n) = (fourSquareReps n).card`.

## Main results

* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.mem_fourSquareReps_iff`: membership
  characterization of `fourSquareReps n`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareCount_zero`: base value `r₄(0) = 1`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareCount_odd`: `r₄(n) = 8 σ₁(n)` for
  odd `n`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareCount_two_pow_mul_odd`:
  `r₄(2^k · u) = 24 σ₁(u)` for `k ≥ 1` and odd `u`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.jacobi_fourSquareCount`: Jacobi's exact formula
  `r₄(n) = 8 ∑_{d ∣ n, ¬ 4 ∣ d} d` for all `n ≥ 1`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareCount_coprime_mul`: coprime
  multiplicativity `r₄(m n) · 8 = r₄(m) · r₄(n)`.

## Implementation notes

The proof counts Hurwitz quaternions of norm `n` (`hurwitzNormSet n`):
1. For odd `u`, each norm-`u` Hurwitz quaternion has exactly `8` of the `24` right unit multiples
   lying in the Lipschitz subring, yielding `|hurwitzNormSet u| = 3 * r₄(u)`.
2. For even `2 * m`, every norm-`(2 * m)` Hurwitz quaternion is Lipschitz and right multiplication
   by `1 + 𝐢` gives `|hurwitzNormSet (2^k * u)| = |hurwitzNormSet u|`.
3. For odd primes `p ∤ m`, the mod-`p` splitting `hurwitzPhi` and its `p + 1` norm-`p` left ideals
   from `HurwitzModPrime` yield the Hecke-type prime-power recurrence, giving
   `|hurwitzNormSet u| = 24 σ₁(u)` by strong induction on odd `u`.

`HurwitzQuaternions` and `HurwitzModPrime` are private proof imports so the public import closure
depends only on elementary `ℕ`/`ℤ`/`Finset` APIs. For qualitative four-square existence (Lagrange's
four-square theorem), Mathlib already provides `Nat.sum_four_squares`.

## References

* C. G. J. Jacobi, *Fundamenta Nova Theoriae Functionum Ellipticarum*, Borntraeger, Königsberg,
  1829, §§40, 65–66.
* A. Hurwitz, *Ueber die Zahlentheorie der Quaternionen*, Nachr. Ges. Wiss. Göttingen Math.-Phys.
  Kl. (1896), 313–340.
-/

namespace Cslib.NumberTheory.QuadraticFormsAndFourSquares

open scoped BigOperators

public section

/-! ### Signed four-square representations and Hurwitz norm sets -/

/-- Computable `Finset` of all signed integer four-square representations
`a² + b² + c² + d² = n`. -/
@[expose] def fourSquareReps (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  let B : Finset ℤ := Finset.Icc (-(Nat.sqrt n : ℤ)) (Nat.sqrt n : ℤ)
  ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
    (fun ((a, b), (c, d)) => a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (n : ℤ))
    |>.image fun ((a, b), (c, d)) => (a, b, c, d)

private theorem int_mem_Icc_sqrt_of_sq_le {n : ℕ} (t : ℤ) (ht : t ^ 2 ≤ (n : ℤ)) :
    -(Nat.sqrt n : ℤ) ≤ t ∧ t ≤ (Nat.sqrt n : ℤ) := by
  have htN : t.natAbs ^ 2 ≤ n := by
    rw [← Int.natAbs_sq t] at ht
    exact_mod_cast ht
  have hsq : t.natAbs ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa only [sq] using htN)
  omega

/-- Exact membership characterization of `fourSquareReps n`. -/
theorem mem_fourSquareReps_iff {n : ℕ} {q : ℤ × ℤ × ℤ × ℤ} :
    q ∈ fourSquareReps n ↔
      let (a, b, c, d) := q
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (n : ℤ) := by
  rcases q with ⟨a₀, b₀, c₀, d₀⟩
  unfold fourSquareReps
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨_, heq⟩, hpair⟩
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl, rfl, rfl⟩
    exact heq
  · intro heq
    have h1 := int_mem_Icc_sqrt_of_sq_le a₀
      (by nlinarith only [heq, sq_nonneg b₀, sq_nonneg c₀, sq_nonneg d₀])
    have h2 := int_mem_Icc_sqrt_of_sq_le b₀
      (by nlinarith only [heq, sq_nonneg a₀, sq_nonneg c₀, sq_nonneg d₀])
    have h3 := int_mem_Icc_sqrt_of_sq_le c₀
      (by nlinarith only [heq, sq_nonneg a₀, sq_nonneg b₀, sq_nonneg d₀])
    have h4 := int_mem_Icc_sqrt_of_sq_le d₀
      (by nlinarith only [heq, sq_nonneg a₀, sq_nonneg b₀, sq_nonneg c₀])
    exact ⟨((a₀, b₀), (c₀, d₀)), ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, heq⟩, rfl⟩

/-- Jacobi's four-square counting function
`r₄(n) = #{(a, b, c, d) ∈ ℤ⁴ | a² + b² + c² + d² = n}`. -/
@[expose] def fourSquareCount (n : ℕ) : ℕ :=
  (fourSquareReps n).card

/-- Base value `r₄(0) = 1`. -/
theorem fourSquareCount_zero : fourSquareCount 0 = 1 := by
  decide

end

private def hurwitzNormBox (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(Nat.sqrt (4 * n) : ℤ)) (Nat.sqrt (4 * n) : ℤ)

private def hurwitzNormSet (n : ℕ) : Finset HurwitzQuat :=
  (((hurwitzNormBox n ×ˢ hurwitzNormBox n) ×ˢ (hurwitzNormBox n ×ˢ hurwitzNormBox n)).filter
    fun ((s, x), (y, z)) =>
      s % 2 = x % 2 ∧ s % 2 = y % 2 ∧ s % 2 = z % 2 ∧
      s ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 4 * (n : ℤ)).attach.image
    fun ⟨((s, x), (y, z)), ht⟩ =>
      ⟨s, x, y, z,
        (Finset.mem_filter.mp ht).right.left,
        (Finset.mem_filter.mp ht).right.right.left,
        (Finset.mem_filter.mp ht).right.right.right.left⟩

private theorem mem_hurwitzNormSet_iff {n : ℕ} {q : HurwitzQuat} :
    q ∈ hurwitzNormSet n ↔ hurwitzNorm q = n := by
  unfold hurwitzNormSet
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨⟨⟨s, x⟩, ⟨y, z⟩⟩, ht, hq⟩
    have h4 := four_mul_hurwitzNorm q
    obtain ⟨hx, hy, hz, hsum⟩ := (Finset.mem_filter.mp ht).right
    rw [← hq] at h4 ⊢
    dsimp only at h4 ⊢
    have hnormZ : (hurwitzNorm ⟨s, x, y, z, hx, hy, hz⟩ : ℤ) = (n : ℤ) := by
      linarith only [h4, hsum]
    exact_mod_cast hnormZ
  · intro hn
    have h4 := four_mul_hurwitzNorm q
    rw [hn] at h4
    have h4cast : q.s ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2 = ((4 * n : ℕ) : ℤ) := by
      push_cast
      linarith only [h4]
    have h1 := int_mem_Icc_sqrt_of_sq_le q.s
      (by nlinarith only [h4cast, sq_nonneg q.x, sq_nonneg q.y, sq_nonneg q.z])
    have h2 := int_mem_Icc_sqrt_of_sq_le q.x
      (by nlinarith only [h4cast, sq_nonneg q.s, sq_nonneg q.y, sq_nonneg q.z])
    have h3 := int_mem_Icc_sqrt_of_sq_le q.y
      (by nlinarith only [h4cast, sq_nonneg q.s, sq_nonneg q.x, sq_nonneg q.z])
    have h4b := int_mem_Icc_sqrt_of_sq_le q.z
      (by nlinarith only [h4cast, sq_nonneg q.s, sq_nonneg q.x, sq_nonneg q.y])
    have ht : ((q.s, q.x), (q.y, q.z)) ∈
        ((hurwitzNormBox n ×ˢ hurwitzNormBox n) ×ˢ (hurwitzNormBox n ×ˢ hurwitzNormBox n)).filter
          fun ((s, x), (y, z)) =>
            s % 2 = x % 2 ∧ s % 2 = y % 2 ∧ s % 2 = z % 2 ∧
            s ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 4 * (n : ℤ) := by
      simp only [hurwitzNormBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4b⟩⟩, q.hx, q.hy, q.hz, h4.symm⟩
    exact ⟨((q.s, q.x), (q.y, q.z)), ht, HurwitzQuat.ext rfl rfl rfl rfl⟩

private theorem card_hurwitzNormSet_one : (hurwitzNormSet 1).card = 24 := by
  have heq : hurwitzNormSet 1 = hurwitzUnits := by
    ext q
    rw [mem_hurwitzNormSet_iff, card_hurwitzUnits_and_mem.right]
  rw [heq, card_hurwitzUnits_and_mem.left]

private theorem hurwitz_lipschitz_coords {q : HurwitzQuat} (hev : q.s % 2 = 0) :
    ∃ a b c d : ℤ, q.s = 2 * a ∧ q.x = 2 * b ∧ q.y = 2 * c ∧ q.z = 2 * d ∧
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (hurwitzNorm q : ℤ) := by
  have h4 := four_mul_hurwitzNorm q
  have hs : q.s = 2 * (q.s / 2) := by omega
  have hx : q.x = 2 * (q.x / 2) := by
    have := q.hx
    omega
  have hy : q.y = 2 * (q.y / 2) := by
    have := q.hy
    omega
  have hz : q.z = 2 * (q.z / 2) := by
    have := q.hz
    omega
  refine ⟨q.s / 2, q.x / 2, q.y / 2, q.z / 2, hs, hx, hy, hz, ?_⟩
  have hmul : 4 * ((q.s / 2) ^ 2 + (q.x / 2) ^ 2 + (q.y / 2) ^ 2 + (q.z / 2) ^ 2) =
      4 * (hurwitzNorm q : ℤ) := by
    calc
      4 * ((q.s / 2) ^ 2 + (q.x / 2) ^ 2 + (q.y / 2) ^ 2 + (q.z / 2) ^ 2)
        = (2 * (q.s / 2)) ^ 2 + (2 * (q.x / 2)) ^ 2 +
          (2 * (q.y / 2)) ^ 2 + (2 * (q.z / 2)) ^ 2 := by ring
      _ = q.s ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2 := by rw [← hs, ← hx, ← hy, ← hz]
      _ = 4 * (hurwitzNorm q : ℤ) := h4.symm
  linarith only [hmul]

private theorem card_lipschitz_eq_fourSquareCount (n : ℕ) :
    ((hurwitzNormSet n).filter fun q => q.s % 2 = 0).card = fourSquareCount n := by
  unfold fourSquareCount
  symm
  refine Finset.card_bij (fun (a, b, c, d) _ =>
    ⟨2 * a, 2 * b, 2 * c, 2 * d, by omega, by omega, by omega⟩) ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩ ht
    rw [mem_fourSquareReps_iff] at ht
    dsimp only at ht
    rw [Finset.mem_filter, mem_hurwitzNormSet_iff]
    refine ⟨?_, ?_⟩
    · have h4 := four_mul_hurwitzNorm ⟨2 * a, 2 * b, 2 * c, 2 * d, by omega, by omega, by omega⟩
      dsimp only at h4
      have hZ : (hurwitzNorm ⟨2 * a, 2 * b, 2 * c, 2 * d, by omega, by omega, by omega⟩ : ℤ) =
          (n : ℤ) := by linarith only [h4, ht]
      exact_mod_cast hZ
    · change (2 * a) % 2 = 0
      omega
  · rintro ⟨a₁, b₁, c₁, d₁⟩ _ ⟨a₂, b₂, c₂, d₂⟩ _ heq
    have hs : 2 * a₁ = 2 * a₂ := congrArg HurwitzQuat.s heq
    have hx : 2 * b₁ = 2 * b₂ := congrArg HurwitzQuat.x heq
    have hy : 2 * c₁ = 2 * c₂ := congrArg HurwitzQuat.y heq
    have hz : 2 * d₁ = 2 * d₂ := congrArg HurwitzQuat.z heq
    have ha : a₁ = a₂ := by omega
    have hb : b₁ = b₂ := by omega
    have hc : c₁ = c₂ := by omega
    have hd : d₁ = d₂ := by omega
    rw [ha, hb, hc, hd]
  · intro q hq
    rw [Finset.mem_filter, mem_hurwitzNormSet_iff] at hq
    obtain ⟨hn, hev⟩ := hq
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hsum⟩ := hurwitz_lipschitz_coords hev
    rw [hn] at hsum
    exact ⟨(a, b, c, d), mem_fourSquareReps_iff.mpr hsum,
      HurwitzQuat.ext ha.symm hb.symm hc.symm hd.symm⟩

/-! ### Odd-norm Lipschitz ratio (`3 : 1`) and factor-of-`2` invariance -/

private theorem hurwitz_unit_mul_mem {u v : HurwitzQuat} (hu : u ∈ hurwitzUnits)
    (hv : v ∈ hurwitzUnits) : u * v ∈ hurwitzUnits := by
  rw [card_hurwitzUnits_and_mem.right] at hu hv ⊢
  rw [hurwitzNorm_mul, hu, hv, mul_one]

private theorem hurwitz_unit_conj_mem {u : HurwitzQuat} (hu : u ∈ hurwitzUnits) :
    hurwitzConj u ∈ hurwitzUnits := by
  rw [card_hurwitzUnits_and_mem.right] at hu ⊢
  rw [hurwitzNorm_conj, hu]

private theorem card_units_making_lipschitz_of_odd {u : ℕ} (hu : Odd u) {q : HurwitzQuat}
    (hq : hurwitzNorm q = u) :
    (hurwitzUnits.filter fun v => (q * v).s % 2 = 0).card = 8 := by
  -- Phase 1: When `p` is already Lipschitz of odd norm, `p * v` is Lipschitz iff `v` is Lipschitz.
  have hlip_case : ∀ p : HurwitzQuat, hurwitzNorm p = u → p.s % 2 = 0 →
      (hurwitzUnits.filter fun v => (p * v).s % 2 = 0).card = 8 := by
    intro p hp hp_ev
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hsum_sq⟩ := hurwitz_lipschitz_coords hp_ev
    rw [hp] at hsum_sq
    have hsum_odd : (a + b + c + d) % 2 = 1 := by
      have hu_odd : (u : ℤ) % 2 = 1 := by
        rcases hu with ⟨k, rfl⟩
        push_cast
        omega
      have h1 := Int.sq_emod_two a
      have h2 := Int.sq_emod_two b
      have h3 := Int.sq_emod_two c
      have h4 := Int.sq_emod_two d
      omega
    have hfilt_eq : (hurwitzUnits.filter fun v => (p * v).s % 2 = 0) =
        hurwitzUnits.filter fun v => v.s % 2 = 0 := by
      ext v
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      have hmul_s := (two_mul_hurwitzMul p v).left
      rw [ha, hb, hc, hd] at hmul_s
      have hpv : (p * v).s = a * v.s - b * v.x - c * v.y - d * v.z := by linarith only [hmul_s]
      rw [hpv]
      set r := v.s % 2
      have hvs : v.s = 2 * (v.s / 2) + r := by omega
      have hvx : v.x = 2 * (v.x / 2) + r := by
        have := v.hx
        omega
      have hvy : v.y = 2 * (v.y / 2) + r := by
        have := v.hy
        omega
      have hvz : v.z = 2 * (v.z / 2) + r := by
        have := v.hz
        omega
      have hprod : a * v.s - b * v.x - c * v.y - d * v.z =
          2 * (a * (v.s / 2) - b * (v.x / 2) - c * (v.y / 2) - d * (v.z / 2) -
            r * (b + c + d)) + r * (a + b + c + d) := by
        conv_lhs => rw [hvs, hvx, hvy, hvz]
        ring
      have hr01 : r = 0 ∨ r = 1 := by omega
      rcases hr01 with hr | hr <;> rw [hr] at hprod ⊢ <;> omega
    rw [hfilt_eq]
    exact card_hurwitzUnits_even
  -- Phase 2: Any half-integer `q` becomes Lipschitz after right-multiplying by a suitable unit `w`.
  by_cases hq_ev : q.s % 2 = 0
  · exact hlip_case q hq hq_ev
  · have hq_odd : q.s % 2 = 1 := by omega
    set ex : ℤ := if q.x % 4 = q.s % 4 then 1 else -1
    set ey : ℤ := if q.y % 4 = q.s % 4 then 1 else -1
    set ez : ℤ := if q.z % 4 = q.s % 4 then 1 else -1
    have hsign : ∀ t : ℤ, (if t % 4 = q.s % 4 then (1 : ℤ) else -1) % 2 = 1 ∧
        (if t % 4 = q.s % 4 then (1 : ℤ) else -1) ^ 2 = 1 := fun _ => by split_ifs <;> decide
    have hex_par : ex % 2 = 1 := (hsign q.x).left
    have hey_par : ey % 2 = 1 := (hsign q.y).left
    have hez_par : ez % 2 = 1 := (hsign q.z).left
    set w0 : HurwitzQuat := ⟨1, ex, ey, ez, by omega, by omega, by omega⟩
    set w : HurwitzQuat := hurwitzConj w0
    have hw_norm : hurwitzNorm w = 1 := by
      rw [hurwitzNorm_conj]
      have h4 := four_mul_hurwitzNorm w0
      have hex2 : ex ^ 2 = 1 := (hsign q.x).right
      have hey2 : ey ^ 2 = 1 := (hsign q.y).right
      have hez2 : ez ^ 2 = 1 := (hsign q.z).right
      dsimp only [w0] at h4
      exact_mod_cast (by linarith only [h4, hex2, hey2, hez2] : (hurwitzNorm w0 : ℤ) = 1)
    have hw_mem : w ∈ hurwitzUnits := (card_hurwitzUnits_and_mem.right w).mpr hw_norm
    have hqw_ev : (q * w).s % 2 = 0 := by
      have hs := (two_mul_hurwitzMul q w).left
      dsimp only [w, hurwitzConj, w0] at hs
      have hmod4 : ∀ t : ℤ, t % 2 = 1 →
          (t * (if t % 4 = q.s % 4 then (1 : ℤ) else -1)) % 4 = q.s % 4 := fun t ht => by
        split_ifs with h4
        · rw [mul_one]
          exact h4
        · have ht4 : t % 4 = 1 ∨ t % 4 = 3 := by omega
          have hqs4 : q.s % 4 = 1 ∨ q.s % 4 = 3 := by omega
          omega
      have hx4 : (q.x * ex) % 4 = q.s % 4 := hmod4 q.x (q.hx.symm.trans hq_odd)
      have hy4 : (q.y * ey) % 4 = q.s % 4 := hmod4 q.y (q.hy.symm.trans hq_odd)
      have hz4 : (q.z * ez) % 4 = q.s % 4 := hmod4 q.z (q.hz.symm.trans hq_odd)
      have hsum : 2 * (q * w).s = q.s + q.x * ex + q.y * ey + q.z * ez := by
        dsimp only [w, hurwitzConj, w0]
        linarith only [hs]
      omega
    have hqw_norm : hurwitzNorm (q * w) = u := by rw [hurwitzNorm_mul, hq, hw_norm, mul_one]
    have hbij : (hurwitzUnits.filter fun v => (q * v).s % 2 = 0).card =
        (hurwitzUnits.filter fun v => ((q * w) * v).s % 2 = 0).card := by
      symm
      refine Finset.card_bij (fun v _ => w * v) ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_filter] at hv ⊢
        refine ⟨hurwitz_unit_mul_mem hw_mem hv.left, ?_⟩
        rw [← mul_assoc]
        exact hv.right
      · intro v₁ _ v₂ _ heq
        have hw_ne : w ≠ 0 := fun h0 => by
          rw [h0, (hurwitzNorm_eq_zero_iff 0).mpr rfl] at hw_norm
          omega
        exact hurwitz_mul_left_cancel hw_ne heq
      · intro v hv
        rw [Finset.mem_filter] at hv
        refine ⟨hurwitzConj w * v, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨hurwitz_unit_mul_mem (hurwitz_unit_conj_mem hw_mem) hv.left, ?_⟩
          have hmul : (q * w) * (hurwitzConj w * v) = q * v := by
            calc
              (q * w) * (hurwitzConj w * v) = q * ((w * hurwitzConj w) * v) := by
                rw [mul_assoc, mul_assoc]
              _ = q * ((1 : ℕ) * v) := by rw [hurwitz_mul_conj, hw_norm]
              _ = q * v := by rw [Nat.cast_one, one_mul]
          rw [hmul]
          exact hv.right
        · calc
            w * (hurwitzConj w * v) = (w * hurwitzConj w) * v := (mul_assoc _ _ _).symm
            _ = ((1 : ℕ) : HurwitzQuat) * v := by rw [hurwitz_mul_conj, hw_norm]
            _ = v := by rw [Nat.cast_one, one_mul]
    rw [hbij]
    exact hlip_case (q * w) hqw_norm hqw_ev

private theorem card_hurwitzNormSet_odd_eq_three_mul {u : ℕ} (hu : Odd u) :
    (hurwitzNormSet u).card = 3 * fourSquareCount u := by
  -- Double-count pairs `(q, v) ∈ hurwitzNormSet u × hurwitzUnits` with `q * v` Lipschitz.
  set P : Finset (HurwitzQuat × HurwitzQuat) :=
    (hurwitzNormSet u ×ˢ hurwitzUnits).filter fun p => (p.fst * p.snd).s % 2 = 0
  have hway1 : P.card = 24 * fourSquareCount u := by
    have hbij : P.card =
        (((hurwitzNormSet u).filter fun q => q.s % 2 = 0) ×ˢ hurwitzUnits).card := by
      refine Finset.card_bij (fun p _ => (p.fst * p.snd, p.snd)) ?_ ?_ ?_
      · intro p hp
        dsimp only [P] at hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        obtain ⟨⟨hp1, hp2⟩, hmul⟩ := hp
        rw [Finset.mem_product, Finset.mem_filter, mem_hurwitzNormSet_iff]
        have hq : hurwitzNorm p.fst = u := mem_hurwitzNormSet_iff.mp hp1
        have hv : hurwitzNorm p.snd = 1 := (card_hurwitzUnits_and_mem.right p.snd).mp hp2
        exact ⟨⟨by rw [hurwitzNorm_mul, hq, hv, mul_one], hmul⟩, hp2⟩
      · intro p₁ hp₁ p₂ _ heq
        dsimp only [P] at hp₁
        rw [Finset.mem_filter, Finset.mem_product] at hp₁
        obtain ⟨⟨_, hv1⟩, _⟩ := hp₁
        rcases Prod.mk.inj heq with ⟨hmul_eq, hv_eq⟩
        rw [← hv_eq] at hmul_eq
        have hv_ne : p₁.snd ≠ 0 := by
          intro h0
          have h1 := (card_hurwitzUnits_and_mem.right p₁.snd).mp hv1
          rw [h0, (hurwitzNorm_eq_zero_iff 0).mpr rfl] at h1
          omega
        exact Prod.ext (hurwitz_mul_right_cancel hv_ne hmul_eq) hv_eq
      · intro r hr
        rw [Finset.mem_product, Finset.mem_filter, mem_hurwitzNormSet_iff] at hr
        obtain ⟨⟨hrn, hrev⟩, hr2⟩ := hr
        have hv_norm : hurwitzNorm r.snd = 1 := (card_hurwitzUnits_and_mem.right r.snd).mp hr2
        refine ⟨(r.fst * hurwitzConj r.snd, r.snd), ?_, ?_⟩
        · dsimp only [P]
          rw [Finset.mem_filter, Finset.mem_product, mem_hurwitzNormSet_iff]
          have hmul : (r.fst * hurwitzConj r.snd) * r.snd = r.fst := by
            rw [mul_assoc, hurwitz_conj_mul, hv_norm, Nat.cast_one, mul_one]
          refine ⟨⟨by rw [hurwitzNorm_mul, hurwitzNorm_conj, hrn, hv_norm, mul_one], hr2⟩, ?_⟩
          rw [hmul]
          exact hrev
        · apply Prod.ext
          · dsimp only
            rw [mul_assoc, hurwitz_conj_mul, hv_norm, Nat.cast_one, mul_one]
          · rfl
    rw [hbij, Finset.card_product, card_lipschitz_eq_fourSquareCount,
      card_hurwitzUnits_and_mem.left, mul_comm]
  have hway2 : P.card = 8 * (hurwitzNormSet u).card := by
    have hbi : P = (hurwitzNormSet u).biUnion fun q =>
        (hurwitzUnits.filter fun v => (q * v).s % 2 = 0).image fun v => (q, v) := by
      ext ⟨q, v⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨hq, hv⟩, hmul⟩
        exact ⟨q, hq, v, ⟨hv, hmul⟩, rfl⟩
      · rintro ⟨q', hq', v', ⟨hv', hmul'⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨hq', hv'⟩, hmul'⟩
    have hdisj : Set.PairwiseDisjoint (↑(hurwitzNormSet u))
        (fun q => (hurwitzUnits.filter fun v => (q * v).s % 2 = 0).image fun v => (q, v)) := by
      intro q₁ _ q₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
      rcases Finset.mem_image.mp hp₁ with ⟨v₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨v₂, _, h2⟩
      exact hne (congrArg Prod.fst h2).symm
    have hsum : P.card = ∑ q ∈ hurwitzNormSet u,
        (hurwitzUnits.filter fun v => (q * v).s % 2 = 0).card := by
      rw [hbi, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun q _ =>
        Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.snd h
    rw [hsum]
    have hconst : ∑ q ∈ hurwitzNormSet u,
        (hurwitzUnits.filter fun v => (q * v).s % 2 = 0).card =
        ∑ _q ∈ hurwitzNormSet u, 8 :=
      Finset.sum_congr rfl fun q hq =>
        card_units_making_lipschitz_of_odd hu (mem_hurwitzNormSet_iff.mp hq)
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private theorem fourSquareCount_two_mul_eq_card_hurwitzNormSet (m : ℕ) :
    fourSquareCount (2 * m) = (hurwitzNormSet (2 * m)).card := by
  -- Every norm-`(2 * m)` Hurwitz quaternion is Lipschitz, as four odd squares sum to `4 (mod 8)`.
  rw [← card_lipschitz_eq_fourSquareCount (2 * m)]
  congr 1
  ext q
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro hq
  have hn := mem_hurwitzNormSet_iff.mp hq
  have h4 := four_mul_hurwitzNorm q
  rw [hn] at h4
  by_contra hne
  have hodd : q.s % 2 = 1 := by omega
  have hsq8 : ∀ t : ℤ, t % 2 = 1 → t ^ 2 % 8 = 1 := fun t ht => by
    have hmod : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by omega
    rw [sq, Int.mul_emod]
    rcases hmod with h | h | h | h <;> rw [h] <;> decide
  have h1 := hsq8 q.s hodd
  have h2 := hsq8 q.x (q.hx.symm.trans hodd)
  have h3 := hsq8 q.y (q.hy.symm.trans hodd)
  have h4' := hsq8 q.z (q.hz.symm.trans hodd)
  have h8m : (4 * ((2 * m : ℕ) : ℤ)) % 8 = 0 := by
    push_cast
    omega
  omega

private theorem card_hurwitzNormSet_two_mul (m : ℕ) :
    (hurwitzNormSet (2 * m)).card = (hurwitzNormSet m).card := by
  -- Right multiplication by `1 + 𝐢` (norm `2`) bijects `hurwitzNormSet m` to `hurwitzNormSet (2m)`.
  set pi2 : HurwitzQuat := ⟨2, 2, 0, 0, rfl, rfl, rfl⟩
  have hpi2_norm : hurwitzNorm pi2 = 2 := by decide
  have hpi2_ne : pi2 ≠ 0 := by
    intro h0
    rw [h0, (hurwitzNorm_eq_zero_iff 0).mpr rfl] at hpi2_norm
    omega
  symm
  refine Finset.card_bij (fun q _ => q * pi2) ?_ ?_ ?_
  · intro q hq
    rw [mem_hurwitzNormSet_iff] at hq ⊢
    rw [hurwitzNorm_mul, hq, hpi2_norm, mul_comm]
  · intro q₁ _ q₂ _ heq
    exact hurwitz_mul_right_cancel hpi2_ne heq
  · intro q' hq'
    have hq'_ev : q'.s % 2 = 0 := by
      have hcard := fourSquareCount_two_mul_eq_card_hurwitzNormSet m
      rw [← card_lipschitz_eq_fourSquareCount (2 * m)] at hcard
      have hsub : (hurwitzNormSet (2 * m)).filter (fun q => q.s % 2 = 0) ⊆
          hurwitzNormSet (2 * m) := Finset.filter_subset _ _
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      rw [← heq, Finset.mem_filter] at hq'
      exact hq'.right
    have hn' := mem_hurwitzNormSet_iff.mp hq'
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hsum_sq⟩ := hurwitz_lipschitz_coords hq'_ev
    rw [hn'] at hsum_sq
    have hsq_even : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 2 = 0 := by
      push_cast at hsum_sq
      omega
    have hpar_abcd : (a + b + c + d) % 2 = 0 := by
      have h1 := Int.sq_emod_two a
      have h2 := Int.sq_emod_two b
      have h3 := Int.sq_emod_two c
      have h4 := Int.sq_emod_two d
      omega
    set q : HurwitzQuat := ⟨a + b, b - a, c - d, c + d, by omega, by omega, by omega⟩
    have hmul : q * pi2 = q' := by
      obtain ⟨hs, hx, hy, hz⟩ := two_mul_hurwitzMul q pi2
      dsimp only [q, pi2] at hs hx hy hz
      exact HurwitzQuat.ext (by linarith only [hs, ha]) (by linarith only [hx, hb])
        (by linarith only [hy, hc]) (by linarith only [hz, hd])
    have hq_norm : hurwitzNorm q = m := by
      have h2 := hurwitzNorm_mul q pi2
      rw [hmul, hn', hpi2_norm] at h2
      omega
    exact ⟨q, mem_hurwitzNormSet_iff.mpr hq_norm, hmul⟩

private theorem card_hurwitzNormSet_two_pow_mul (k u : ℕ) :
    (hurwitzNormSet (2 ^ k * u)).card = (hurwitzNormSet u).card := by
  induction k with
  | zero => rw [pow_zero, one_mul]
  | succ k ih =>
    have h1 : 2 ^ (k + 1) * u = 2 * (2 ^ k * u) := by ring
    rw [h1, card_hurwitzNormSet_two_mul _, ih]

/-! ### Prime-power recurrence and divisor-sum formula for odd norms -/

section PrimePowerRecurrence

variable {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {ca cb : ZMod p} (hcab : ca ^ 2 + cb ^ 2 = -1)

private theorem card_hurwitzNormSet_div_step {m : ℕ} (hpm : ¬ p ∣ m) (t : ℕ) (ht1 : 1 ≤ t) :
    ((hurwitzNormSet (m * p ^ t)).filter
      fun q => hurwitzPhi hp hp2 hcab q = 0).card =
    if 2 ≤ t then (hurwitzNormSet (m * p ^ (t - 2))).card else 0 := by
  have hp_ne_q : (p : HurwitzQuat) ≠ 0 := hurwitz_natCast_ne_zero hp.ne_zero
  have hp_norm := hurwitzNorm_natCast p
  split_ifs with ht2
  · symm
    refine Finset.card_bij (fun r _ => (p : HurwitzQuat) * r) ?_ ?_ ?_
    · intro r hr
      rw [mem_hurwitzNormSet_iff] at hr
      rw [Finset.mem_filter, mem_hurwitzNormSet_iff, hurwitzPhi_eq_zero_iff hp hp2 hcab]
      refine ⟨?_, ⟨r, rfl⟩⟩
      rw [hurwitzNorm_mul, hp_norm, hr]
      have hpow : p ^ t = p ^ 2 * p ^ (t - 2) := by
        rw [← pow_add, Nat.add_sub_of_le ht2]
      rw [hpow]
      ring
    · intro r₁ _ r₂ _ heq
      exact hurwitz_mul_left_cancel hp_ne_q heq
    · intro q hq
      rw [Finset.mem_filter, mem_hurwitzNormSet_iff, hurwitzPhi_eq_zero_iff hp hp2 hcab] at hq
      obtain ⟨hqn, r, rfl⟩ := hq
      rw [hurwitzNorm_mul, hp_norm] at hqn
      have hpow : m * p ^ t = p ^ 2 * (m * p ^ (t - 2)) := by
        have hsub : p ^ t = p ^ 2 * p ^ (t - 2) := by rw [← pow_add, Nat.add_sub_of_le ht2]
        rw [hsub]
        ring
      rw [hpow] at hqn
      exact ⟨r, mem_hurwitzNormSet_iff.mpr (Nat.mul_left_cancel (pow_pos hp.pos 2) hqn), rfl⟩
  · have ht_eq : t = 1 := by omega
    rw [Finset.card_eq_zero]
    ext q
    simp only [Finset.notMem_empty, iff_false]
    intro hq
    rw [Finset.mem_filter, mem_hurwitzNormSet_iff, hurwitzPhi_eq_zero_iff hp hp2 hcab] at hq
    obtain ⟨hqn, r, rfl⟩ := hq
    rw [ht_eq, pow_one, hurwitzNorm_mul, hp_norm] at hqn
    have hpm' : p * hurwitzNorm r = m :=
      Nat.mul_left_cancel hp.pos (by linarith only [hqn] : p * (p * hurwitzNorm r) = p * m)
    exact hpm ⟨hurwitzNorm r, hpm'.symm⟩

private theorem card_hurwitzNormSet_prim_fiber {m : ℕ} (hpm : ¬ p ∣ m)
    {π : HurwitzQuat} (hπ_norm : hurwitzNorm π = p) (t : ℕ) (ht1 : 1 ≤ t) :
    ((hurwitzNormSet (m * p ^ (t - 1))).filter
      fun r => hurwitzPhi hp hp2 hcab (r * π) ≠ 0).card =
    (hurwitzNormSet (m * p ^ (t - 1))).card -
      if 2 ≤ t then (hurwitzNormSet (m * p ^ (t - 2))).card else 0 := by
  have hconj_ne : hurwitzConj π ≠ 0 := by
    intro h0
    have hnorm0 : hurwitzNorm π = 0 := by
      rw [← hurwitzNorm_conj, h0]
      rfl
    rw [hπ_norm] at hnorm0
    exact hp.ne_zero hnorm0
  set A := hurwitzNormSet (m * p ^ (t - 1))
  set Bad := A.filter fun r => hurwitzPhi hp hp2 hcab (r * π) = 0
  set Good := A.filter fun r => hurwitzPhi hp hp2 hcab (r * π) ≠ 0
  -- Phase 1: Partition `A = Good ⊔ Bad`.
  have hsplit : Good.card + Bad.card = A.card := by
    have hdisj_gb : Disjoint Good Bad := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    rw [← Finset.card_union_of_disjoint hdisj_gb]
    congr 1
    ext r
    simp only [Good, Bad, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases h0 : hurwitzPhi hp hp2 hcab (r * π) = 0
      · exact Or.inr ⟨h, h0⟩
      · exact Or.inl ⟨h, h0⟩
  -- Phase 2: Characterize `r * π ∈ (p)` as `r = r₂ * π̄` and count `Bad`.
  have hbad_iff : ∀ r : HurwitzQuat,
      hurwitzPhi hp hp2 hcab (r * π) = 0 ↔
        ∃ r₂ : HurwitzQuat, r = r₂ * hurwitzConj π := by
    intro r
    rw [hurwitzPhi_eq_zero_iff hp hp2 hcab]
    constructor
    · rintro ⟨r₂, hr₂⟩
      refine ⟨r₂, ?_⟩
      apply hurwitz_mul_right_cancel (hurwitz_natCast_ne_zero hp.ne_zero)
      calc
        r * (p : HurwitzQuat) = r * (π * hurwitzConj π) := by rw [hurwitz_mul_conj, hπ_norm]
        _ = (r * π) * hurwitzConj π := (mul_assoc _ _ _).symm
        _ = ((p : HurwitzQuat) * r₂) * hurwitzConj π := by rw [hr₂]
        _ = (p : HurwitzQuat) * (r₂ * hurwitzConj π) := mul_assoc _ _ _
        _ = (r₂ * hurwitzConj π) * (p : HurwitzQuat) := (Nat.cast_commute p _).eq
    · rintro ⟨r₂, rfl⟩
      refine ⟨r₂, ?_⟩
      calc
        r₂ * hurwitzConj π * π = r₂ * (hurwitzConj π * π) := mul_assoc _ _ _
        _ = r₂ * (p : HurwitzQuat) := by rw [hurwitz_conj_mul, hπ_norm]
        _ = (p : HurwitzQuat) * r₂ := (Nat.cast_commute p r₂).eq.symm
  have hbad_card : Bad.card =
      if 2 ≤ t then (hurwitzNormSet (m * p ^ (t - 2))).card else 0 := by
    split_ifs with ht2
    · symm
      refine Finset.card_bij (fun r₂ _ => r₂ * hurwitzConj π) ?_ ?_ ?_
      · intro r₂ hr₂
        rw [mem_hurwitzNormSet_iff] at hr₂
        dsimp only [Bad, A]
        rw [Finset.mem_filter, mem_hurwitzNormSet_iff, hbad_iff]
        refine ⟨?_, ⟨r₂, rfl⟩⟩
        rw [hurwitzNorm_mul, hurwitzNorm_conj, hr₂, hπ_norm]
        have hsub : t - 1 = (t - 2) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      · intro r₁ _ r₂ _ heq
        exact hurwitz_mul_right_cancel hconj_ne heq
      · intro r hr
        dsimp only [Bad, A] at hr
        rw [Finset.mem_filter, mem_hurwitzNormSet_iff, hbad_iff] at hr
        obtain ⟨hrn, r₂, rfl⟩ := hr
        rw [hurwitzNorm_mul, hurwitzNorm_conj, hπ_norm] at hrn
        have hpow : m * p ^ (t - 1) = (m * p ^ (t - 2)) * p := by
          have hsub : t - 1 = (t - 2) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        rw [hpow] at hrn
        exact ⟨r₂, mem_hurwitzNormSet_iff.mpr (Nat.mul_right_cancel hp.pos hrn), rfl⟩
    · have ht_eq : t = 1 := by omega
      rw [Finset.card_eq_zero]
      ext r
      simp only [Finset.notMem_empty, iff_false]
      intro hr
      dsimp only [Bad, A] at hr
      rw [Finset.mem_filter, mem_hurwitzNormSet_iff, hbad_iff] at hr
      obtain ⟨hrn, r₂, rfl⟩ := hr
      rw [ht_eq, Nat.sub_self, pow_zero, mul_one, hurwitzNorm_mul, hurwitzNorm_conj,
        hπ_norm] at hrn
      exact hpm ⟨hurwitzNorm r₂, by rw [← hrn, mul_comm]⟩
  omega

private theorem card_hurwitzNormSet_prim_step {m : ℕ} (hpm : ¬ p ∣ m)
    (π : Option (ZMod p) → HurwitzQuat) (hπ_norm : ∀ ℓ, hurwitzNorm (π ℓ) = p)
    (hπ_gen : ∀ ℓ q, Matrix.mulVec (hurwitzPhi hp hp2 hcab q) (lineVec ℓ) = 0 ↔
      ∃ r : HurwitzQuat, q = r * π ℓ) (t : ℕ) (ht1 : 1 ≤ t) :
    ((hurwitzNormSet (m * p ^ t)).filter
      fun q => hurwitzPhi hp hp2 hcab q ≠ 0).card =
    (p + 1) * ((hurwitzNormSet (m * p ^ (t - 1))).card -
      if 2 ≤ t then (hurwitzNormSet (m * p ^ (t - 2))).card else 0) := by
  have : Fact p.Prime := ⟨hp⟩
  have hπ_ne : ∀ ℓ, π ℓ ≠ 0 := fun ℓ h0 => by
    have hnorm := hπ_norm ℓ
    rw [h0] at hnorm
    change 0 = p at hnorm
    have := hp.two_le
    omega
  set S_prim := (hurwitzNormSet (m * p ^ t)).filter fun q => hurwitzPhi hp hp2 hcab q ≠ 0
  -- Phase 1: Decompose primitive elements by their unique kernel line `ℓ : Option (ZMod p)`.
  have hpart : S_prim = (Finset.univ : Finset (Option (ZMod p))).biUnion fun ℓ =>
      ((hurwitzNormSet (m * p ^ (t - 1))).filter
        fun r => hurwitzPhi hp hp2 hcab (r * π ℓ) ≠ 0).image
        fun r => r * π ℓ := by
    ext q
    rw [Finset.mem_filter, mem_hurwitzNormSet_iff, Finset.mem_biUnion]
    constructor
    · rintro ⟨hqn, hphi_ne⟩
      have hdet0 : Matrix.det (hurwitzPhi hp hp2 hcab q) = 0 := by
        rw [hurwitzPhi_det hp hp2 hcab, hqn]
        have hdvd : p ∣ m * p ^ t := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
        exact (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
      obtain ⟨ℓ, hℓ, _⟩ := existsUnique_lineVec_kernel hp hphi_ne hdet0
      obtain ⟨r, rfl⟩ := (hπ_gen ℓ q).mp hℓ
      have hrn : hurwitzNorm r = m * p ^ (t - 1) := by
        rw [hurwitzNorm_mul, hπ_norm ℓ] at hqn
        have hpow : m * p ^ t = (m * p ^ (t - 1)) * p := by
          have hsub : p ^ t = p ^ (t - 1) * p := by
            conv_lhs => rw [← Nat.sub_add_cancel ht1, pow_succ]
          rw [hsub]
          ring
        rw [hpow] at hqn
        exact Nat.mul_right_cancel hp.pos hqn
      refine ⟨ℓ, Finset.mem_univ ℓ, Finset.mem_image.mpr ⟨r, ?_, rfl⟩⟩
      rw [Finset.mem_filter, mem_hurwitzNormSet_iff]
      exact ⟨hrn, hphi_ne⟩
    · rintro ⟨ℓ, _, hmem⟩
      rcases Finset.mem_image.mp hmem with ⟨r, hr, rfl⟩
      rw [Finset.mem_filter, mem_hurwitzNormSet_iff] at hr
      obtain ⟨hrn, hphi_ne⟩ := hr
      refine ⟨?_, hphi_ne⟩
      rw [hurwitzNorm_mul, hrn, hπ_norm ℓ]
      have hsub : p ^ t = p ^ (t - 1) * p := by
        conv_lhs => rw [← Nat.sub_add_cancel ht1, pow_succ]
      rw [hsub]
      ring
  -- Phase 2: Fibers over distinct lines are pairwise disjoint and each has the same cardinality.
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Option (ZMod p))))
      (fun ℓ => ((hurwitzNormSet (m * p ^ (t - 1))).filter
        fun r => hurwitzPhi hp hp2 hcab (r * π ℓ) ≠ 0).image
        fun r => r * π ℓ) := by
    intro ℓ₁ _ ℓ₂ _ hne
    refine Finset.disjoint_left.mpr fun q hq₁ hq₂ => ?_
    rcases Finset.mem_image.mp hq₁ with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨r₂, hr₂, heq⟩
    have hphi_ne : hurwitzPhi hp hp2 hcab (r₁ * π ℓ₁) ≠ 0 := (Finset.mem_filter.mp hr₁).right
    have hdet0 : Matrix.det (hurwitzPhi hp hp2 hcab (r₁ * π ℓ₁)) = 0 := by
      rw [hurwitzPhi_det hp hp2 hcab, hurwitzNorm_mul, hπ_norm ℓ₁]
      exact (ZMod.natCast_eq_zero_iff _ p).mpr (dvd_mul_left p _)
    obtain ⟨_, _, huniq⟩ := existsUnique_lineVec_kernel hp hphi_ne hdet0
    have h1 : Matrix.mulVec (hurwitzPhi hp hp2 hcab (r₁ * π ℓ₁)) (lineVec ℓ₁) = 0 :=
      (hπ_gen ℓ₁ (r₁ * π ℓ₁)).mpr ⟨r₁, rfl⟩
    have h2 : Matrix.mulVec (hurwitzPhi hp hp2 hcab (r₁ * π ℓ₁)) (lineVec ℓ₂) = 0 :=
      (hπ_gen ℓ₂ (r₁ * π ℓ₁)).mpr ⟨r₂, heq.symm⟩
    exact hne ((huniq ℓ₁ h1).trans (huniq ℓ₂ h2).symm)
  rw [hpart, Finset.card_biUnion hdisj]
  have hsum_const : ∑ ℓ : Option (ZMod p),
      (((hurwitzNormSet (m * p ^ (t - 1))).filter
        fun r => hurwitzPhi hp hp2 hcab (r * π ℓ) ≠ 0).image
        fun r => r * π ℓ).card =
      ∑ _ℓ : Option (ZMod p),
        ((hurwitzNormSet (m * p ^ (t - 1))).card -
          if 2 ≤ t then (hurwitzNormSet (m * p ^ (t - 2))).card else 0) := by
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.card_image_of_injective _ fun r₁ r₂ h => hurwitz_mul_right_cancel (hπ_ne ℓ) h]
    exact card_hurwitzNormSet_prim_fiber hp hp2 hcab hpm (hπ_norm ℓ) t ht1
  rw [hsum_const, Finset.sum_const, Finset.card_univ, Fintype.card_option, ZMod.card, smul_eq_mul]

end PrimePowerRecurrence

private theorem card_hurwitzNormSet_mul_prime_pow_rec {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {m : ℕ} (hpm : ¬ p ∣ m) :
    (∀ t : ℕ, 1 ≤ t →
      (hurwitzNormSet (m * p ^ t)).card =
        (if 2 ≤ t then (hurwitzNormSet (m * p ^ (t - 2))).card else 0) +
        (p + 1) * ((hurwitzNormSet (m * p ^ (t - 1))).card -
          if 2 ≤ t then (hurwitzNormSet (m * p ^ (t - 2))).card else 0)) ∧
    ∀ t : ℕ, (hurwitzNormSet (m * p ^ t)).card ≤ (hurwitzNormSet (m * p ^ (t + 1))).card := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ca, cb, hcab⟩ := ZMod.sq_add_sq p (-1)
  have hex_gen : ∀ ℓ : Option (ZMod p), ∃ π : HurwitzQuat, hurwitzNorm π = p ∧
      ∀ q : HurwitzQuat, Matrix.mulVec (hurwitzPhi hp hp2 hcab q) (lineVec ℓ) = 0 ↔
        ∃ r : HurwitzQuat, q = r * π :=
    fun ℓ => exists_prime_ideal_gen hp hp2 hcab ℓ
  let π : Option (ZMod p) → HurwitzQuat := fun ℓ => Classical.choose (hex_gen ℓ)
  have hπ_norm : ∀ ℓ, hurwitzNorm (π ℓ) = p := fun ℓ => (Classical.choose_spec (hex_gen ℓ)).left
  have hπ_gen : ∀ ℓ q, Matrix.mulVec (hurwitzPhi hp hp2 hcab q) (lineVec ℓ) = 0 ↔
      ∃ r : HurwitzQuat, q = r * π ℓ := fun ℓ => (Classical.choose_spec (hex_gen ℓ)).right
  have hπ_ne : ∀ ℓ, π ℓ ≠ 0 := fun ℓ h0 => by
    have hnorm := hπ_norm ℓ
    rw [h0] at hnorm
    change 0 = p at hnorm
    have := hp.two_le
    omega
  constructor
  · intro t ht1
    rw [← card_hurwitzNormSet_prim_step hp hp2 hcab hpm π hπ_norm hπ_gen t ht1,
      ← card_hurwitzNormSet_div_step hp hp2 hcab hpm t ht1]
    have hdisj : Disjoint
        ((hurwitzNormSet (m * p ^ t)).filter fun q => hurwitzPhi hp hp2 hcab q = 0)
        ((hurwitzNormSet (m * p ^ t)).filter fun q => hurwitzPhi hp hp2 hcab q ≠ 0) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext q
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      by_cases h0 : hurwitzPhi hp hp2 hcab q = 0
      · exact Or.inl ⟨h, h0⟩
      · exact Or.inr ⟨h, h0⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro t
    have hcard_img : ((hurwitzNormSet (m * p ^ t)).image fun q => q * π none).card =
        (hurwitzNormSet (m * p ^ t)).card :=
      Finset.card_image_of_injective _ fun q₁ q₂ h => hurwitz_mul_right_cancel (hπ_ne none) h
    rw [← hcard_img]
    refine Finset.card_le_card fun q hq => ?_
    rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
    rw [mem_hurwitzNormSet_iff] at hr ⊢
    rw [hurwitzNorm_mul, hr, hπ_norm none, pow_succ]
    ring

private theorem card_hurwitzNormSet_mul_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {m : ℕ} (hpm : ¬ p ∣ m) (k : ℕ) :
    (hurwitzNormSet (m * p ^ k)).card =
      (hurwitzNormSet m).card * ∑ j ∈ Finset.range (k + 1), p ^ j := by
  obtain ⟨hstep, hle_prev⟩ := card_hurwitzNormSet_mul_prime_pow_rec hp hp2 hpm
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp only [pow_zero, mul_one, Nat.zero_add, Finset.sum_range_one]
    | 1 =>
      have h1 := hstep 1 le_rfl
      rw [ite_eq_right (by decide : ¬ 2 ≤ 1), zero_add, Nat.sub_zero, Nat.sub_self, pow_zero,
        mul_one] at h1
      rw [h1, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
      ring
    | k' + 2 =>
      -- Apply the second-order linear recurrence and match geometric sums.
      have h2 := hstep (k' + 2) (by omega)
      rw [ite_eq_left (by omega : 2 ≤ k' + 2)] at h2
      have hsub1 : k' + 2 - 1 = k' + 1 := by omega
      have hsub2 : k' + 2 - 2 = k' := by omega
      rw [hsub1, hsub2] at h2
      have ih1 := ih (k' + 1) (by omega)
      have ih0 := ih k' (by omega)
      have hle := hle_prev k'
      have hsum_rec : (p + 1) * (∑ j ∈ Finset.range (k' + 2), p ^ j) =
          (∑ j ∈ Finset.range (k' + 3), p ^ j) + p * (∑ j ∈ Finset.range (k' + 1), p ^ j) := by
        rw [Finset.sum_range_succ _ (k' + 2), Finset.sum_range_succ _ (k' + 1)]
        have hmul_sum : p * ∑ j ∈ Finset.range (k' + 1), p ^ j =
            ∑ j ∈ Finset.range (k' + 1), p ^ (j + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [pow_succ, mul_comm]
        have hshift : ∑ j ∈ Finset.range (k' + 2), p ^ j =
            1 + ∑ j ∈ Finset.range (k' + 1), p ^ (j + 1) := by
          rw [Finset.sum_range_succ', pow_zero, add_comm]
        rw [Finset.sum_range_succ _ (k' + 1)] at hshift
        have hpow_step : p ^ (k' + 2) = p * p ^ (k' + 1) := by rw [pow_succ, mul_comm]
        linarith only [hmul_sum, hshift, hpow_step]
      zify [hle] at h2
      zify at ih1 ih0 hsum_rec
      zify
      linear_combination h2 + ((p : ℤ) + 1) * ih1 - (p : ℤ) * ih0 +
        ((hurwitzNormSet m).card : ℤ) * hsum_rec

private theorem sum_Icc_dvd_eq_sigma_one (n : ℕ) :
    ∑ d ∈ (Finset.Icc 1 n).filter (· ∣ n), d = ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply]
  congr 1

private theorem card_hurwitzNormSet_odd {u : ℕ} (hu : Odd u) :
    (hurwitzNormSet u).card = 24 * ArithmeticFunction.sigma 1 u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    have hu0 : u ≠ 0 := hu.pos.ne'
    by_cases hu1 : u = 1
    · rw [hu1, card_hurwitzNormSet_one, ArithmeticFunction.sigma_one, mul_one]
    · set p := u.minFac
      have hp : p.Prime := Nat.minFac_prime hu1
      set k := u.factorization p
      set m := ordCompl[p] u
      have hsplit : u = m * p ^ k :=
        (Nat.ordProj_mul_ordCompl_eq_self u p).symm.trans (mul_comm _ _)
      have hk1 : 1 ≤ k := (hp.dvd_iff_one_le_factorization hu0).mp (Nat.minFac_dvd u)
      have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hu0
      have hm_lt : m < u := by
        have hm_pos : 0 < m := Nat.ordCompl_pos p hu0
        have hp2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        nlinarith only [hsplit, hm_pos, hp2]
      have hp2 : p ≠ 2 := fun h2 =>
        Nat.not_even_iff_odd.mpr hu (even_iff_two_dvd.mpr (h2 ▸ Nat.minFac_dvd u))
      have hm_odd : Odd m := hu.of_dvd_nat (Nat.ordCompl_dvd u p)
      rw [hsplit, card_hurwitzNormSet_mul_prime_pow hp hp2 hpm k, ih m hm_lt hm_odd,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
          ((Nat.coprime_ordCompl hp hu0).symm.pow_right k),
        ArithmeticFunction.sigma_one_apply_prime_pow hp, mul_assoc]

private theorem sum_div_not_four_dvd_two_pow_mul_odd {k u : ℕ} (hk : 1 ≤ k) (hu : Odd u) :
    ∑ d ∈ (Finset.Icc 1 (2 ^ k * u)).filter (fun d => d ∣ 2 ^ k * u ∧ ¬ 4 ∣ d), d =
      3 * ArithmeticFunction.sigma 1 u := by
  -- Split divisors of `2^k * u` not divisible by `4` into odd divisors `S_odd` and `2 * S_odd`.
  have hu1 : 1 ≤ u := hu.pos
  have hu_odd_mod : u % 2 = 1 := by
    rcases hu with ⟨t, rfl⟩
    omega
  set S := (Finset.Icc 1 (2 ^ k * u)).filter (fun d => d ∣ 2 ^ k * u ∧ ¬ 4 ∣ d)
  set S_odd := (Finset.Icc 1 u).filter (· ∣ u)
  set S_even := S_odd.image (2 * ·)
  have hdisj : Disjoint S_odd S_even := by
    refine Finset.disjoint_left.mpr fun d hd1 hd2 => ?_
    have hdu : d ∣ u := (Finset.mem_filter.mp hd1).right
    rcases Finset.mem_image.mp hd2 with ⟨a, _, rfl⟩
    have h2u : 2 ∣ u := dvd_trans (dvd_mul_right 2 a) hdu
    omega
  have hunion : S = S_odd ∪ S_even := by
    ext d
    simp only [S, S_odd, S_even, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨hd1, _⟩, hdvd, hnd4⟩
      rcases Nat.even_or_odd d with ⟨a, ha⟩ | hd_odd
      · right
        have ha_eq : d = 2 * a := by omega
        have ha_odd : Odd a := by
          rcases Nat.even_or_odd a with ⟨b, hb⟩ | ha_o
          · exact absurd ⟨b, by omega⟩ hnd4
          · exact ha_o
        have h2pow : 2 ^ k * u = 2 * (2 ^ (k - 1) * u) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm (2 ^ (k - 1)) 2, mul_assoc]
        have ha_dvd_half : a ∣ 2 ^ (k - 1) * u := by
          rw [ha_eq, h2pow] at hdvd
          exact (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp hdvd
        have hcop_a : Nat.Coprime a (2 ^ (k - 1)) := by
          have h2a : ¬ 2 ∣ a := by
            rcases ha_odd with ⟨t, rfl⟩
            omega
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2a).symm.pow_right (k - 1)
        have ha_dvd : a ∣ u := hcop_a.dvd_of_dvd_mul_left ha_dvd_half
        exact ⟨a, ⟨⟨by omega, Nat.le_of_dvd hu1 ha_dvd⟩, ha_dvd⟩, ha_eq.symm⟩
      · left
        have hcop_d : Nat.Coprime d (2 ^ k) := by
          have h2d : ¬ 2 ∣ d := by
            rcases hd_odd with ⟨t, rfl⟩
            omega
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm.pow_right k
        have hdu : d ∣ u := hcop_d.dvd_of_dvd_mul_left hdvd
        exact ⟨⟨hd1, Nat.le_of_dvd hu1 hdu⟩, hdu⟩
    · rintro (⟨⟨hd1, _⟩, hdu⟩ | ⟨a, ⟨⟨ha1, _⟩, hau⟩, rfl⟩)
      · have hdvd : d ∣ 2 ^ k * u := dvd_mul_of_dvd_right hdu _
        have hnd4 : ¬ 4 ∣ d := fun h4 => by
          have h2u : 2 ∣ u := dvd_trans (dvd_trans (by decide : 2 ∣ 4) h4) hdu
          omega
        exact ⟨⟨hd1, Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) k) hu1) hdvd⟩, hdvd, hnd4⟩
      · have h2pow : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
        have hdvd : 2 * a ∣ 2 ^ k * u := mul_dvd_mul h2pow hau
        have hnd4 : ¬ 4 ∣ 2 * a := fun h4 => by
          have h2a : 2 ∣ a := by
            rcases h4 with ⟨t, ht⟩
            exact ⟨t, by omega⟩
          have h2u : 2 ∣ u := dvd_trans h2a hau
          omega
        exact ⟨⟨by omega, Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) k) hu1) hdvd⟩,
          hdvd, hnd4⟩
  rw [hunion, Finset.sum_union hdisj]
  have hsum_even : ∑ d ∈ S_even, d = 2 * ∑ a ∈ S_odd, a := by
    dsimp only [S_even]
    rw [Finset.sum_image (fun a₁ _ a₂ _ h => by omega), ← Finset.mul_sum]
  have hsum_odd : ∑ a ∈ S_odd, a = ArithmeticFunction.sigma 1 u := sum_Icc_dvd_eq_sigma_one u
  rw [hsum_even, hsum_odd]
  ring

/-! ### Jacobi's exact four-square theorem and corollaries -/

public section

/-- Odd corollary: `r₄(n) = 8 σ₁(n)` for every odd `n`. -/
theorem fourSquareCount_odd {n : ℕ} (hn : Odd n) :
    fourSquareCount n = 8 * ∑ d ∈ (Finset.Icc 1 n).filter (· ∣ n), d := by
  have h1 := card_hurwitzNormSet_odd_eq_three_mul hn
  have h2 := card_hurwitzNormSet_odd hn
  rw [sum_Icc_dvd_eq_sigma_one]
  omega

/-- Even corollary: `r₄(2^k · u) = 24 σ₁(u)` for every `k ≥ 1` and odd `u` (in particular
`r₄(2^k) = 24` for all `k ≥ 1`). -/
theorem fourSquareCount_two_pow_mul_odd {k u : ℕ} (hk : 1 ≤ k) (hu : Odd u) :
    fourSquareCount (2 ^ k * u) = 24 * ∑ d ∈ (Finset.Icc 1 u).filter (· ∣ u), d := by
  have h2pow : 2 ^ k * u = 2 * (2 ^ (k - 1) * u) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm (2 ^ (k - 1)) 2, mul_assoc]
  rw [sum_Icc_dvd_eq_sigma_one, h2pow, fourSquareCount_two_mul_eq_card_hurwitzNormSet _, ← h2pow,
    card_hurwitzNormSet_two_pow_mul k u, card_hurwitzNormSet_odd hu]

/-- **Jacobi's (1829) Exact Four-Square Counting Theorem:** for every `n ≥ 1`,
`r₄(n) = 8 ∑_{d ∣ n, ¬ 4 ∣ d} d`. -/
theorem jacobi_fourSquareCount {n : ℕ} (hn : 1 ≤ n) :
    fourSquareCount n = 8 * ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ ¬ 4 ∣ d), d := by
  obtain ⟨k, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, one_mul, fourSquareCount_odd hu]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, hdu⟩
      refine ⟨h1, hdu, fun h4 => ?_⟩
      rcases hu with ⟨t, ht⟩
      have h2u : 2 ∣ u := dvd_trans (dvd_trans (by decide : 2 ∣ 4) h4) hdu
      omega
    · rintro ⟨h1, hdu, _⟩
      exact ⟨h1, hdu⟩
  · rw [fourSquareCount_two_pow_mul_odd hk hu, sum_Icc_dvd_eq_sigma_one,
      sum_div_not_four_dvd_two_pow_mul_odd hk hu]
    ring

/-- Coprime multiplicativity of `r₄(n) / 8`: `r₄(m n) · 8 = r₄(m) · r₄(n)` for coprime
`m, n ≥ 1`. -/
theorem fourSquareCount_coprime_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    fourSquareCount (m * n) * 8 = fourSquareCount m * fourSquareCount n := by
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m ≠ 0)
  obtain ⟨b, v, hv, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hcop_uv : Nat.Coprime u v :=
    hcop.coprime_dvd_left (dvd_mul_left u _) |>.coprime_dvd_right (dvd_mul_left v _)
  have huv_odd : Odd (u * v) := hu.mul hv
  have hsig : ArithmeticFunction.sigma 1 (u * v) =
      ArithmeticFunction.sigma 1 u * ArithmeticFunction.sigma 1 v :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_uv
  rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [pow_zero, one_mul, one_mul, fourSquareCount_odd huv_odd,
      fourSquareCount_odd hu, fourSquareCount_odd hv,
      sum_Icc_dvd_eq_sigma_one, sum_Icc_dvd_eq_sigma_one, sum_Icc_dvd_eq_sigma_one, hsig]
    ring
  · have hmul : 2 ^ 0 * u * (2 ^ b * v) = 2 ^ b * (u * v) := by ring
    rw [hmul, pow_zero, one_mul, fourSquareCount_two_pow_mul_odd hb huv_odd,
      fourSquareCount_odd hu, fourSquareCount_two_pow_mul_odd hb hv,
      sum_Icc_dvd_eq_sigma_one, sum_Icc_dvd_eq_sigma_one, sum_Icc_dvd_eq_sigma_one, hsig]
    ring
  · have hmul : 2 ^ a * u * (2 ^ 0 * v) = 2 ^ a * (u * v) := by ring
    rw [hmul, pow_zero, one_mul, fourSquareCount_two_pow_mul_odd ha huv_odd,
      fourSquareCount_two_pow_mul_odd ha hu, fourSquareCount_odd hv,
      sum_Icc_dvd_eq_sigma_one, sum_Icc_dvd_eq_sigma_one, sum_Icc_dvd_eq_sigma_one, hsig]
    ring
  · exfalso
    have h2m : 2 ∣ 2 ^ a * u := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) u
    have h2n : 2 ∣ 2 ^ b * v := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) v
    have h2g : 2 ∣ Nat.gcd (2 ^ a * u) (2 ^ b * v) := Nat.dvd_gcd h2m h2n
    rw [hcop.gcd_eq_one] at h2g
    omega

end

end Cslib.NumberTheory.QuadraticFormsAndFourSquares
