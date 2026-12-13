/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Matrix.Mul

import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Hurwitz–Radon Composition Definitions, Matrix Systems, and Integer Realizations

This module establishes the foundations of the Hurwitz–Radon sum-of-squares composition theory:
computable `2`-adic arithmetic for the Radon–Hurwitz function `ρ(n)`, Hurwitz's (1898)
skew-symmetric anticommuting matrix-system characterization `IsHurwitzSystem` over every field of
characteristic `≠ 2`, and constructive integer Kronecker realizations achieving the maximal bound
`r ≤ ρ(n)` over every commutative ring via `ℤ →+* R` base change.

## Main definitions

* `Cslib.Algebra.HurwitzRadonPfister.HasSumSqComposition`: existence of a bilinear `(r, n, n)`
  sum-of-squares composition identity over a commutative semiring.
* `Cslib.Algebra.HurwitzRadonPfister.IsHurwitzSystem`: `Prop`-valued structure for a family of
  pairwise anticommuting skew-symmetric `n × n` matrices squaring to `-1`.
* `Cslib.Algebra.HurwitzRadonPfister.twoValStripAux`,
  `Cslib.Algebra.HurwitzRadonPfister.twoValStrip`: fuel-bounded computable `2`-adic valuation.
* `Cslib.Algebra.HurwitzRadonPfister.radonHurwitzNum`: the Radon–Hurwitz number
  `ρ(n) = 8 * (v₂(n) / 4) + 2 ^ (v₂(n) % 4)` (with `ρ(0) = 0`).
* `Cslib.Algebra.HurwitzRadonPfister.hurwitzMinExp`: minimal `2`-adic exponent required for a
  Hurwitz system of `s` matrices.

## Main results

* `Cslib.Algebra.HurwitzRadonPfister.radonHurwitzNum_spec`: exact values on `1..16`, `2`-adic
  factorization, Bott `16`-periodicity, odd-factor invariance, `hurwitzMinExp` Galois connection,
  and `{1, 2, 4, 8}` fixed points.
* `Cslib.Algebra.HurwitzRadonPfister.IsHurwitzSystem.map`: base change of a Hurwitz system along
  any ring homomorphism `f : R →+* S`.
* `Cslib.Algebra.HurwitzRadonPfister.hasSumSqComposition_of_isHurwitzSystem`,
  `Cslib.Algebra.HurwitzRadonPfister.hasSumSqComposition_iff_isHurwitzSystem`: Hurwitz's (1898)
  all-`CommRing` sufficiency and odd-characteristic equivalence with Hurwitz matrix systems.
* `Cslib.Algebra.HurwitzRadonPfister.exists_int_isHurwitzSystem`,
  `Cslib.Algebra.HurwitzRadonPfister.hasSumSqComposition_of_le_radonHurwitzNum`: constructive
  integer Kronecker realizations and all-`CommRing` sufficiency for every `r ≤ ρ(n)`.

## Implementation notes

* `twoValStrip` and `radonHurwitzNum` remain structurally recursive and `@[expose]` so concrete
  values reduce by `decide` without importing `Mathlib.Data.Nat.PadicValNat`.
* Sufficiency `hasSumSqComposition_of_isHurwitzSystem` proves the square identity
  `(∑ t, x_t • A_t)^2 = -(∑ t, x_t^2) • 1` by induction on the number of matrices via
  `Fin.sum_univ_succ`, avoiding division by `2` so the result holds in all characteristics.
* Integer Hurwitz systems at powers of `2` are built from the `2 × 2` seed matrices `j2Int`,
  `p2Int`, `q2Int` by Kronecker products, giving Bott periodicity `v ↦ v + 4` with zero division.

## References

* A. Hurwitz, *Über die Komposition der quadratischen Formen von beliebig vielen Variabeln*,
  Nachr. Königl. Ges. Wiss. Göttingen, Math.-Phys. Kl. (1898), 309–316.
* J. Radon, *Lineare Scharen orthogonaler Matrizen*, Abh. Math. Sem. Univ. Hamburg 1 (1922),
  1–14.
* D. B. Shapiro, *Compositions of Quadratic Forms*, de Gruyter Expositions in Mathematics 33,
  Walter de Gruyter, 2000 (Ch. 1).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.HurwitzRadonPfister

open scoped BigOperators

universe u

/-! ### 1. Bilinear composition, Hurwitz systems, and Radon–Hurwitz arithmetic -/

/-- Existence of a bilinear `(r, n, n)` sum-of-squares composition identity
`(∑ i, x_i²) (∑ j, y_j²) = ∑ k, ((∑ i, x_i • B_i y)_k)²` over `R`. -/
@[expose] def HasSumSqComposition (R : Type u) [CommSemiring R] (r n : ℕ) : Prop :=
  ∃ B : Fin r → Matrix (Fin n) (Fin n) R,
    ∀ (x : Fin r → R) (y : Fin n → R),
      (∑ i : Fin r, x i ^ 2) * (∑ j : Fin n, y j ^ 2) =
        ∑ k : Fin n, ((∑ i : Fin r, x i • (B i).mulVec y) k) ^ 2

/-- A Hurwitz matrix system of size `s` in `M_n(R)`: pairwise anticommuting skew-symmetric
matrices whose squares all equal `-1`. -/
structure IsHurwitzSystem {R : Type u} [CommRing R] {s n : ℕ}
    (A : Fin s → Matrix (Fin n) (Fin n) R) : Prop where
  /-- Each matrix in the system is skew-symmetric (`A_iᵀ = -A_i`). -/
  transpose_eq_neg : ∀ i : Fin s, (A i).transpose = -A i
  /-- Each matrix in the system squares to `-1` (`A_i² = -1`). -/
  mul_self : ∀ i : Fin s, A i * A i = -1
  /-- Distinct matrices in the system anticommute (`A_i A_j = -A_j A_i`). -/
  anticomm : ∀ i j : Fin s, i ≠ j → A i * A j = -(A j * A i)

/-- Base change of a Hurwitz system along any ring homomorphism `f : R →+* S`. -/
theorem IsHurwitzSystem.map {R S : Type*} [CommRing R] [CommRing S] {s n : ℕ}
    {A : Fin s → Matrix (Fin n) (Fin n) R} (hA : IsHurwitzSystem A) (f : R →+* S) :
    IsHurwitzSystem (fun i => (A i).map f) where
  transpose_eq_neg i := by
    calc
      ((A i).map f).transpose = (A i).transpose.map f := rfl
      _ = (-A i).map f := by rw [hA.transpose_eq_neg i]
      _ = -((A i).map f) := Matrix.map_neg f (map_neg f) (A i)
  mul_self i := by
    calc
      (A i).map f * (A i).map f = (A i * A i).map f := (Matrix.map_mul (f := f)).symm
      _ = (-1 : Matrix (Fin n) (Fin n) R).map f := by rw [hA.mul_self i]
      _ = -1 := by
        rw [Matrix.map_neg f (map_neg f), Matrix.map_one f (map_zero f) (map_one f)]
  anticomm i j hij := by
    calc
      (A i).map f * (A j).map f = (A i * A j).map f := (Matrix.map_mul (f := f)).symm
      _ = (-(A j * A i)).map f := by rw [hA.anticomm i j hij]
      _ = -((A j).map f * (A i).map f) := by
        rw [Matrix.map_neg f (map_neg f), Matrix.map_mul]

/-- Fuel-bounded computable `2`-adic factor counter (structural recursion on `fuel`). -/
@[expose] def twoValStripAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n % 2 = 0 then twoValStripAux fuel (n / 2) + 1 else 0

/-- Computable `2`-adic valuation `v₂(n)` (`0` at `n = 0`). -/
@[expose] def twoValStrip (n : ℕ) : ℕ :=
  if n = 0 then 0 else twoValStripAux n n

/-- The Radon–Hurwitz function `ρ(n) = 8 a + 2 ^ b` where `v₂(n) = 4 a + b` (`0 ≤ b ≤ 3`),
with `ρ(0) = 0`. -/
@[expose] def radonHurwitzNum (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let v := twoValStrip n
    8 * (v / 4) + 2 ^ (v % 4)

/-- Minimal `2`-adic exponent of `n` required for a Hurwitz system of `s` matrices:
`4 (s / 8) + [0, 1, 2, 2, 3, 3, 3, 3][s % 8]`. -/
@[expose] def hurwitzMinExp (s : ℕ) : ℕ :=
  4 * (s / 8) +
    if s % 8 = 0 then 0
    else if s % 8 = 1 then 1
    else if s % 8 ≤ 3 then 2
    else 3

private theorem twoValStripAux_spec :
    ∀ {fuel n : ℕ}, 1 ≤ n → n ≤ fuel →
      2 ^ twoValStripAux fuel n ∣ n ∧ Odd (n / 2 ^ twoValStripAux fuel n)
  | 0, _, hn, hfn => by omega
  | fuel + 1, n, hn, hfn => by
    unfold twoValStripAux
    by_cases hmod : n % 2 = 0
    · rw [ite_eq_left hmod]
      obtain ⟨⟨q, hq⟩, hodd⟩ :=
        twoValStripAux_spec (fuel := fuel) (n := n / 2) (by omega) (by omega)
      set k := twoValStripAux fuel (n / 2)
      have hn_eq : n = 2 ^ (k + 1) * q := by
        calc
          n = 2 * (n / 2) := by omega
          _ = 2 * (2 ^ k * q) := by rw [hq]
          _ = 2 ^ (k + 1) * q := by
            rw [pow_succ']
            ring
      refine ⟨⟨q, hn_eq⟩, ?_⟩
      have hq1 : n / 2 / 2 ^ k = q := by
        rw [hq]
        exact Nat.mul_div_cancel_left q (Nat.two_pow_pos k)
      have hq2 : n / 2 ^ (k + 1) = q := by
        rw [hn_eq]
        exact Nat.mul_div_cancel_left q (Nat.two_pow_pos (k + 1))
      rw [hq2, ← hq1]
      exact hodd
    · rw [ite_eq_right hmod, pow_zero, Nat.div_one]
      exact ⟨one_dvd n, ⟨n / 2, by omega⟩⟩

private theorem twoValStrip_spec {n : ℕ} (hn : 1 ≤ n) :
    2 ^ twoValStrip n ∣ n ∧ Odd (n / 2 ^ twoValStrip n) := by
  have hne : n ≠ 0 := by omega
  unfold twoValStrip
  rw [ite_eq_right hne]
  exact twoValStripAux_spec hn le_rfl

private theorem two_pow_mul_odd_unique {v₁ v₂ u₁ u₂ : ℕ} (hu₁ : Odd u₁) (hu₂ : Odd u₂)
    (heq : 2 ^ v₁ * u₁ = 2 ^ v₂ * u₂) : v₁ = v₂ := by
  by_contra hne
  wlog hlt : v₁ < v₂ generalizing v₁ v₂ u₁ u₂
  · exact this hu₂ hu₁ heq.symm (Ne.symm hne) (by omega)
  have hdvd : 2 ^ (v₁ + 1) ∣ 2 ^ v₂ * u₂ :=
    dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hlt) u₂
  rw [← heq, pow_succ] at hdvd
  have h2u : 2 ∣ u₁ := (mul_dvd_mul_iff_left (Nat.two_pow_pos v₁).ne').mp hdvd
  obtain ⟨k, hk⟩ := hu₁
  omega

private theorem twoValStrip_eq_of_eq {n v u : ℕ} (hu : Odd u) (heq : n = 2 ^ v * u) :
    twoValStrip n = v := by
  have hn : 1 ≤ n := by
    rw [heq]
    exact Nat.mul_pos (Nat.two_pow_pos v) hu.pos
  obtain ⟨hdvd, hodd⟩ := twoValStrip_spec hn
  exact two_pow_mul_odd_unique hodd hu ((Nat.mul_div_cancel' hdvd).trans heq)

private theorem two_pow_dvd_iff_le_twoValStrip {n k : ℕ} (hn : 1 ≤ n) :
    2 ^ k ∣ n ↔ k ≤ twoValStrip n := by
  obtain ⟨hdvd, hodd⟩ := twoValStrip_spec hn
  set v := twoValStrip n
  constructor
  · intro hk
    by_contra hlt
    have h1 : 2 ^ (v + 1) ∣ n := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hk
    rw [← Nat.mul_div_cancel' hdvd, pow_succ] at h1
    have h2u : 2 ∣ n / 2 ^ v := (mul_dvd_mul_iff_left (Nat.two_pow_pos v).ne').mp h1
    obtain ⟨m, hm⟩ := hodd
    omega
  · intro hle
    exact dvd_trans (Nat.pow_dvd_pow 2 hle) hdvd

private theorem hurwitzMinExp_le_iff (s v : ℕ) :
    hurwitzMinExp s ≤ v ↔ s + 1 ≤ 8 * (v / 4) + 2 ^ (v % 4) := by
  unfold hurwitzMinExp
  have hs_div : s = 8 * (s / 8) + s % 8 := (Nat.div_add_mod s 8).symm
  have hv_div : v = 4 * (v / 4) + v % 4 := (Nat.div_add_mod v 4).symm
  have hs_lt : s % 8 < 8 := Nat.mod_lt s (by decide)
  have hv_lt : v % 4 < 4 := Nat.mod_lt v (by decide)
  have hc : s % 8 = 0 ∨ s % 8 = 1 ∨ s % 8 = 2 ∨ s % 8 = 3 ∨
      s % 8 = 4 ∨ s % 8 = 5 ∨ s % 8 = 6 ∨ s % 8 = 7 := by omega
  have hb : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
  rcases hc with hc | hc | hc | hc | hc | hc | hc | hc <;>
    rcases hb with hb | hb | hb | hb <;>
    rw [hc, hb] <;> norm_num <;> omega

private theorem eight_mul_add_lt_sixteen_pow (q : ℕ) (hq : 1 ≤ q) (b : ℕ) :
    8 * q + 2 ^ b < 16 ^ q * 2 ^ b := by
  have h16 : ∀ k : ℕ, 1 ≤ k → 8 * k + 1 < 16 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => norm_num
      | succ m' =>
        have ihm := ih (by omega)
        rw [pow_succ]
        omega
  have hbase := h16 q hq
  have h2b : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  calc
    8 * q + 2 ^ b ≤ (8 * q + 1) * 2 ^ b := by
      have hmul : 8 * q ≤ 8 * q * 2 ^ b := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos b)
      rw [Nat.add_mul, one_mul]
      omega
    _ < 16 ^ q * 2 ^ b := Nat.mul_lt_mul_of_pos_right hbase (Nat.two_pow_pos b)

/-- Exact small table (`n = 1..16`), `2`-adic stripping, Bott `16`-periodicity `ρ(16 m) = ρ(m) + 8`,
odd-factor invariance, `hurwitzMinExp` Galois connection, and `{1, 2, 4, 8}` fixed-point law. -/
theorem radonHurwitzNum_spec :
    radonHurwitzNum 0 = 0 ∧
    (List.range 16).map (fun k => radonHurwitzNum (k + 1)) =
      [1, 2, 1, 4, 1, 2, 1, 8, 1, 2, 1, 4, 1, 2, 1, 9] ∧
    (∀ {n : ℕ}, 1 ≤ n → 2 ^ twoValStrip n ∣ n ∧ Odd (n / 2 ^ twoValStrip n)) ∧
    (∀ {m : ℕ}, 1 ≤ m → radonHurwitzNum (16 * m) = radonHurwitzNum m + 8) ∧
    (∀ {n u : ℕ}, Odd u → radonHurwitzNum (n * u) = radonHurwitzNum n) ∧
    (∀ {n s : ℕ}, 1 ≤ n → (s + 1 ≤ radonHurwitzNum n ↔ 2 ^ hurwitzMinExp s ∣ n)) ∧
    (∀ {n : ℕ}, 1 ≤ n → (n ≤ radonHurwitzNum n ↔ n ∈ ({1, 2, 4, 8} : Set ℕ))) := by
  refine ⟨rfl, by decide, fun hn => twoValStrip_spec hn, ?_, ?_, ?_, ?_⟩
  -- Bott 16-periodicity: multiplying by 16 shifts v₂ by 4 and ρ by 8
  · intro m hm
    obtain ⟨hdvd, hodd⟩ := twoValStrip_spec hm
    have hv : twoValStrip (16 * m) = twoValStrip m + 4 := by
      apply twoValStrip_eq_of_eq hodd
      calc
        16 * m = 16 * (2 ^ twoValStrip m * (m / 2 ^ twoValStrip m)) := by
          rw [Nat.mul_div_cancel' hdvd]
        _ = 2 ^ (twoValStrip m + 4) * (m / 2 ^ twoValStrip m) := by
          rw [pow_add]
          ring
    unfold radonHurwitzNum
    rw [ite_eq_right (by omega : 16 * m ≠ 0), ite_eq_right (by omega : m ≠ 0)]
    dsimp only
    rw [hv]
    have hdiv : (twoValStrip m + 4) / 4 = twoValStrip m / 4 + 1 := by omega
    have hmod : (twoValStrip m + 4) % 4 = twoValStrip m % 4 := by omega
    rw [hdiv, hmod]
    ring
  -- Odd-factor invariance
  · intro n u hu
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · obtain ⟨hdvd, hodd⟩ := twoValStrip_spec hn
      have hu_pos : 0 < u := hu.pos
      have hv : twoValStrip (n * u) = twoValStrip n := by
        apply twoValStrip_eq_of_eq (hodd.mul hu)
        rw [← mul_assoc, Nat.mul_div_cancel' hdvd]
      unfold radonHurwitzNum
      rw [ite_eq_right (by positivity : n * u ≠ 0), ite_eq_right hn.ne']
      dsimp only
      rw [hv]
  -- Galois connection between ρ and hurwitzMinExp
  · intro n s hn
    rw [two_pow_dvd_iff_le_twoValStrip hn, hurwitzMinExp_le_iff]
    unfold radonHurwitzNum
    rw [ite_eq_right (by omega : n ≠ 0)]
  -- Fixed-point characterization n ≤ ρ(n) ↔ n ∈ {1, 2, 4, 8}
  · intro n hn
    constructor
    · intro hle
      obtain ⟨hdvd, hodd⟩ := twoValStrip_spec hn
      set v := twoValStrip n
      set u := n / 2 ^ v
      have hn_eq : n = 2 ^ v * u := (Nat.mul_div_cancel' hdvd).symm
      have hu_pos : 0 < u := hodd.pos
      have hrho : radonHurwitzNum n = 8 * (v / 4) + 2 ^ (v % 4) := by
        unfold radonHurwitzNum
        rw [ite_eq_right (by omega : n ≠ 0)]
      rw [hrho] at hle
      have hv_decomp : 2 ^ v = 16 ^ (v / 4) * 2 ^ (v % 4) := by
        have h1 : 16 ^ (v / 4) = 2 ^ (4 * (v / 4)) := by
          rw [pow_mul]
          norm_num
        rw [h1, ← pow_add, Nat.div_add_mod]
      by_cases hq : 1 ≤ v / 4
      · have hlt := eight_mul_add_lt_sixteen_pow (v / 4) hq (v % 4)
        have hge : 16 ^ (v / 4) * 2 ^ (v % 4) ≤ n := by
          rw [hn_eq, hv_decomp]
          exact Nat.le_mul_of_pos_right _ hu_pos
        omega
      · have hq0 : v / 4 = 0 := by omega
        have hbmod : v % 4 < 4 := Nat.mod_lt v (by decide)
        rw [hq0, mul_zero, zero_add] at hle
        rw [hn_eq, hv_decomp, hq0, pow_zero, one_mul] at hle ⊢
        have hu1 : u = 1 :=
          le_antisymm (Nat.le_of_mul_le_mul_left (by simpa only [mul_one] using hle)
            (Nat.two_pow_pos _)) hu_pos
        rw [hu1, mul_one]
        have hb : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
        rcases hb with h | h | h | h <;> rw [h] <;> simp
    · intro hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> decide

/-! ### 2. Hurwitz's (1898) matrix-system characterization -/

private theorem sum_sq_mulVec_eq_dot {R : Type u} [CommSemiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (y : Fin n → R) :
    ∑ k : Fin n, (M.mulVec y k) ^ 2 = dotProduct y ((M.transpose * M).mulVec y) := by
  calc
    ∑ k : Fin n, (M.mulVec y k) ^ 2 = dotProduct (M.mulVec y) (M.mulVec y) := by
      simp [dotProduct, sq]
    _ = dotProduct y (M.transpose.mulVec (M.mulVec y)) :=
      (Matrix.dotProduct_transpose_mulVec M y (M.mulVec y)).symm
    _ = dotProduct y ((M.transpose * M).mulVec y) := by rw [Matrix.mulVec_mulVec]

private theorem hurwitz_linComb_sq {R : Type u} [CommRing R] {n : ℕ} :
    ∀ {s : ℕ} {A : Fin s → Matrix (Fin n) (Fin n) R} (_hA : IsHurwitzSystem A) (c : Fin s → R),
      (∑ t : Fin s, c t • A t) * (∑ t : Fin s, c t • A t) =
        -(∑ t : Fin s, c t ^ 2) • (1 : Matrix (Fin n) (Fin n) R)
  | 0, _, _, _ => by simp
  | s + 1, A, hA, c => by
    have hA' : IsHurwitzSystem (fun t : Fin s => A t.succ) :=
      { transpose_eq_neg := fun t => hA.transpose_eq_neg t.succ
        mul_self := fun t => hA.mul_self t.succ
        anticomm := fun t u htu =>
          hA.anticomm t.succ u.succ (fun h => htu (Fin.succ_injective _ h)) }
    set u : Matrix (Fin n) (Fin n) R := c 0 • A 0
    set S : Matrix (Fin n) (Fin n) R := ∑ t : Fin s, c t.succ • A t.succ
    have hS : S * S = -(∑ t : Fin s, c t.succ ^ 2) • (1 : Matrix (Fin n) (Fin n) R) :=
      hurwitz_linComb_sq hA' (fun t => c t.succ)
    have hu2 : u * u = -(c 0 ^ 2) • (1 : Matrix (Fin n) (Fin n) R) := by
      simp [u, smul_smul, hA.mul_self 0, sq]
    have hcross : u * S + S * u = 0 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun t _ => ?_
      have h0t : (0 : Fin (s + 1)) ≠ t.succ := Fin.succ_ne_zero t |>.symm
      simp [u, smul_smul, hA.anticomm 0 t.succ h0t, mul_comm (c t.succ) (c 0)]
    simp only [Fin.sum_univ_succ]
    change (u + S) * (u + S) = _
    calc
      (u + S) * (u + S) = u * u + (u * S + S * u) + S * S := by
        rw [add_mul, mul_add, mul_add]
        abel
      _ = -(c 0 ^ 2) • (1 : Matrix (Fin n) (Fin n) R) + 0 +
          -(∑ t : Fin s, c t.succ ^ 2) • (1 : Matrix (Fin n) (Fin n) R) := by
        rw [hu2, hcross, hS]
      _ = -(c 0 ^ 2 + ∑ t : Fin s, c t.succ ^ 2) • (1 : Matrix (Fin n) (Fin n) R) := by
        simp [add_smul, neg_add_rev, add_comm]

/-- Universal sufficiency of a Hurwitz system over any commutative ring (all characteristics). -/
theorem hasSumSqComposition_of_isHurwitzSystem {R : Type u} [CommRing R] {s n : ℕ}
    {A : Fin s → Matrix (Fin n) (Fin n) R} (hA : IsHurwitzSystem A) :
    HasSumSqComposition R (s + 1) n := by
  refine ⟨Fin.cases (1 : Matrix (Fin n) (Fin n) R) A, fun x y => ?_⟩
  set B : Fin (s + 1) → Matrix (Fin n) (Fin n) R := Fin.cases 1 A
  set M : Matrix (Fin n) (Fin n) R := ∑ i : Fin (s + 1), x i • B i
  have hlin : M.mulVec y = ∑ i : Fin (s + 1), x i • (B i).mulVec y := by
    rw [Matrix.sum_mulVec]
    simp_rw [Matrix.smul_mulVec]
  rw [← hlin, sum_sq_mulVec_eq_dot]
  set T : Matrix (Fin n) (Fin n) R := ∑ t : Fin s, x t.succ • A t
  have hM : M = x 0 • (1 : Matrix (Fin n) (Fin n) R) + T := by
    simp [M, B, T, Fin.sum_univ_succ]
  have hMt : M.transpose = x 0 • (1 : Matrix (Fin n) (Fin n) R) - T := by
    rw [hM, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, sub_eq_add_neg]
    congr 1
    rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.transpose_smul, hA.transpose_eq_neg t, smul_neg]
  have hMtM : M.transpose * M = (∑ i : Fin (s + 1), x i ^ 2) • (1 : Matrix (Fin n) (Fin n) R) := by
    rw [hMt, hM, sub_mul, mul_add, mul_add]
    have h1 : (x 0 • (1 : Matrix (Fin n) (Fin n) R)) * (x 0 • (1 : Matrix (Fin n) (Fin n) R)) =
        (x 0 ^ 2) • (1 : Matrix (Fin n) (Fin n) R) := by
      simp [smul_smul, sq]
    rw [h1, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
      hurwitz_linComb_sq hA (fun t => x t.succ)]
    simp only [Fin.sum_univ_succ, add_smul, neg_smul]
    abel
  rw [hMtM, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp [dotProduct, sq]

private theorem eq_zero_of_symm_quad_zero {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    {S : Matrix (Fin n) (Fin n) K} (hS : S.transpose = S)
    (hquad : ∀ y : Fin n → K, dotProduct y (S.mulVec y) = 0) : S = 0 := by
  have hbilin : ∀ u v : Fin n → K, dotProduct u (S.mulVec v) = 0 := by
    intro u v
    have hsum := hquad (u + v)
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hquad u, hquad v,
      zero_add, add_zero] at hsum
    have hsym : dotProduct v (S.mulVec u) = dotProduct u (S.mulVec v) := by
      rw [← Matrix.dotProduct_transpose_mulVec, hS]
    rw [hsym, ← two_mul] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left h2
  ext a b
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hbilin (Pi.single a 1) (Pi.single b 1)

/-- Hurwitz's (1898) exact matrix-system characterization over every field with `(2 : K) ≠ 0`. -/
theorem hasSumSqComposition_iff_isHurwitzSystem {K : Type u} [Field K] (h2 : (2 : K) ≠ 0)
    {r n : ℕ} (hr : 1 ≤ r) :
    HasSumSqComposition K r n ↔
      ∃ A : Fin (r - 1) → Matrix (Fin n) (Fin n) K, IsHurwitzSystem A := by
  constructor
  · rintro ⟨B, hB⟩
    -- Step 1: Polarize in `y` to extract `(∑ x_i B_i)ᵀ (∑ x_i B_i) = (∑ x_i²) • 1`
    have hMtM : ∀ x : Fin r → K,
        (∑ i : Fin r, x i • B i).transpose * (∑ i : Fin r, x i • B i) =
          (∑ i : Fin r, x i ^ 2) • (1 : Matrix (Fin n) (Fin n) K) := by
      intro x
      set M := ∑ i : Fin r, x i • B i
      set S := M.transpose * M - (∑ i : Fin r, x i ^ 2) • (1 : Matrix (Fin n) (Fin n) K)
      have hSsym : S.transpose = S := by simp [S]
      have hSquad : ∀ y : Fin n → K, dotProduct y (S.mulVec y) = 0 := by
        intro y
        have hxy := hB x y
        have hlin : M.mulVec y = ∑ i : Fin r, x i • (B i).mulVec y := by
          rw [Matrix.sum_mulVec]
          simp_rw [Matrix.smul_mulVec]
        rw [← hlin, sum_sq_mulVec_eq_dot] at hxy
        have hy : dotProduct y y = ∑ j : Fin n, y j ^ 2 := by simp [dotProduct, sq]
        simp [S, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, hy,
          ← hxy]
      exact sub_eq_zero.mp (eq_zero_of_symm_quad_zero h2 hSsym hSquad)
    -- Step 2: Evaluate at basis vectors `e_i` and `e_i + e_j` for orthogonality & anticommutation
    have hsingle_sum : ∀ i : Fin r,
        (∑ j : Fin r, ((Pi.single i (1 : K) : Fin r → K) j) • B j) = B i := fun i => by
      simp [Pi.single_apply]
    have hsingle_sq : ∀ i : Fin r,
        (∑ j : Fin r, ((Pi.single i (1 : K) : Fin r → K) j) ^ 2) = 1 := fun i => by
      simp [Pi.single_apply]
    have horth : ∀ i : Fin r, (B i).transpose * B i = 1 := fun i => by
      simpa [hsingle_sum i, hsingle_sq i] using hMtM (Pi.single i (1 : K))
    have horth_right : ∀ i : Fin r, B i * (B i).transpose = 1 := fun i =>
      mul_eq_one_comm.mp (horth i)
    have hanti : ∀ i j : Fin r, i ≠ j → (B i).transpose * B j + (B j).transpose * B i = 0 := by
      intro i j hij
      let ei : Fin r → K := Pi.single i 1
      let ej : Fin r → K := Pi.single j 1
      have h := hMtM (ei + ej)
      have hsum : (∑ k : Fin r, ((ei + ej) k) • B k) = B i + B j := by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        rw [hsingle_sum i, hsingle_sum j]
      have hcross : (∑ k : Fin r, 2 * (ei k * ej k)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hki : k = i
        · subst hki
          simp [ej, Pi.single_eq_of_ne hij]
        · simp [ei, Pi.single_eq_of_ne hki]
      have hsq : (∑ k : Fin r, ((ei + ej) k) ^ 2) = 2 := by
        have hexp : ∀ k : Fin r, ((ei + ej) k) ^ 2 =
            ei k ^ 2 + 2 * (ei k * ej k) + ej k ^ 2 := fun k => by
          simp only [Pi.add_apply]
          ring
        simp_rw [hexp, Finset.sum_add_distrib]
        rw [hsingle_sq i, hsingle_sq j, hcross]
        ring
      rw [hsum, hsq, Matrix.transpose_add, add_mul, mul_add, mul_add, horth i, horth j,
        two_smul] at h
      have hcancel :
          (1 + (B i).transpose * B j) + ((B j).transpose * B i + 1) =
            (1 + 1) + ((B i).transpose * B j + (B j).transpose * B i) := by abel
      rw [hcancel] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    -- Step 3: Normalize by `B₀ᵀ` to obtain the `(r - 1)`-matrix Hurwitz system `A_t = B₀ᵀ B_{t+1}`
    let i0 : Fin r := ⟨0, hr⟩
    let idx : Fin (r - 1) → Fin r := fun t => ⟨t.val + 1, by omega⟩
    let A : Fin (r - 1) → Matrix (Fin n) (Fin n) K := fun t => (B i0).transpose * B (idx t)
    have hne0 : ∀ t : Fin (r - 1), i0 ≠ idx t := fun t h => by
      have hv : (0 : ℕ) = t.val + 1 := congrArg Fin.val h
      omega
    have hskew : ∀ t : Fin (r - 1), (A t).transpose = -A t := fun t => by
      have hAt : (A t).transpose = (B (idx t)).transpose * B i0 := by
        simp [A]
      rw [hAt]
      exact eq_neg_of_add_eq_zero_right (hanti i0 (idx t) (hne0 t))
    have hprod : ∀ p q : Fin (r - 1),
        A p * A q = -((B (idx p)).transpose * B (idx q)) := fun p q => by
      have hskew_p : A p = -((B (idx p)).transpose * B i0) :=
        eq_neg_of_add_eq_zero_left (hanti i0 (idx p) (hne0 p))
      calc
        A p * A q = -((B (idx p)).transpose * B i0) * ((B i0).transpose * B (idx q)) := by
          rw [hskew_p]
        _ = -((B (idx p)).transpose * ((B i0 * (B i0).transpose) * B (idx q))) := by
          simp [Matrix.mul_assoc]
        _ = -((B (idx p)).transpose * B (idx q)) := by rw [horth_right i0, Matrix.one_mul]
    refine ⟨A, ⟨hskew, fun t => ?_, fun t u htu => ?_⟩⟩
    · rw [hprod t t, horth (idx t)]
    · have htu' : idx t ≠ idx u := fun h => htu (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
      rw [hprod t u, hprod u t, neg_neg]
      exact (eq_neg_of_add_eq_zero_right (hanti (idx t) (idx u) htu')).symm
  · rintro ⟨A, hA⟩
    have hr_eq : r - 1 + 1 = r := by omega
    rw [← hr_eq]
    exact hasSumSqComposition_of_isHurwitzSystem hA

/-! ### 3. Constructive integer Kronecker realizations -/

private def j2Int : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
private def p2Int : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
private def q2Int : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

private theorem j2Int_transpose : j2Int.transpose = -j2Int := by decide
private theorem j2Int_mul_self : j2Int * j2Int = -1 := by decide
private theorem p2Int_transpose : p2Int.transpose = p2Int := by decide
private theorem p2Int_mul_self : p2Int * p2Int = 1 := by decide
private theorem q2Int_transpose : q2Int.transpose = q2Int := by decide
private theorem q2Int_mul_self : q2Int * q2Int = 1 := by decide
private theorem j2Int_mul_p2Int : j2Int * p2Int = -(p2Int * j2Int) := by decide
private theorem j2Int_mul_q2Int : j2Int * q2Int = -(q2Int * j2Int) := by decide
private theorem p2Int_mul_q2Int : p2Int * q2Int = -(q2Int * p2Int) := by decide

section KroneckerInt

variable {m n : ℕ}

private def kronFin (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (m * n)) (Fin (m * n)) ℤ :=
  (Matrix.kroneckerMap (· * ·) A B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

private theorem kronFin_transpose (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin n) (Fin n) ℤ) :
    (kronFin A B).transpose = kronFin A.transpose B.transpose := rfl

private theorem kronFin_neg_left (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin n) (Fin n) ℤ) :
    kronFin (-A) B = -kronFin A B := by
  ext i j
  simp [kronFin]

private theorem kronFin_neg_right (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin n) (Fin n) ℤ) :
    kronFin A (-B) = -kronFin A B := by
  ext i j
  simp [kronFin]

private theorem kronFin_one :
    kronFin (1 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := by
  unfold kronFin
  rw [Matrix.one_kronecker_one]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

private theorem kronFin_mul (A₁ A₂ : Matrix (Fin m) (Fin m) ℤ) (B₁ B₂ : Matrix (Fin n) (Fin n) ℤ) :
    kronFin A₁ B₁ * kronFin A₂ B₂ = kronFin (A₁ * A₂) (B₁ * B₂) := by
  unfold kronFin
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

private def reindexMat (h : m = n) (M : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  M.submatrix (finCongr h.symm) (finCongr h.symm)

private theorem isHurwitzSystem_reindex {s : ℕ} (h : m = n)
    {A : Fin s → Matrix (Fin m) (Fin m) ℤ} (hA : IsHurwitzSystem A) :
    IsHurwitzSystem (fun i => reindexMat h (A i)) := by
  subst h
  simpa only [reindexMat, finCongr_refl, Equiv.coe_refl, Matrix.submatrix_id_id] using hA

private theorem isHurwitzSystem_kron_one {s : ℕ}
    {A : Fin s → Matrix (Fin m) (Fin m) ℤ} (hA : IsHurwitzSystem A) :
    IsHurwitzSystem (fun i => kronFin (A i) (1 : Matrix (Fin n) (Fin n) ℤ)) where
  transpose_eq_neg i := by
    rw [kronFin_transpose, hA.transpose_eq_neg i, Matrix.transpose_one, kronFin_neg_left]
  mul_self i := by
    rw [kronFin_mul, hA.mul_self i, Matrix.one_mul, kronFin_neg_left, kronFin_one]
  anticomm i j hij := by
    rw [kronFin_mul, kronFin_mul, hA.anticomm i j hij, Matrix.one_mul, kronFin_neg_left]

end KroneckerInt

private def a4Int : Fin 3 → Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ :=
  ![kronFin j2Int 1, kronFin p2Int j2Int, kronFin q2Int j2Int]

private def b4Int : Fin 3 → Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ :=
  ![kronFin 1 j2Int, kronFin j2Int p2Int, kronFin j2Int q2Int]

private theorem a4Int_isHurwitz : IsHurwitzSystem a4Int where
  transpose_eq_neg i := by
    fin_cases i <;>
      simp [-Nat.reduceMul, a4Int, kronFin_transpose, kronFin_neg_left, kronFin_neg_right,
        j2Int_transpose, p2Int_transpose, q2Int_transpose]
  mul_self i := by
    fin_cases i <;>
      simp [-Nat.reduceMul, a4Int, kronFin_mul, kronFin_neg_left, kronFin_neg_right, kronFin_one,
        j2Int_mul_self, p2Int_mul_self, q2Int_mul_self]
  anticomm i j hij := by
    fin_cases i <;> fin_cases j <;>
      simp_all [-Nat.reduceMul, a4Int, kronFin_mul, kronFin_neg_left,
        j2Int_mul_p2Int, j2Int_mul_q2Int, p2Int_mul_q2Int]

private theorem b4Int_isHurwitz : IsHurwitzSystem b4Int where
  transpose_eq_neg i := by
    fin_cases i <;>
      simp [-Nat.reduceMul, b4Int, kronFin_transpose, kronFin_neg_left, kronFin_neg_right,
        j2Int_transpose, p2Int_transpose, q2Int_transpose]
  mul_self i := by
    fin_cases i <;>
      simp [-Nat.reduceMul, b4Int, kronFin_mul, kronFin_neg_left, kronFin_neg_right, kronFin_one,
        j2Int_mul_self, p2Int_mul_self, q2Int_mul_self]
  anticomm i j hij := by
    fin_cases i <;> fin_cases j <;>
      simp_all [-Nat.reduceMul, b4Int, kronFin_mul, kronFin_neg_right,
        j2Int_mul_p2Int, j2Int_mul_q2Int, p2Int_mul_q2Int]

private theorem a4Int_comm_b4Int (i j : Fin 3) : a4Int i * b4Int j = b4Int j * a4Int i := by
  fin_cases i <;> fin_cases j <;>
    simp [-Nat.reduceMul, a4Int, b4Int, kronFin_mul, kronFin_neg_left, kronFin_neg_right,
      j2Int_mul_p2Int, j2Int_mul_q2Int]

private def c8Int : Fin 7 → Matrix (Fin (2 * (2 * 2))) (Fin (2 * (2 * 2))) ℤ :=
  Fin.cases (kronFin j2Int 1)
    (fun k => Fin.addCases (m := 3) (n := 3)
      (fun i => kronFin p2Int (a4Int i)) (fun i => kronFin q2Int (b4Int i)) (finCongr rfl k))

private theorem c8Int_isHurwitz : IsHurwitzSystem c8Int where
  transpose_eq_neg i := by
    induction i using Fin.cases with
    | zero => simp [-Nat.reduceMul, c8Int, kronFin_transpose, j2Int_transpose, kronFin_neg_left]
    | succ k =>
      simp only [c8Int, Fin.cases_succ]
      generalize (finCongr rfl k : Fin (3 + 3)) = k'
      induction k' using Fin.addCases with
      | left a =>
        simp [-Nat.reduceMul, kronFin_transpose, p2Int_transpose,
          a4Int_isHurwitz.transpose_eq_neg a, kronFin_neg_right]
      | right b =>
        simp [-Nat.reduceMul, -Fin.natAdd_eq_addNat, kronFin_transpose, q2Int_transpose,
          b4Int_isHurwitz.transpose_eq_neg b, kronFin_neg_right]
  mul_self i := by
    induction i using Fin.cases with
    | zero => simp [-Nat.reduceMul, c8Int, kronFin_mul, j2Int_mul_self, kronFin_neg_left,
        kronFin_one]
    | succ k =>
      simp only [c8Int, Fin.cases_succ]
      generalize (finCongr rfl k : Fin (3 + 3)) = k'
      induction k' using Fin.addCases with
      | left a =>
        simp [-Nat.reduceMul, kronFin_mul, p2Int_mul_self, a4Int_isHurwitz.mul_self a,
          kronFin_neg_right, kronFin_one]
      | right b =>
        simp [-Nat.reduceMul, -Fin.natAdd_eq_addNat, kronFin_mul, q2Int_mul_self,
          b4Int_isHurwitz.mul_self b, kronFin_neg_right, kronFin_one]
  anticomm i j hij := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ l =>
        simp only [c8Int, Fin.cases_zero, Fin.cases_succ]
        generalize (finCongr rfl l : Fin (3 + 3)) = l'
        induction l' using Fin.addCases with
        | left a => simp [-Nat.reduceMul, kronFin_mul, j2Int_mul_p2Int, kronFin_neg_left]
        | right b =>
          simp [-Nat.reduceMul, -Fin.natAdd_eq_addNat, kronFin_mul, j2Int_mul_q2Int,
            kronFin_neg_left]
    | succ k =>
      induction j using Fin.cases with
      | zero =>
        simp only [c8Int, Fin.cases_zero, Fin.cases_succ]
        generalize (finCongr rfl k : Fin (3 + 3)) = k'
        induction k' using Fin.addCases with
        | left a => simp [-Nat.reduceMul, kronFin_mul, j2Int_mul_p2Int, kronFin_neg_left]
        | right b =>
          simp [-Nat.reduceMul, -Fin.natAdd_eq_addNat, kronFin_mul, j2Int_mul_q2Int,
            kronFin_neg_left]
      | succ l =>
        have hkl : (finCongr rfl k : Fin (3 + 3)) ≠ finCongr rfl l := fun h =>
          hij (by rw [(finCongr rfl).injective h])
        simp only [c8Int, Fin.cases_succ]
        generalize (finCongr rfl k : Fin (3 + 3)) = k' at hkl ⊢
        generalize (finCongr rfl l : Fin (3 + 3)) = l' at hkl ⊢
        induction k' using Fin.addCases with
        | left a =>
          induction l' using Fin.addCases with
          | left a' =>
            have ha : a ≠ a' := fun h => hkl (by rw [h])
            simp [-Nat.reduceMul, kronFin_mul, p2Int_mul_self, a4Int_isHurwitz.anticomm a a' ha,
              kronFin_neg_right]
          | right b' =>
            simp [-Nat.reduceMul, -Fin.natAdd_eq_addNat, kronFin_mul, p2Int_mul_q2Int,
              a4Int_comm_b4Int a b', kronFin_neg_left]
        | right b =>
          induction l' using Fin.addCases with
          | left a' =>
            simp [-Nat.reduceMul, -Fin.natAdd_eq_addNat, kronFin_mul, p2Int_mul_q2Int,
              ← a4Int_comm_b4Int a' b, kronFin_neg_left]
          | right b' =>
            have hb : b ≠ b' := fun h => hkl (by rw [h])
            simp [-Nat.reduceMul, -Fin.natAdd_eq_addNat, kronFin_mul, q2Int_mul_self,
              b4Int_isHurwitz.anticomm b b' hb, kronFin_neg_right]

private def d16Int : Fin 8 → Matrix (Fin (2 * (2 * (2 * 2)))) (Fin (2 * (2 * (2 * 2)))) ℤ :=
  Fin.cases (kronFin j2Int 1) (fun c => kronFin p2Int (c8Int c))

private def e16Int : Matrix (Fin (2 * (2 * (2 * 2)))) (Fin (2 * (2 * (2 * 2)))) ℤ :=
  kronFin q2Int 1

private theorem d16Int_isHurwitz : IsHurwitzSystem d16Int where
  transpose_eq_neg a := by
    induction a using Fin.cases with
    | zero => simp [-Nat.reduceMul, d16Int, kronFin_transpose, j2Int_transpose, kronFin_neg_left]
    | succ c =>
      simp [-Nat.reduceMul, d16Int, kronFin_transpose, p2Int_transpose,
        c8Int_isHurwitz.transpose_eq_neg c, kronFin_neg_right]
  mul_self a := by
    induction a using Fin.cases with
    | zero =>
      simp [-Nat.reduceMul, d16Int, kronFin_mul, j2Int_mul_self, kronFin_neg_left, kronFin_one]
    | succ c =>
      simp [-Nat.reduceMul, d16Int, kronFin_mul, p2Int_mul_self, c8Int_isHurwitz.mul_self c,
        kronFin_neg_right, kronFin_one]
  anticomm a b hab := by
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ c' => simp [-Nat.reduceMul, d16Int, kronFin_mul, j2Int_mul_p2Int, kronFin_neg_left]
    | succ c =>
      induction b using Fin.cases with
      | zero => simp [-Nat.reduceMul, d16Int, kronFin_mul, j2Int_mul_p2Int, kronFin_neg_left]
      | succ c' =>
        have hcc' : c ≠ c' := fun h => hab (by rw [h])
        simp [-Nat.reduceMul, d16Int, kronFin_mul, p2Int_mul_self,
          c8Int_isHurwitz.anticomm c c' hcc', kronFin_neg_right]

private theorem e16Int_transpose : e16Int.transpose = e16Int := by
  simp [-Nat.reduceMul, e16Int, kronFin_transpose, q2Int_transpose]

private theorem e16Int_mul_self : e16Int * e16Int = 1 := by
  simp [-Nat.reduceMul, e16Int, kronFin_mul, q2Int_mul_self, kronFin_one]

private theorem d16Int_anticomm_e16Int (a : Fin 8) :
    d16Int a * e16Int = -(e16Int * d16Int a) := by
  induction a using Fin.cases with
  | zero => simp [-Nat.reduceMul, d16Int, e16Int, kronFin_mul, j2Int_mul_q2Int, kronFin_neg_left]
  | succ c => simp [-Nat.reduceMul, d16Int, e16Int, kronFin_mul, p2Int_mul_q2Int, kronFin_neg_left]

private theorem exists_int_isHurwitzSystem_two_pow :
    ∀ v : ℕ, ∃ A : Fin (8 * (v / 4) + 2 ^ (v % 4) - 1) →
      Matrix (Fin (2 ^ v)) (Fin (2 ^ v)) ℤ, IsHurwitzSystem A := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    match v with
    | 0 => exact ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
    | 1 =>
      refine ⟨fun _ => j2Int,
        ⟨fun _ => j2Int_transpose, fun _ => j2Int_mul_self, fun i j hij => ?_⟩⟩
      fin_cases i
      fin_cases j
      exact absurd rfl hij
    | 2 => exact ⟨fun i => reindexMat rfl (a4Int i), isHurwitzSystem_reindex rfl a4Int_isHurwitz⟩
    | 3 => exact ⟨fun i => reindexMat rfl (c8Int i), isHurwitzSystem_reindex rfl c8Int_isHurwitz⟩
    | k + 4 =>
      -- Bott periodicity step: tensor `(d16Int, e16Int)` with a `2^k`-size system
      set s := 8 * (k / 4) + 2 ^ (k % 4) - 1
      obtain ⟨M, hM⟩ := ih k (by omega)
      have hcard : 8 * ((k + 4) / 4) + 2 ^ ((k + 4) % 4) - 1 = 8 + s := by
        have hpos : 1 ≤ 2 ^ (k % 4) := Nat.one_le_two_pow
        have h1 : (k + 4) / 4 = k / 4 + 1 := by omega
        have h2 : (k + 4) % 4 = k % 4 := by omega
        rw [h1, h2]
        omega
      have hdim : 2 * (2 * (2 * 2)) * 2 ^ k = 2 ^ (k + 4) := by
        rw [pow_add]
        ring
      let B : Fin (8 + s) → Matrix (Fin (2 * (2 * (2 * 2)) * 2 ^ k))
          (Fin (2 * (2 * (2 * 2)) * 2 ^ k)) ℤ :=
        Fin.addCases (fun a => kronFin (d16Int a) 1) (fun t => kronFin e16Int (M t))
      have hB : IsHurwitzSystem B :=
        { transpose_eq_neg := fun i => by
            induction i using Fin.addCases with
            | left a => simp [-Nat.reduceMul, B, kronFin_transpose,
                d16Int_isHurwitz.transpose_eq_neg a, kronFin_neg_left]
            | right t => simp [-Nat.reduceMul, B, kronFin_transpose, e16Int_transpose,
                hM.transpose_eq_neg t, kronFin_neg_right]
          mul_self := fun i => by
            induction i using Fin.addCases with
            | left a => simp [-Nat.reduceMul, B, kronFin_mul, d16Int_isHurwitz.mul_self a,
                kronFin_neg_left, kronFin_one]
            | right t => simp [-Nat.reduceMul, B, kronFin_mul, e16Int_mul_self, hM.mul_self t,
                kronFin_neg_right, kronFin_one]
          anticomm := fun i j hij => by
            induction i using Fin.addCases with
            | left a =>
              induction j using Fin.addCases with
              | left b => simp [-Nat.reduceMul, B, kronFin_mul,
                  d16Int_isHurwitz.anticomm a b (fun h => hij (by rw [h])), kronFin_neg_left]
              | right _ => simp [-Nat.reduceMul, B, kronFin_mul, d16Int_anticomm_e16Int a,
                  kronFin_neg_left]
            | right t =>
              induction j using Fin.addCases with
              | left b => simp [-Nat.reduceMul, B, kronFin_mul, d16Int_anticomm_e16Int b,
                  kronFin_neg_left]
              | right u => simp [-Nat.reduceMul, B, kronFin_mul, e16Int_mul_self,
                  hM.anticomm t u (fun h => hij (by rw [h])), kronFin_neg_right] }
      have hB' := isHurwitzSystem_reindex hdim hB
      refine ⟨fun i => reindexMat hdim (B (finCongr hcard i)),
        ⟨fun i => hB'.transpose_eq_neg _, fun i => hB'.mul_self _, fun i j hij =>
          hB'.anticomm _ _ (fun h => hij ((finCongr hcard).injective h))⟩⟩

/-- Constructive integer Hurwitz system of maximal size `radonHurwitzNum n - 1` for every `n ≥ 1`
(including `(2, 2)`, `(4, 4)`, `(8, 8)`, `(9, 16)`, and `(10, 32)` with zero division). -/
theorem exists_int_isHurwitzSystem {n : ℕ} (hn : 1 ≤ n) :
    ∃ A : Fin (radonHurwitzNum n - 1) → Matrix (Fin n) (Fin n) ℤ, IsHurwitzSystem A := by
  obtain ⟨hdvd, _⟩ := twoValStrip_spec hn
  set v := twoValStrip n
  set u := n / 2 ^ v
  have hrho : radonHurwitzNum n = 8 * (v / 4) + 2 ^ (v % 4) := by
    unfold radonHurwitzNum
    rw [ite_eq_right (by omega : n ≠ 0)]
  obtain ⟨A, hA⟩ := exists_int_isHurwitzSystem_two_pow v
  have hdim : 2 ^ v * u = n := Nat.mul_div_cancel' hdvd
  have hAu := isHurwitzSystem_reindex hdim (isHurwitzSystem_kron_one (n := u) hA)
  rw [hrho]
  exact ⟨_, hAu⟩

/-- All-`CommRing` constructive Radon–Hurwitz sufficiency via `ℤ →+* R` base change. -/
theorem hasSumSqComposition_of_le_radonHurwitzNum (R : Type u) [CommRing R] {r n : ℕ}
    (hn : 1 ≤ n) (hr : r ≤ radonHurwitzNum n) :
    HasSumSqComposition R r n := by
  obtain ⟨A, hA⟩ := exists_int_isHurwitzSystem hn
  have hAR := hA.map (Int.castRingHom R)
  have hrho_pos : 1 ≤ radonHurwitzNum n := by
    unfold radonHurwitzNum
    rw [ite_eq_right (by omega : n ≠ 0)]
    dsimp only
    have hpow := Nat.one_le_two_pow (n := twoValStrip n % 4)
    omega
  have hfull : HasSumSqComposition R (radonHurwitzNum n) n := by
    have heq : radonHurwitzNum n - 1 + 1 = radonHurwitzNum n := by omega
    rw [← heq]
    exact hasSumSqComposition_of_isHurwitzSystem hAR
  obtain ⟨B, hB⟩ := hfull
  refine ⟨fun i => B (Fin.castLE hr i), fun x y => ?_⟩
  have hsplit : r + (radonHurwitzNum n - r) = radonHurwitzNum n := by omega
  let e : Fin (r + (radonHurwitzNum n - r)) ≃ Fin (radonHurwitzNum n) := finCongr hsplit
  let x' : Fin (radonHurwitzNum n) → R := fun j =>
    Fin.addCases x (fun _ => (0 : R)) (e.symm j)
  have hx1 : (∑ j : Fin (radonHurwitzNum n), x' j ^ 2) = ∑ i : Fin r, x i ^ 2 := by
    rw [← Equiv.sum_comp e]
    simp [x', Fin.sum_univ_add]
  have hx2 : (∑ j : Fin (radonHurwitzNum n), x' j • (B j).mulVec y) =
      ∑ i : Fin r, x i • (B (Fin.castLE hr i)).mulVec y := by
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    simp only [x', Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right]
    simp only [zero_smul, Finset.sum_const_zero, add_zero]
    rfl
  simpa only [hx1, hx2] using hB x' y

end Cslib.Algebra.HurwitzRadonPfister
