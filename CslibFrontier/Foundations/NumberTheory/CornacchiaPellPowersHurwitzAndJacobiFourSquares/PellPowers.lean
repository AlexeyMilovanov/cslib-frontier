/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Ring.Parity

import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pell's Equation and Cyclic Formal Powers

Computable (`0` `noncomputable` public definitions) interface to Pell's equation `x² - D y² = 1`
with a zero-`Real`, zero-`Complex` public import closure:

* Formal powers `pellPow D x₁ y₁ k = (x_k, y_k)` computing `(x₁ + y₁ √D)^k` directly in `ℕ × ℕ`.
* Existence and minimality of the fundamental positive solution together with the exact `∃! k ≥ 1`
  cyclic power bijection for every non-square `D : ℕ` (J.-L. Lagrange 1768).
* Positive-square obstruction `not_exists_pell_pos_of_isSquare`.

## Main definitions

* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.pellPow`: computable formal power
  `(x₁ + y₁ √D)^k` in `ℕ × ℕ`.

## Main results

* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.existsUnique_pell_fundamental_and_powers`:
  minimal fundamental solution and cyclic power bijection for every non-square `D : ℕ`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.not_exists_pell_pos_of_isSquare`: non-existence
  of positive solutions when `1 ≤ D` is a square.

## Implementation notes

Internal proofs bridge the computable recursion `pellPow` to Mathlib's `Pell.Solution₁ (D : ℤ)` and
`Pell.IsFundamental` via `pellPow_eq_solution_pow`, keeping `Mathlib.NumberTheory.Pell` a private
import so the public import closure stays free of `Real` and `Complex`.

## References

* J.-L. Lagrange, *Solution d'un problème d'arithmétique*, Mélanges Philos. Math. Soc. Roy. Turin
  **4** (1766–1769, publ. 1773), Œuvres de Lagrange, Vol. 1, 671–731.
-/

public section

namespace Cslib.NumberTheory.QuadraticFormsAndFourSquares

/-- Formal power `(x₁ + y₁ √D)^k = (x_k, y_k)` in `ℤ[√D]`. -/
@[expose] def pellPow (D x₁ y₁ : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 =>
    let prev := pellPow D x₁ y₁ k
    (x₁ * prev.fst + D * y₁ * prev.snd, x₁ * prev.snd + y₁ * prev.fst)

private theorem pellPow_eq_solution_pow {D : ℕ} (a : Pell.Solution₁ (D : ℤ))
    (hx : 0 ≤ a.x) (hy : 0 ≤ a.y) (k : ℕ) :
    ((pellPow D a.x.toNat a.y.toNat k).fst : ℤ) = (a ^ k).x ∧
    ((pellPow D a.x.toNat a.y.toNat k).snd : ℤ) = (a ^ k).y := by
  have hx' : (a.x.toNat : ℤ) = a.x := Int.toNat_of_nonneg hx
  have hy' : (a.y.toNat : ℤ) = a.y := Int.toNat_of_nonneg hy
  induction k with
  | zero => simp [pellPow]
  | succ k ih =>
    dsimp only [pellPow]
    rw [pow_succ', Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
    push_cast
    rw [hx', hy', ih.left, ih.right]
    exact ⟨by ring, by ring⟩

/-- **Pell's Equation (Existence & Uniqueness of Fundamental Solution + Cyclic Powers):**
for every non-square `D : ℕ`, there exists a unique minimal positive solution `(x₁, y₁)` of
`x² - D y² = 1`, and positive solutions correspond bijectively to `(x₁ + y₁ √D)^k` (`k ≥ 1`). -/
theorem existsUnique_pell_fundamental_and_powers {D : ℕ} (hD : ¬ IsSquare D) :
    ∃ x₁ y₁ : ℕ,
      1 ≤ x₁ ∧ 1 ≤ y₁ ∧ (x₁ : ℤ) ^ 2 - (D : ℤ) * (y₁ : ℤ) ^ 2 = 1 ∧
      (∀ x y : ℕ, 1 ≤ x → 1 ≤ y → (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = 1 →
        x₁ ≤ x ∧ y₁ ≤ y) ∧
      ∀ x y : ℕ,
        (1 ≤ x ∧ 1 ≤ y ∧ (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = 1) ↔
          ∃! k : ℕ, 1 ≤ k ∧ pellPow D x₁ y₁ k = (x, y) := by
  -- Phase 1: Lift the non-square hypothesis to `ℤ` and extract Mathlib's fundamental solution.
  have hD_pos : 0 < (D : ℤ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 => hD ⟨0, by omega⟩)
  have hD_int : ¬ IsSquare (D : ℤ) := by
    rintro ⟨m, hm⟩
    have hmZ : (m.natAbs : ℤ) * m.natAbs = D := by
      rw [Int.natAbs_mul_self', ← hm]
    exact hD ⟨m.natAbs, (by exact_mod_cast hmZ : m.natAbs * m.natAbs = D).symm⟩
  obtain ⟨a, ha⟩ := Pell.IsFundamental.exists_of_not_isSquare hD_pos hD_int
  have ⟨hax_gt, hay_pos, _⟩ := ha
  have hax0 : 0 ≤ a.x := by linarith
  have hay0 : 0 ≤ a.y := le_of_lt hay_pos
  set x₁ : ℕ := a.x.toNat
  set y₁ : ℕ := a.y.toNat
  have hx₁Z : (x₁ : ℤ) = a.x := Int.toNat_of_nonneg hax0
  have hy₁Z : (y₁ : ℤ) = a.y := Int.toNat_of_nonneg hay0
  have hx₁1 : 1 ≤ x₁ := Int.ofNat_le.mp (hx₁Z.symm ▸ hax_gt.le)
  have hy₁1 : 1 ≤ y₁ := Int.ofNat_le.mp (hy₁Z.symm ▸ hay_pos)
  have heq₁ : (x₁ : ℤ) ^ 2 - (D : ℤ) * (y₁ : ℤ) ^ 2 = 1 := hx₁Z.symm ▸ hy₁Z.symm ▸ a.prop
  refine ⟨x₁, y₁, hx₁1, hy₁1, heq₁, fun x y _ hy heq => ?_, fun x y => ?_⟩
  · -- Phase 2: Componentwise minimality of `(x₁, y₁)` among positive solutions.
    have hbx : 1 < (Pell.Solution₁.mk (d := (D : ℤ)) x y heq).x := by
      rw [Pell.Solution₁.x_mk]
      nlinarith
    have hle_x : a.x ≤ (x : ℤ) := ha.x_le_x hbx
    have hle_y : a.y ≤ (y : ℤ) := ha.y_le_y hbx (Int.natCast_pos.mpr hy)
    omega
  · -- Phase 3: Bijection between positive solutions and `pellPow D x₁ y₁ k` (`k ≥ 1`).
    constructor
    · rintro ⟨hx1, hy1, heq⟩
      set b : Pell.Solution₁ (D : ℤ) := Pell.Solution₁.mk x y heq
      obtain ⟨k, hk⟩ :=
        ha.eq_pow_of_nonneg (a := b) (Int.natCast_pos.mpr hx1) (Nat.cast_nonneg y)
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        have hy0 : b.y = 0 := by
          rw [hk, hk_eq, pow_zero, Pell.Solution₁.y_one]
        rw [Pell.Solution₁.y_mk] at hy0
        omega
      have hpow_eq : pellPow D x₁ y₁ k = (x, y) := by
        obtain ⟨hp1, hp2⟩ := pellPow_eq_solution_pow a hax0 hay0 k
        rw [← hk, Pell.Solution₁.x_mk] at hp1
        rw [← hk, Pell.Solution₁.y_mk] at hp2
        exact Prod.ext (by exact_mod_cast hp1) (by exact_mod_cast hp2)
      refine ⟨k, ⟨hk1, hpow_eq⟩, fun k' ⟨_, hk'eq⟩ => ?_⟩
      have hy_eq : (a ^ (k' : ℤ)).y = (a ^ (k : ℤ)).y := by
        rw [zpow_natCast, zpow_natCast, ← (pellPow_eq_solution_pow a hax0 hay0 k').right,
          ← (pellPow_eq_solution_pow a hax0 hay0 k).right, hk'eq, hpow_eq]
      exact_mod_cast ha.y_strictMono.injective hy_eq
    · rintro ⟨k, ⟨hk1, hkeq⟩, _⟩
      obtain ⟨hp1, hp2⟩ := pellPow_eq_solution_pow a hax0 hay0 k
      rw [hkeq] at hp1 hp2
      have hx_pos : 0 < (a ^ k).x := Pell.Solution₁.x_pow_pos ha.x_pos k
      have hy_pos : 0 < (a ^ k).y := by
        rw [← Nat.sub_add_cancel hk1]
        exact Pell.Solution₁.y_pow_succ_pos ha.x_pos hay_pos (k - 1)
      exact ⟨by omega, by omega, hp1.symm ▸ hp2.symm ▸ (a ^ k).prop⟩

/-- Square obstruction: when `1 ≤ D` and `IsSquare D`, `x² - D y² = 1` has no solution with
`y ≥ 1`. -/
theorem not_exists_pell_pos_of_isSquare {D : ℕ} (hD0 : 1 ≤ D) (hD : IsSquare D) :
    ¬ ∃ x y : ℕ, 1 ≤ y ∧ (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = 1 := by
  rintro ⟨x, y, hy1, heq⟩
  have hx : 1 < (Pell.Solution₁.mk (d := (D : ℤ)) x y heq).x := by
    rw [Pell.Solution₁.x_mk]
    nlinarith
  exact Pell.Solution₁.d_nonsquare_of_one_lt_x hx (hD.map (Nat.castRingHom ℤ))

end Cslib.NumberTheory.QuadraticFormsAndFourSquares
