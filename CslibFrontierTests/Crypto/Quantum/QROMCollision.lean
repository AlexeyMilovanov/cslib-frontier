/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Quantum.QROM.CollisionQrom
import CslibFrontier.Crypto.Quantum.QROM.PreimageQrom
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Witnesses for QROM Preimage and Collision Bounds

Exercises `qrom_preimage_bound` and `qrom_collision_bound` across the module boundary on
`ι = Fin 2`, `Y = BitString 6` (`|Y| = 64`), and `q = 1`: exact preimage and collision
probabilities equal `1 / 64 > 0`, bounded strictly below `1` by `(√6 + √2)² / 64 < 1` and
`6 * (1 * √1 + 2)² / 64 = 54 / 64 < 1`.
-/

set_option linter.privateModule false

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Crypto.QROM
open scoped BigOperators

private example :
    let A : QuantumOracleAlg (Fin 2) (BitString 6) Unit :=
      { queries := 1, init := ket ((0 : Fin 2), (0 : BitString 6), ()),
        unitary := fun _ => LinearIsometry.id }
    let outX : Fin 2 × BitString 6 × Unit → Fin 2 := Prod.fst
    (𝔼 H : Fin 2 → BitString 6,
        measureProb (A.runAt addStep H 1)
          (univ.filter fun a => H (outX a) ∈ ({0} : Finset (BitString 6)))) = 1 / 64 ∧
      (1 / 64 : ℝ) ≤ ((1 : ℝ) * Real.sqrt (6 * 1) + Real.sqrt (2 * 1)) ^ 2 / (2 : ℝ) ^ 6 ∧
      ((1 : ℝ) * Real.sqrt (6 * 1) + Real.sqrt (2 * 1)) ^ 2 / (2 : ℝ) ^ 6 < 1 := by
  intro A outX
  have hlhs : (𝔼 H : Fin 2 → BitString 6,
      measureProb (A.runAt addStep H 1)
        (univ.filter fun a => H (outX a) ∈ ({0} : Finset (BitString 6)))) = 1 / 64 := by
    have hpt (H : Fin 2 → BitString 6) :
        measureProb (A.runAt addStep H 1)
            (univ.filter fun a => H (outX a) ∈ ({0} : Finset (BitString 6))) =
          if H 0 = 0 then (1 : ℝ) else 0 := by
      rw [show A.runAt addStep H 1 = ket ((0 : Fin 2), H 0, ()) by
        simp only [QuantumOracleAlg.runAt, runValue, A, LinearIsometry.id_apply,
          valueOracle_addStep_ket, zero_add], measureProb_ket]
      simp only [outX, mem_filter, mem_univ, mem_singleton, true_and]
    simp_rw [hpt]
    rw [Fin.expect_univ_cons]
    simp only [Fin.cons_zero, Fintype.expect_const]
    rw [Fintype.expect_eq_sum_div_card, Cslib.BitString.card]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    norm_num
  have hbound := qrom_preimage_bound (bitStringQromRange 6) A (norm_ket _).le outX
    ({0} : Finset (BitString 6)) 1
  simp only [Nat.cast_one, card_singleton, Cslib.BitString.card, Nat.cast_pow, Nat.cast_ofNat,
    hlhs] at hbound
  have h6 : Real.sqrt 6 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsq : (Real.sqrt 6 + Real.sqrt 2) ^ 2 < 25 := by
    nlinarith [Real.sqrt_nonneg 6, Real.sqrt_nonneg 2]
  exact ⟨hlhs, hbound, by simp only [one_mul, mul_one]; linarith⟩

private example :
    let A : QuantumOracleAlg (Fin 2) (BitString 6) Unit :=
      { queries := 1, init := ket ((0 : Fin 2), (0 : BitString 6), ()),
        unitary := fun _ => LinearIsometry.id }
    let outX₁ : Fin 2 × BitString 6 × Unit → Fin 2 := fun _ => 0
    let outX₂ : Fin 2 × BitString 6 × Unit → Fin 2 := fun _ => 1
    (𝔼 H : Fin 2 → BitString 6,
        measureProb (A.runAt addStep H 1)
          (univ.filter fun a => outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a))) = 1 / 64 ∧
      (1 / 64 : ℝ) ≤ 6 * ((1 : ℝ) * Real.sqrt (1 : ℝ) + 2) ^ 2 / (2 : ℝ) ^ 6 ∧
      6 * ((1 : ℝ) * Real.sqrt (1 : ℝ) + 2) ^ 2 / (2 : ℝ) ^ 6 < 1 := by
  intro A outX₁ outX₂
  have hlhs : (𝔼 H : Fin 2 → BitString 6,
      measureProb (A.runAt addStep H 1)
        (univ.filter fun a => outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a))) = 1 / 64 := by
    have hpt (H : Fin 2 → BitString 6) :
        measureProb (A.runAt addStep H 1)
            (univ.filter fun a => outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a)) =
          if H 0 = H 1 then (1 : ℝ) else 0 := by
      rw [show A.runAt addStep H 1 = ket ((0 : Fin 2), H 0, ()) by
        simp only [QuantumOracleAlg.runAt, runValue, A, LinearIsometry.id_apply,
          valueOracle_addStep_ket, zero_add], measureProb_ket]
      simp only [outX₁, outX₂, mem_filter, mem_univ, true_and, ne_eq, Fin.zero_eq_one_iff,
        Nat.reduceEqDiff, not_false_eq_true]
    simp_rw [hpt]
    rw [Fin.expect_univ_cons]
    simp only [Fin.cons_zero, Fin.cons_one]
    have hinner (y : BitString 6) :
        (𝔼 H : Fin 1 → BitString 6, if y = H 0 then (1 : ℝ) else 0) = 1 / 64 := by
      rw [Fin.expect_univ_cons]
      simp only [Fin.cons_zero, Fintype.expect_const]
      rw [Fintype.expect_eq_sum_div_card, Cslib.BitString.card]
      simp only [sum_ite_eq, mem_univ, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
      norm_num
    simp_rw [hinner, Fintype.expect_const]
  have hbound := qrom_collision_bound (bitStringQromRange 6) A (norm_ket _).le outX₁ outX₂ 1
  simp only [Nat.cast_one, Cslib.BitString.card, Nat.cast_pow, Nat.cast_ofNat, hlhs] at hbound
  exact ⟨hlhs, hbound, by rw [Real.sqrt_one]; norm_num⟩
