/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Crypto.Computational.LWE.KeyGen
public import CslibFrontier.Crypto.Game.Concrete

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-control concrete Decision-LWE bridges and noiseless refutations

Provides the shared finite-control admissibility predicate `LWE.WithinLWEControl` over
`LWE.encInput`, asymptotic recovery of `DecisionLWEWithErrors` and `DecisionLWE`
(`decisionLWEWithErrors_of_controlWithin`, `decisionLWE_of_controlWithin`), and explicit noiseless
(`η = 0`) LWE sharpness/refutation witnesses (`LWE.lweZeroNoiseRangeDist`,
`LWE.lweZeroNoiseFixedDist`,
`LWE.exists_controlProfile_not_lwe_indistinguishableWithin_fixedZeroNoise`, and
`not_decisionLWE_fixedZeroNoise`, `#4088`, `#5285`).

## Scope

* All concrete admissibility predicates here use fixed finite-control profiles (`ControlProfile` /
  `WithinControlProfile`, `#5285`) rather than unbounded-control halting-time predicates.
* `LWE.lweZeroNoiseRangeDist` is a `noncomputable` information-theoretic range-membership
  distinguisher, whereas `LWE.lweZeroNoiseFixedDist` is a computable uniform strict-PPT
  distinguisher (`LWE.isPPT_lweZeroNoiseFixedDist`) refuting both finite-control concrete LWE
  security and asymptotic `DecisionLWE` at `(1, 2, 2)` under `LWE.noiseLaw 2 0`.

## Main definitions

* `Cslib.Crypto.LWE.lweEncInputLen`: exact bit length of `LWE.encInput n m w x`.
* `Cslib.Crypto.LWE.WithinLWEControl`: finite-control admissibility predicate for
  `LWE.Distinguisher n m w` over `LWE.encInput`.
* `Cslib.Crypto.LWE.lweZeroNoiseRangeDist`: parameterized noiseless-LWE range distinguisher.
* `Cslib.Crypto.LWE.lweZeroNoiseFixedDist`: computable strict-PPT noiseless-LWE distinguisher at
  `(n, m, w) = (1, 2, 2)`.

## Main results

* `Cslib.Crypto.LWE.length_lweEncInput_eq`: exact length formula for `LWE.encInput n m w x`.
* `Cslib.Crypto.decisionLWEWithErrors_of_controlWithin`,
  `Cslib.Crypto.decisionLWE_of_controlWithin`: asymptotic `DecisionLWEWithErrors` / `DecisionLWE`
  recovery from finite-control `LWE.WithinLWEControl` bounds.
* `Cslib.Crypto.LWE.one_sub_le_advantage_lweZeroNoiseRangeDist`: noiseless advantage lower bound
  `1 - 2 ^ (w κ * n κ) / 2 ^ (w κ * m κ)`.
* `Cslib.Crypto.LWE.isPPT_lweZeroNoiseFixedDist`,
  `Cslib.Crypto.LWE.three_quarters_le_advantage_lweZeroNoiseFixedDist`,
  `Cslib.Crypto.LWE.exists_controlProfile_not_lwe_indistinguishableWithin_fixedZeroNoise`,
  `Cslib.Crypto.not_decisionLWE_fixedZeroNoise`: certified uniform strict-PPT and finite-control
  noiseless-LWE refutations at `(1, 2, 2)`.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*]
  [Regev2009]
* [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*, Section 2][GentrySahaiWaters2013]
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal _root_.Matrix

namespace LWE

/-! ### Finite-control Decision-LWE admissibility -/

/-- Exact encoded bit length of `LWE.encInput n m w x` at security parameter `κ = x.secParam`:
framed `encUnary κ` (`2 * κ + 1`) followed by row-major `[b | A]` (`m κ * (n κ + 1) * w κ`). -/
@[expose] def lweEncInputLen (n m w : ℕ → ℕ) (κ : ℕ) : ℕ :=
  2 * κ + 1 + m κ * (n κ + 1) * w κ

/-- Exact length formula for `LWE.encInput n m w x`. -/
theorem length_lweEncInput_eq {n m w : ℕ → ℕ} (x : LWE.Input n m w) :
    (LWE.encInput n m w x).length = lweEncInputLen n m w x.secParam := by
  rw [LWE.encInput_apply, lweEncInputLen]
  enc_len [Matrix.length_toBinary]

/-- Finite-control admissibility predicate for `LWE.Distinguisher n m w` over `LWE.encInput`. -/
abbrev WithinLWEControl (n m w : ℕ → ℕ) (κ : ℕ) (B : ControlProfile)
    (D : LWE.Distinguisher n m w) : Prop :=
  WithinControlProfile (LWE.encInput n m w) encBool κ B fun x => D x.secParam x.matrix x.target

end LWE

/-- Recover asymptotic `DecisionLWEWithErrors` from finite-control `LWE.WithinLWEControl` bounds
that are negligible along every polynomially bounded step profile (`#4088`, `#5285`). -/
theorem decisionLWEWithErrors_of_controlWithin {n m w : ℕ → ℕ}
    {errors : (κ : ℕ) → PMF (Fin (m κ) → ZMod (2 ^ w κ))}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun (D : LWE.Distinguisher n m w) κ =>
        LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ))) (errors κ) (D κ))
      (fun (D : LWE.Distinguisher n m w) κ => LWE.randomGame (D κ))
      (LWE.WithinLWEControl n m w) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    DecisionLWEWithErrors n m w errors := by
  intro D hD
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg B hB) fun κ => hconc κ B D (hw κ)

/-- Recover asymptotic `DecisionLWE` from finite-control `LWE.WithinLWEControl` bounds that are
negligible along every polynomially bounded step profile (`#4088`, `#5285`). -/
theorem decisionLWE_of_controlWithin {n m w : ℕ → ℕ}
    {noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun (D : LWE.Distinguisher n m w) κ =>
        LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin (m κ) => noise κ) (D κ))
      (fun (D : LWE.Distinguisher n m w) κ => LWE.randomGame (D κ))
      (LWE.WithinLWEControl n m w) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    DecisionLWE n m w noise :=
  decisionLWEWithErrors_of_controlWithin hconc hneg

namespace LWE

/-! ### Noiseless-LWE range and fixed-control refutations -/

open Classical in
/-- Parameterized `0`-query noiseless-LWE distinguisher checking `∃ s, A *ᵥ s = b`. -/
@[expose] noncomputable def lweZeroNoiseRangeDist (n m w : ℕ → ℕ) : LWE.Distinguisher n m w :=
  fun κ A b => pure (decide (∃ s : Fin (n κ) → ZMod (2 ^ w κ), A *ᵥ s = b))

private theorem realGame_lweZeroNoiseRangeDist_eq {n m w : ℕ → ℕ} (κ : ℕ) :
    LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ) => LWE.noiseLaw (w κ) 0)
        (lweZeroNoiseRangeDist n m w κ) =
      PMF.pure true := by
  classical
  simp only [LWE.realGame, LWE.eval_realExperiment, LWE.pi_noiseLaw_zero,
    lweZeroNoiseRangeDist, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
    PMF.bind_eq_pure_of_forall_mem_support fun A _ => ?_
  simp only [add_zero]
  exact congrArg PMF.pure (by simp only [decide_eq_true_eq]; exact ⟨s, rfl⟩)

private theorem succProbability_randomGame_lweZeroNoiseRangeDist_le {n m w : ℕ → ℕ} (κ : ℕ) :
    Game.succProbability (LWE.randomGame (lweZeroNoiseRangeDist n m w κ)) ≤
      (2 : ℝ≥0) ^ (w κ * n κ) / (2 : ℝ≥0) ^ (w κ * m κ) := by
  classical
  have hcard_dom : Fintype.card (Fin (n κ) → ZMod (2 ^ w κ)) = 2 ^ (w κ * n κ) := by
    simp [ZMod.card, pow_mul]
  have hcard_cod : Fintype.card (Fin (m κ) → ZMod (2 ^ w κ)) = 2 ^ (w κ * m κ) := by
    simp [ZMod.card, pow_mul]
  have hle_enn :
      (LWE.randomGame (lweZeroNoiseRangeDist n m w κ)) true ≤
        (((2 : ℝ≥0) ^ (w κ * n κ) / (2 : ℝ≥0) ^ (w κ * m κ) : ℝ≥0) : ℝ≥0∞) := by
    rw [LWE.randomGame, LWE.eval_randomExperiment, PMF.bind_apply,
      ENNReal.coe_div (by positivity)]
    calc ∑' A, (PMF.uniformOfFintype _) A *
            ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ w κ))).bind fun b =>
              ProbComp.eval (lweZeroNoiseRangeDist n m w κ A b)) true
        ≤ ∑' A, (PMF.uniformOfFintype _) A *
            (((2 : ℝ≥0) ^ (w κ * n κ) : ℝ≥0) / ((2 : ℝ≥0) ^ (w κ * m κ) : ℝ≥0) : ℝ≥0∞) := by
          refine tsum_le_tsum fun A => ?_
          gcongr
          let S := Finset.univ.image fun s : Fin (n κ) → ZMod (2 ^ w κ) => A *ᵥ s
          have hS : S.card ≤ 2 ^ (w κ * n κ) := Finset.card_image_le.trans (by simp [hcard_dom])
          have hsum : ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ w κ))).bind fun b =>
              ProbComp.eval (lweZeroNoiseRangeDist n m w κ A b)) true =
              (S.card : ℝ≥0∞) / (((2 : ℝ≥0) ^ (w κ * m κ) : ℝ≥0) : ℝ≥0∞) := by
            simp only [lweZeroNoiseRangeDist, ProbComp.eval_pure, PMF.bind_apply, PMF.pure_apply,
              PMF.uniformOfFintype_apply, hcard_cod, tsum_fintype]
            rw [Finset.sum_congr rfl (g := fun b =>
                if b ∈ S then ((2 ^ (w κ * m κ) : ℕ) : ℝ≥0∞)⁻¹ else 0) (fun b _ => by
              by_cases hb : b ∈ S <;> simp [hb, show (∃ s, A *ᵥ s = b) ↔ b ∈ S by simp [S]])]
            simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
              div_eq_mul_inv]
            push_cast
            rfl
          rw [hsum]
          exact ENNReal.div_le_div_right (by exact_mod_cast hS) _
      _ = (((2 : ℝ≥0) ^ (w κ * n κ) : ℝ≥0) : ℝ≥0∞) /
            (((2 : ℝ≥0) ^ (w κ * m κ) : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  ennreal_to_nnreal [Game.succProbability] using hle_enn

/-- Exact noiseless-LWE advantage lower bound `1 - 2 ^ (w κ * n κ) / 2 ^ (w κ * m κ)` for
`lweZeroNoiseRangeDist`. -/
theorem one_sub_le_advantage_lweZeroNoiseRangeDist {n m w : ℕ → ℕ} (κ : ℕ) :
    (1 : ℝ≥0) - (2 : ℝ≥0) ^ (w κ * n κ) / (2 : ℝ≥0) ^ (w κ * m κ) ≤
      LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ) => LWE.noiseLaw (w κ) 0) (lweZeroNoiseRangeDist n m w κ) := by
  have hreal : Game.succProbability (LWE.realGame
      (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
      (PMF.pi fun _ : Fin (m κ) => LWE.noiseLaw (w κ) 0) (lweZeroNoiseRangeDist n m w κ)) = 1 := by
    rw [realGame_lweZeroNoiseRangeDist_eq]
    simp [Game.succProbability]
  have hrand : (Game.succProbability (LWE.randomGame (lweZeroNoiseRangeDist n m w κ)) : ℝ) ≤
      ((2 : ℝ≥0) ^ (w κ * n κ) / (2 : ℝ≥0) ^ (w κ * m κ) : ℝ) := by
    exact_mod_cast succProbability_randomGame_lweZeroNoiseRangeDist_le (n := n) (m := m) (w := w) κ
  refine tsub_le_iff_right.mpr ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_add, LWE.advantage, Game.coe_advantage,
    hreal, NNReal.coe_one]
  push_cast at hrand ⊢
  refine le_trans ?_ (add_le_add (le_abs_self _) le_rfl)
  linarith

/-- Computable finite-control noiseless-LWE distinguisher for `(n, m, w) = (1, 2, 2)` checking
whether any `s : Fin 4` satisfies `A *ᵥ s = b` modulo `4`. -/
@[expose] def lweZeroNoiseFixedDist :
    LWE.Distinguisher (fun _ => 1) (fun _ => 2) (fun _ => 2) := fun _ A b =>
  let hit (s : Fin 4) : Bool :=
    decide ((A 0 0).val * s.val % 4 = (b 0).val % 4 ∧ (A 1 0).val * s.val % 4 = (b 1).val % 4)
  pure (hit 0 || hit 1 || hit 2 || hit 3)

private theorem lweZeroNoiseFixedDist_eq_rangeDist (κ : ℕ)
    (A : _root_.Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 2))) (b : Fin 2 → ZMod (2 ^ 2)) :
    lweZeroNoiseFixedDist κ A b =
      lweZeroNoiseRangeDist (fun _ => 1) (fun _ => 2) (fun _ => 2) κ A b := by
  classical
  dsimp only [lweZeroNoiseFixedDist, lweZeroNoiseRangeDist]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    have hmem : ∃ s : Fin 4,
        (A 0 0).val * s.val % 4 = (b 0).val % 4 ∧
          (A 1 0).val * s.val % 4 = (b 1).val % 4 := by
      rcases h with ((h0 | h1) | h2) | h3
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
    rcases hmem with ⟨s, h0, h1⟩
    refine ⟨fun _ => (s.val : ZMod (2 ^ 2)), ?_⟩
    ext i
    have hcast (x y : ZMod (2 ^ 2)) (hmod : x.val * s.val % 4 = y.val % 4) :
        x * (s.val : ZMod (2 ^ 2)) = y := by
      apply ZMod.val_injective
      rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.val_natCast,
        ← Nat.mod_eq_of_lt (ZMod.val_lt y)]
      exact hmod
    fin_cases i
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      exact hcast (A 0 0) (b 0) h0
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      exact hcast (A 1 0) (b 1) h1
  · rintro ⟨sv, hsv⟩
    let sv0 : ℕ := (sv 0).val
    have hsv0 : sv0 < 4 := ZMod.val_lt _
    have hcheck (i : Fin 2) : (A i 0).val * sv0 % 4 = (b i).val % 4 := by
      have hi := congrFun hsv i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one] at hi
      have hvm : (A i 0 * sv 0).val = (A i 0).val * sv0 % 4 := ZMod.val_mul _ _
      exact hvm.symm.trans
        ((congrArg ZMod.val hi).trans (Nat.mod_eq_of_lt (ZMod.val_lt (b i))).symm)
    have h0 := hcheck 0
    have h1 := hcheck 1
    interval_cases sv0 <;> simp_all

private theorem binaryEntry_augmented_target
    (x : LWE.Input (fun _ => 1) (fun _ => 2) (fun _ => 2)) (i : Fin 2) :
    Cslib.Matrix.binaryEntry 2 2
        (Cslib.Matrix.toBinary (LWE.augmentedMatrix x.matrix x.target)) i.val 0 =
      (x.target i).val := by
  have h := LWE.binaryEntry_toBinary_augmentedMatrix_zero x.matrix x.target i
  have hlt := Cslib.Matrix.binaryEntry_lt 2 2
    (Cslib.Matrix.toBinary (LWE.augmentedMatrix x.matrix x.target)) i.val 0
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (by simpa using hlt)] using congrArg ZMod.val h

private theorem binaryEntry_augmented_matrix
    (x : LWE.Input (fun _ => 1) (fun _ => 2) (fun _ => 2)) (i : Fin 2) :
    Cslib.Matrix.binaryEntry 2 2
        (Cslib.Matrix.toBinary (LWE.augmentedMatrix x.matrix x.target)) i.val 1 =
      (x.matrix i 0).val := by
  have h := LWE.binaryEntry_toBinary_augmentedMatrix_succ x.matrix x.target i 0
  have hlt := Cslib.Matrix.binaryEntry_lt 2 2
    (Cslib.Matrix.toBinary (LWE.augmentedMatrix x.matrix x.target)) i.val 1
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (by simpa using hlt)] using congrArg ZMod.val h

/-- `lweZeroNoiseFixedDist` is uniform strict PPT (`LWE.Distinguisher.IsPPT`) on `LWE.encInput`. -/
theorem isPPT_lweZeroNoiseFixedDist : lweZeroNoiseFixedDist.IsPPT := by
  let wordOf (x : LWE.Input (fun _ => 1) (fun _ => 2) (fun _ => 2)) : List Bool :=
    Cslib.Matrix.toBinary (LWE.augmentedMatrix x.matrix x.target)
  let hit (w : List Bool) (s : ℕ) : Bool :=
    decide (Cslib.Matrix.binaryEntry 2 2 w 0 1 * s % 4 = Cslib.Matrix.binaryEntry 2 2 w 0 0 % 4 ∧
      Cslib.Matrix.binaryEntry 2 2 w 1 1 * s % 4 = Cslib.Matrix.binaryEntry 2 2 w 1 0 % 4)
  have hword : ComputableInPolyTime wordOf
      (LWE.encInput (fun _ => 1) (fun _ => 2) (fun _ => 2)) encBits :=
    LWE.computableInPolyTime_augmentedWord
  have hcomp : IsPPTOn (LWE.encInput (fun _ => 1) (fun _ => 2) (fun _ => 2)) encBool
      (fun x => pure (hit (wordOf x) 0 || hit (wordOf x) 1 ||
        hit (wordOf x) 2 || hit (wordOf x) 3)) := by
    dsimp only [hit]
    realize_ppt
  refine hcomp.congr fun x => ?_
  dsimp only [lweZeroNoiseFixedDist, hit, wordOf]
  have ht0 := by simpa using binaryEntry_augmented_target x 0
  have ht1 := by simpa using binaryEntry_augmented_target x 1
  have hm0 := by simpa using binaryEntry_augmented_matrix x 0
  have hm1 := by simpa using binaryEntry_augmented_matrix x 1
  simp only [ht0, ht1, hm0, hm1, Fin.val_zero, Fin.val_one, Fin.val_two]
  rfl

/-- Exact `3 / 4` advantage lower bound for `lweZeroNoiseFixedDist` under noiseless `η = 0`. -/
theorem three_quarters_le_advantage_lweZeroNoiseFixedDist (κ : ℕ) :
    (3 / 4 : ℝ≥0) ≤
      LWE.advantage (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2)))
        (PMF.pi fun _ : Fin 2 => LWE.noiseLaw 2 0) (lweZeroNoiseFixedDist κ) := by
  have heq :
      LWE.advantage (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2)))
          (PMF.pi fun _ : Fin 2 => LWE.noiseLaw 2 0) (lweZeroNoiseFixedDist κ) =
        LWE.advantage (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2)))
          (PMF.pi fun _ : Fin 2 => LWE.noiseLaw 2 0)
          (lweZeroNoiseRangeDist (fun _ => 1) (fun _ => 2) (fun _ => 2) κ) := by
    simp only [LWE.advantage, LWE.realGame, LWE.randomGame, LWE.eval_realExperiment,
      LWE.eval_randomExperiment, lweZeroNoiseFixedDist_eq_rangeDist]
  rw [heq]
  have h := one_sub_le_advantage_lweZeroNoiseRangeDist (n := fun _ => 1) (m := fun _ => 2)
    (w := fun _ => 2) κ
  exact le_trans (le_tsub_of_add_le_right (by norm_num)) h

/-- There exists a single polynomially bounded finite-control profile `B` refuting concrete
`WithinLWEControl` security at `(1, 2, 2)` under noiseless `LWE.noiseLaw 2 0` at every `κ`
whenever `ε κ B < 3 / 4`. -/
theorem exists_controlProfile_not_lwe_indistinguishableWithin_fixedZeroNoise :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0} (κ : ℕ), ε κ B < 3 / 4 →
        ¬ Game.IndistinguishableWithin
          (fun (D : LWE.Distinguisher (fun _ => 1) (fun _ => 2) (fun _ => 2)) κ =>
            LWE.realGame (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2)))
              (PMF.pi fun _ : Fin 2 => LWE.noiseLaw 2 0) (D κ))
          (fun (D : LWE.Distinguisher (fun _ => 1) (fun _ => 2) (fun _ => 2)) κ =>
            LWE.randomGame (D κ))
          (WithinLWEControl (fun _ => 1) (fun _ => 2) (fun _ => 2)) ε := by
  obtain ⟨B, hBpoly, hB⟩ := exists_withinControlProfile_of_isPPTOn isPPT_lweZeroNoiseFixedDist
  exact ⟨B, hBpoly, fun κ hlt => Game.IndistinguishableWithin.not_of_lt κ B _ (hB κ)
    (lt_of_lt_of_le hlt (three_quarters_le_advantage_lweZeroNoiseFixedDist κ))⟩

end LWE

/-- Unconditional refutation of asymptotic `DecisionLWE` at `(1, 2, 2)` under noiseless
`LWE.noiseLaw 2 0`. -/
theorem not_decisionLWE_fixedZeroNoise :
    ¬ DecisionLWE (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => LWE.noiseLaw 2 0) :=
  fun hdec => not_negligible_const (c := (3 / 4 : ℝ≥0)) (by norm_num)
    (negligible_of_le (hdec LWE.lweZeroNoiseFixedDist LWE.isPPT_lweZeroNoiseFixedDist)
      LWE.three_quarters_le_advantage_lweZeroNoiseFixedDist)

end Cslib.Crypto
