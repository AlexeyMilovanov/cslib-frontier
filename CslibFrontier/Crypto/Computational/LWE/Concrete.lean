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
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.BitString.ZModPow2
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-control concrete Decision-LWE bridges and noiseless refutations

Provides the shared finite-control admissibility predicate `LWE.WithinLWEControl` over
`LWE.encInput`, word-to-typed finite-control lifts (`LWE.withinLWEControl_ofWords`,
`LWE.withinControlProfileUpTo_lwe_ofWords`), asymptotic recovery of `DecisionLWEWithErrors` and
`DecisionLWE` (`decisionLWEWithErrors_of_controlWithin`, `decisionLWE_of_controlWithin`), and
explicit noiseless (`η = 0`) LWE sharpness/refutation witnesses (`LWE.lweZeroNoiseRangeDist`,
`LWE.lweZeroNoiseFixedDist`,
`LWE.exists_controlProfile_not_lwe_indistinguishableWithin_fixedZeroNoise`,
`not_decisionLWE_fixedZeroNoise`, `LWE.lweParityOneDistinguisher`,
`LWE.not_decisionLWEWithin_of_noiseless`, and `not_decisionLWE_of_noiseless`, `#4088`, `#5285`).

## Scope

* All concrete admissibility predicates here use fixed finite-control profiles (`ControlProfile` /
  `WithinControlProfile`, `#5285`) rather than unbounded-control halting-time predicates.
* `LWE.lweZeroNoiseRangeDist` is a `noncomputable` information-theoretic range-membership
  distinguisher, whereas `LWE.lweZeroNoiseFixedDist` and `LWE.lweParityOneDistinguisher` are
  computable uniform strict-PPT distinguishers (`LWE.isPPT_lweZeroNoiseFixedDist`,
  `LWE.isPPT_lweParityOneDistinguisher`) refuting concrete `Game.IndistinguishableWithin` LWE
  bounds (`LWE.exists_controlProfile_not_lwe_indistinguishableWithin_fixedZeroNoise`,
  `LWE.not_decisionLWEWithin_of_noiseless`), and `not_decisionLWE_of_noiseless` refutes asymptotic
  `DecisionLWE` for any `n k = 1, 0 < w k, η k = 0` schedule without computability assumptions on
  `m` or `w` and including `m k = 0`.

## Main definitions

* `Cslib.Crypto.LWE.lweEncInputLen`: exact bit length of `LWE.encInput n m w x`.
* `Cslib.Crypto.LWE.WithinLWEControl`: finite-control admissibility predicate for
  `LWE.Distinguisher n m w` over `LWE.encInput`.
* `Cslib.Crypto.LWE.lweZeroNoiseRangeDist`: parameterized noiseless-LWE range distinguisher.
* `Cslib.Crypto.LWE.lweZeroNoiseFixedDist`: computable strict-PPT noiseless-LWE distinguisher at
  `(n, m, w) = (1, 2, 2)`.
* `Cslib.Crypto.LWE.lweParityOneDistinguisher`: computable strict-PPT `n = 1` mod-`2` parity
  distinguisher on `(m + 1)`-sample `DecisionLWE`.

## Main results

* `Cslib.Crypto.LWE.length_lweEncInput_eq`: exact length formula for `LWE.encInput n m w x`.
* `Cslib.Crypto.LWE.withinLWEControl_ofWords`,
  `Cslib.Crypto.LWE.withinControlProfileUpTo_lwe_ofWords`: word-level to typed `LWE` finite-control
  lifts.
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
* `Cslib.Crypto.LWE.isPPT_lweParityOneDistinguisher`,
  `Cslib.Crypto.LWE.succProbability_realEnsemble_lweParityOne`,
  `Cslib.Crypto.LWE.succProbability_uniformEnsemble_lweParityOne_le`,
  `Cslib.Crypto.LWE.advantage_lweParityOne_ge`,
  `Cslib.Crypto.LWE.not_decisionLWEWithin_of_noiseless`,
  `Cslib.Crypto.not_decisionLWE_of_noiseless`: parameterized noiseless `n = 1` parity attacks and
  unconditional asymptotic `DecisionLWE` refutation.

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

/-- Any word-level finite-control distinguisher `W` yields a typed `LWE.Distinguisher.ofWords W`
within the same finite-control profile `B`. -/
theorem withinLWEControl_ofWords {n m w : ℕ → ℕ} {κ : ℕ}
    {B : ControlProfile} {W : Crypto.Distinguisher}
    (hW : WithinDistinguisherControl κ B W) :
    WithinLWEControl n m w κ B (LWE.Distinguisher.ofWords W) := by
  rcases hW with ⟨k, State, hfin, machine, hk, hs, hrun⟩
  exact ⟨k, State, hfin, machine, hk, hs, fun x => hrun (LWE.Input.words x)⟩

/-- Scalar length-capped variant of `withinLWEControl_ofWords`. -/
theorem withinControlProfileUpTo_lwe_ofWords {n m w maxLen : ℕ → ℕ} {κ : ℕ}
    {b : Probability.StageControlBudget} {W : Crypto.Distinguisher}
    (hW : WithinControlProfileUpTo (encProd encUnary encBits) encBool
      maxLen κ b fun x => W x.1 x.2) :
    WithinControlProfileUpTo (LWE.encInput n m w) encBool maxLen κ
      b fun x => (LWE.Distinguisher.ofWords W) x.secParam x.matrix x.target := by
  rcases hW with ⟨T, hT, k, State, hfin, machine, hk, hs, hrun⟩
  exact ⟨T, hT, k, State, hfin, machine, hk, hs, fun x => hrun (LWE.Input.words x)⟩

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

/-! ### Parameterized strict-PPT parity break for noiseless `DecisionLWE` -/

/-- Uniform strict-PPT `n = 1` parity distinguisher checking whether `[b | A]` satisfies
`b_i ≡ A_{i,0} * s₀ (mod 2)` for either `s₀ = 0` or `s₀ = 1` across all `m + 1` rows. -/
@[expose] def lweParityOneDistinguisher (m w : ℕ → ℕ) : Crypto.Distinguisher :=
  fun security lweWord =>
    let allZero := (List.range (m security + 1)).all fun i =>
      Cslib.Matrix.binaryEntry 2 (w security) lweWord i 0 % 2 == 0
    let allEq := (List.range (m security + 1)).all fun i =>
      Cslib.Matrix.binaryEntry 2 (w security) lweWord i 0 % 2 ==
        Cslib.Matrix.binaryEntry 2 (w security) lweWord i 1 % 2
    pure (allZero || allEq)

/-- Whenever `m` and `w` are unary polynomial-time computable, `lweParityOneDistinguisher m w` is
uniform strict PPT. -/
theorem isPPT_lweParityOneDistinguisher {m w : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    IsPPT encBool (lweParityOneDistinguisher m w) := by
  have _ := hm
  have _ := hw
  realize_ppt [lweParityOneDistinguisher]

private theorem lweParityOne_ofWords_eq {n m w : ℕ} (hn : n = 1)
    (A : _root_.Matrix (Fin (m + 1)) (Fin n) (ZMod (2 ^ w)))
    (b : Fin (m + 1) → ZMod (2 ^ w)) :
    lweParityOneDistinguisher (fun _ => m) (fun _ => w) 0
        (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) =
      pure (decide (∀ i : Fin (m + 1), (b i).val % 2 = 0) ||
        decide (∀ i : Fin (m + 1), (b i).val % 2 = (A i ⟨0, by omega⟩).val % 2)) := by
  subst hn
  have hzero : ∀ i : Fin (m + 1),
      Cslib.Matrix.binaryEntry 2 w (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) i.val 0 =
        (b i).val := fun i => by
    rw [← ZMod.val_natCast_of_lt (Cslib.Matrix.binaryEntry_lt 2 w _ i.val 0)]
    exact congrArg ZMod.val (LWE.binaryEntry_toBinary_augmentedMatrix_zero A b i)
  have hone : ∀ i : Fin (m + 1),
      Cslib.Matrix.binaryEntry 2 w (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) i.val 1 =
        (A i ⟨0, by omega⟩).val := fun i => by
    rw [← ZMod.val_natCast_of_lt (Cslib.Matrix.binaryEntry_lt 2 w _ i.val 1)]
    exact congrArg ZMod.val (LWE.binaryEntry_toBinary_augmentedMatrix_succ A b i ⟨0, by omega⟩)
  unfold lweParityOneDistinguisher
  dsimp only
  congr 1
  refine congrArg₂ (· || ·) ?_ ?_
  · rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq]
    refine ⟨fun h i => ?_, fun h i hi => ?_⟩
    · simpa [hzero i] using h i.val i.isLt
    · simpa [hzero ⟨i, hi⟩] using h ⟨i, hi⟩
  · rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq]
    refine ⟨fun h i => ?_, fun h i hi => ?_⟩
    · simpa [hzero i, hone i] using h i.val i.isLt
    · simpa [hzero ⟨i, hi⟩, hone ⟨i, hi⟩] using h ⟨i, hi⟩

/-- At `n security = 1` and `η security = 0`, `lweParityOneDistinguisher` accepts the real LWE
ensemble with probability `1`. -/
theorem succProbability_realEnsemble_lweParityOne {n m w η : ℕ → ℕ} {security : ℕ}
    (hn : n security = 1) (hη : η security = 0) :
    Game.succProbability (distinguishingGame
      (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) security)
      (lweParityOneDistinguisher m w security)) = 1 := by
  rw [Game.succProbability_eq_one_iff, LWE.distinguishingGame_realEnsemble, LWE.realGame,
    hη, LWE.pi_noiseLaw_zero]
  simp only [pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ => ?_
  rw [LWE.eval_realExperiment]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun A _ => ?_
  have heq : lweParityOneDistinguisher m w security
        (Cslib.Matrix.toBinary (LWE.augmentedMatrix A (A *ᵥ s + 0))) =
      lweParityOneDistinguisher (fun _ => m security) (fun _ => w security) 0
        (Cslib.Matrix.toBinary (LWE.augmentedMatrix A (A *ᵥ s + 0))) := by
    simp only [lweParityOneDistinguisher]
  rw [LWE.Distinguisher.ofWords, heq, lweParityOne_ofWords_eq hn]
  simp only [ProbComp.eval_pure]
  congr 1
  simp only [Bool.or_eq_true, decide_eq_true_eq, add_zero, _root_.Matrix.mulVec, dotProduct]
  rcases Nat.eq_zero_or_pos (w security) with hw0 | hw
  · refine Or.inl fun i => ?_
    have hlt : (∑ j : Fin (n security), A i j * s j).val < 1 := by
      simpa [hw0] using ZMod.val_lt (∑ j : Fin (n security), A i j * s j)
    omega
  · have hmod : ∀ x y : ZMod (2 ^ w security),
        (x * y).val % 2 = (x.val % 2) * (y.val % 2) % 2 := fun x y => by
      rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 hw.ne'), Nat.mul_mod]
    have his : ∀ i,
        (∑ j : Fin (n security), A i j * s j) = A i ⟨0, by omega⟩ * s ⟨0, by omega⟩ :=
      fun i => Fintype.sum_eq_single ⟨0, by omega⟩ fun j hj =>
        absurd (Fin.ext (by omega : j.val = (⟨0, by omega⟩ : Fin (n security)).val)) hj
    rcases Nat.mod_two_eq_zero_or_one (s ⟨0, by omega⟩).val with hs0 | hs1
    · exact Or.inl fun i => by rw [his, hmod, hs0, Nat.mul_zero, Nat.zero_mod]
    · exact Or.inr fun i => by
        rw [his, hmod, hs1, Nat.mul_one, Nat.mod_mod_of_dvd _ (by norm_num)]

private theorem map_parity_zmod_two_pow {w : ℕ} (hw : 0 < w) :
    (PMF.uniformOfFintype (ZMod (2 ^ w))).map (fun x => decide (x.val % 2 = 0)) =
      PMF.uniformOfFintype Bool := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  have hhead : ∀ x : ZMod (2 ^ (k + 1)),
      decide (x.val % 2 = 0) = !((Cslib.BitString.lowBits (k + 1) x.val).headD true) := fun x => by
    simp only [Cslib.BitString.lowBits, List.range_succ_eq_map, List.map_cons, List.headD_cons,
      Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x.val with h | h <;> simp [h]
  have hmap : (PMF.uniformOfFintype (ZMod (2 ^ (k + 1)))).map
        (fun x => (Cslib.BitString.lowBits (k + 1) x.val).headD true) =
      PMF.uniformOfFintype Bool := by
    rw [← Function.comp_def (fun l : List Bool => l.headD true), ← PMF.map_comp,
      Cslib.BitString.uniformOfFintype_map_lowBits, Cslib.BitString.uniformList_succ]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, List.headD_cons]
    ext b
    cases b <;> simp [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, PMF.tsum_coe]
  let notEquiv : Bool ≃ Bool :=
    { toFun := (! ·), invFun := (! ·), left_inv := Bool.not_not, right_inv := Bool.not_not }
  calc (PMF.uniformOfFintype (ZMod (2 ^ (k + 1)))).map (fun x => decide (x.val % 2 = 0))
      = ((PMF.uniformOfFintype (ZMod (2 ^ (k + 1)))).map
          (fun x => (Cslib.BitString.lowBits (k + 1) x.val).headD true)).map notEquiv := by
        simp only [PMF.map_comp, Function.comp_def, hhead]
        rfl
    _ = (PMF.uniformOfFintype Bool).map notEquiv := by rw [hmap]
    _ = PMF.uniformOfFintype Bool :=
        Probability.PMF.uniformOfFintype_map_equiv notEquiv

private theorem prob_all_parity_eq_target {m w : ℕ} (hw : 0 < w) (t : Fin m → Bool) :
    (PMF.uniformOfFintype (Fin m → ZMod (2 ^ w))).toOuterMeasure
        {b | ∀ i : Fin m, decide ((b i).val % 2 = 0) = t i} =
      (2 : ℝ≥0∞)⁻¹ ^ m := by
  let g : (Fin m → ZMod (2 ^ w)) → (Fin m → Bool) := fun b i => decide ((b i).val % 2 = 0)
  have hmap : (PMF.uniformOfFintype (Fin m → ZMod (2 ^ w))).map g =
      PMF.uniformOfFintype (Fin m → Bool) := by
    dsimp only [g]
    rw [← Probability.PMF.pi_uniformOfFintype,
      ← Probability.PMF.pi_map (fun _ : Fin m => PMF.uniformOfFintype (ZMod (2 ^ w)))
        (fun _ (x : ZMod (2 ^ w)) => decide (x.val % 2 = 0))]
    simp_rw [map_parity_zmod_two_pow hw]
    exact Probability.PMF.pi_uniformOfFintype
  have hmem : ∀ b, b ∈ {b : Fin m → ZMod (2 ^ w) | ∀ i, decide ((b i).val % 2 = 0) = t i} ↔
      g b = t := fun b => by simp [g, funext_iff]
  rw [show {b : Fin m → ZMod (2 ^ w) | ∀ i, decide ((b i).val % 2 = 0) = t i} = g ⁻¹' {t} by
      ext b; simp [hmem]]
  rw [← PMF.toOuterMeasure_map_apply, hmap, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [ENNReal.inv_pow]

private theorem lweParityOne_uniform_row_le {n₀ m w : ℕ} (hn : n₀ = 1) (hw : 0 < w)
    (A : _root_.Matrix (Fin (m + 1)) (Fin n₀) (ZMod (2 ^ w))) :
    ((PMF.uniformOfFintype (Fin (m + 1) → ZMod (2 ^ w))).bind fun b =>
        PMF.pure (decide (∀ i, (b i).val % 2 = 0) ||
          decide (∀ i, (b i).val % 2 = (A i ⟨0, by omega⟩).val % 2))) true ≤
      (2 : ℝ≥0∞)⁻¹ ^ m := by
  let μb := PMF.uniformOfFintype (Fin (m + 1) → ZMod (2 ^ w))
  let S₀ : Set (Fin (m + 1) → ZMod (2 ^ w)) :=
    {b | ∀ i, decide ((b i).val % 2 = 0) = true}
  let S₁ : Set (Fin (m + 1) → ZMod (2 ^ w)) :=
    {b | ∀ i, decide ((b i).val % 2 = 0) = decide ((A i ⟨0, by omega⟩).val % 2 = 0)}
  have hbind : (μb.bind fun b => PMF.pure (decide (∀ i, (b i).val % 2 = 0) ||
      decide (∀ i, (b i).val % 2 = (A i ⟨0, by omega⟩).val % 2))) true =
      μb.toOuterMeasure (S₀ ∪ S₁) := by
    rw [PMF.toOuterMeasure_apply, PMF.bind_apply]
    refine tsum_congr fun b => ?_
    by_cases hb : b ∈ S₀ ∪ S₁
    · have hdec : (decide (∀ i, (b i).val % 2 = 0) ||
          decide (∀ i, (b i).val % 2 = (A i ⟨0, by omega⟩).val % 2)) = true := by
        rcases hb with h0 | h1
        · simp [decide_eq_true fun i => by simpa using h0 i]
        · have hmatch : ∀ i : Fin (m + 1), (b i).val % 2 = (A i ⟨0, by omega⟩).val % 2 :=
              fun i => by
            have hi := h1 i
            rcases Nat.mod_two_eq_zero_or_one (b i).val with hb0 | hb1 <;>
              rcases Nat.mod_two_eq_zero_or_one (A i ⟨0, by omega⟩).val with ha0 | ha1 <;>
              simp_all
          simp [hmatch]
      simp [Set.indicator_of_mem hb, hdec]
    · have hdec : (decide (∀ i, (b i).val % 2 = 0) ||
          decide (∀ i, (b i).val % 2 = (A i ⟨0, by omega⟩).val % 2)) = false := by
        by_contra h
        simp only [Bool.not_eq_false, Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h0 | h1
        · exact hb (Or.inl fun i => by simp [h0 i])
        · exact hb (Or.inr fun i => by simp [h1 i])
      simp [Set.indicator_of_notMem hb, hdec]
  rw [hbind]
  refine (MeasureTheory.measure_union_le S₀ S₁).trans ?_
  rw [prob_all_parity_eq_target hw, prob_all_parity_eq_target hw, ← two_mul, pow_succ', ← mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (by norm_num), one_mul]

/-- At `n security = 1` and `0 < w security`, `lweParityOneDistinguisher` accepts the uniform
ensemble with probability at most `1 / 2 ^ (m security)`. -/
theorem succProbability_uniformEnsemble_lweParityOne_le {n m w : ℕ → ℕ} {security : ℕ}
    (hn : n security = 1) (hw : 0 < w security) :
    Game.succProbability (distinguishingGame
      (LWE.uniformEnsemble n (fun k => m k + 1) w security)
      (lweParityOneDistinguisher m w security)) ≤ (1 : ℝ≥0) / 2 ^ m security := by
  have hle : (distinguishingGame
      (LWE.uniformEnsemble n (fun k => m k + 1) w security)
      (lweParityOneDistinguisher m w security)) true ≤ (1 : ℝ≥0∞) / 2 ^ m security := by
    rw [LWE.distinguishingGame_uniformEnsemble, LWE.randomGame, LWE.eval_randomExperiment]
    refine Probability.PMF.bind_apply_le_on_support _ fun A _ => ?_
    have hev : (fun b : Fin (m security + 1) → ZMod (2 ^ w security) =>
        ProbComp.eval (LWE.Distinguisher.ofWords (n := n) (m := fun k => m k + 1) (w := w)
          (lweParityOneDistinguisher m w) security A b)) =
        fun b => PMF.pure (decide (∀ i, (b i).val % 2 = 0) ||
          decide (∀ i, (b i).val % 2 = (A i ⟨0, by omega⟩).val % 2)) := funext fun b => by
      change ProbComp.eval (lweParityOneDistinguisher m w security
        (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b))) = _
      have hW : lweParityOneDistinguisher m w security
            (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) =
          lweParityOneDistinguisher (fun _ => m security) (fun _ => w security) 0
            (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) := rfl
      rw [hW, lweParityOne_ofWords_eq hn, ProbComp.eval_pure]
    rw [hev]
    exact (lweParityOne_uniform_row_le hn hw A).trans_eq (by rw [one_div, ENNReal.inv_pow])
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Advantage lower bound `1 - 1 / 2 ^ (m security)` for `lweParityOneDistinguisher` on noiseless
`(m + 1)`-sample LWE at `n security = 1`, `0 < w security`, `η security = 0`. -/
theorem advantage_lweParityOne_ge {n m w η : ℕ → ℕ} {security : ℕ}
    (hn : n security = 1) (hw : 0 < w security) (hη : η security = 0) :
    1 - (1 : ℝ≥0) / 2 ^ m security ≤
      Game.advantage
        (distinguishingGame
          (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) security)
          (lweParityOneDistinguisher m w security))
        (distinguishingGame
          (LWE.uniformEnsemble n (fun k => m k + 1) w security)
          (lweParityOneDistinguisher m w security)) := by
  have h1 := succProbability_realEnsemble_lweParityOne (m := m) (w := w) hn hη
  have h2 := succProbability_uniformEnsemble_lweParityOne_le (n := n) (m := m) (w := w) hn hw
  have hpow1 : (1 : ℝ≥0) / 2 ^ m security ≤ 1 :=
    div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  have h2R : (Game.succProbability (distinguishingGame
      (LWE.uniformEnsemble n (fun k => m k + 1) w security)
      (lweParityOneDistinguisher m w security)) : ℝ) ≤ 1 / (2 : ℝ) ^ m security := by
    simpa using NNReal.coe_le_coe.mpr h2
  rw [← NNReal.coe_le_coe, NNReal.coe_sub hpow1, Game.coe_advantage, h1]
  push_cast
  exact (by linarith : (1 : ℝ) - 1 / (2 : ℝ) ^ m security ≤
    1 - (Game.succProbability (distinguishingGame
      (LWE.uniformEnsemble n (fun k => m k + 1) w security)
      (lweParityOneDistinguisher m w security)) : ℝ)).trans (le_abs_self _)

/-- Concrete refutation for any resource predicate `Within` admitting
`lweParityOneDistinguisher m w` at `(security, r)` with budget
`ε security r < 1 - 1 / 2 ^ m security` when `n security = 1`, `0 < w security`, and
`η security = 0`. -/
theorem not_decisionLWEWithin_of_noiseless {Resource : Type*} {n m w η : ℕ → ℕ}
    {Within : ℕ → Resource → Crypto.Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    {security : ℕ} {r : Resource}
    (hwWithin : Within security r (lweParityOneDistinguisher m w))
    (hn : n security = 1) (hw : 0 < w security) (hη : η security = 0)
    (hε : ε security r < 1 - (1 : ℝ≥0) / 2 ^ m security) :
    ¬ Game.IndistinguishableWithin
      (fun D k => distinguishingGame
        (LWE.realEnsemble n (fun j => m j + 1) w (fun j => LWE.noiseLaw (w j) (η j)) k) (D k))
      (fun D k => distinguishingGame (LWE.uniformEnsemble n (fun j => m j + 1) w k) (D k))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt security r (lweParityOneDistinguisher m w) hwWithin
    (hε.trans_le (advantage_lweParityOne_ge hn hw hη))

end LWE

/-- Unconditional refutation of asymptotic `DecisionLWE` at `(1, 2, 2)` under noiseless
`LWE.noiseLaw 2 0`. -/
theorem not_decisionLWE_fixedZeroNoise :
    ¬ DecisionLWE (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => LWE.noiseLaw 2 0) :=
  fun hdec => not_negligible_const (c := (3 / 4 : ℝ≥0)) (by norm_num)
    (negligible_of_le (hdec LWE.lweZeroNoiseFixedDist LWE.isPPT_lweZeroNoiseFixedDist)
      LWE.three_quarters_le_advantage_lweZeroNoiseFixedDist)

private def lweFirstBitFalse : Crypto.Distinguisher :=
  fun _ word => pure !(word.headD true)

private theorem isPPT_lweFirstBitFalse : IsPPT encBool lweFirstBitFalse := by
  unfold lweFirstBitFalse
  realize_ppt

private theorem headD_toBinary_augmentedMatrix {n m w : ℕ} (hw : 0 < w)
    (A : _root_.Matrix (Fin (m + 1)) (Fin n) (ZMod (2 ^ w)))
    (b : Fin (m + 1) → ZMod (2 ^ w)) :
    (!(Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)).headD true) =
      decide ((b 0).val % 2 = 0) := by
  rw [Cslib.Matrix.toBinary_eq]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  simp only [List.ofFn_succ, List.flatten_cons, List.cons_append, List.headD_cons, Fin.val_zero,
    LWE.augmentedMatrix, Fin.cons_zero, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one (b 0).val with h | h <;> simp [h]

private theorem map_parity_pi_coord {ι : Type*} [DecidableEq ι] [Fintype ι] {w : ℕ}
    (hw : 0 < w) (i₀ : ι) :
    (PMF.uniformOfFintype (ι → ZMod (2 ^ w))).map (fun f => decide ((f i₀).val % 2 = 0)) =
      PMF.uniformOfFintype Bool := by
  rw [← Function.comp_def (fun x : ZMod (2 ^ w) => decide (x.val % 2 = 0)), ← PMF.map_comp,
    ← Probability.PMF.pi_uniformOfFintype, Probability.PMF.pi_map_eval,
    LWE.map_parity_zmod_two_pow hw]

private theorem succProbability_uniformEnsemble_lweFirstBitFalse {n m w : ℕ → ℕ} {security : ℕ}
    (hw : 0 < w security) :
    Game.succProbability (distinguishingGame
      (LWE.uniformEnsemble n (fun k => m k + 1) w security)
      (lweFirstBitFalse security)) = 1 / 2 := by
  rw [LWE.distinguishingGame_uniformEnsemble, LWE.randomGame, LWE.eval_randomExperiment]
  have hrow : ∀ A : _root_.Matrix (Fin (m security + 1)) (Fin (n security)) (ZMod (2 ^ w security)),
      (PMF.uniformOfFintype (Fin (m security + 1) → ZMod (2 ^ w security))).bind
        (fun b => ProbComp.eval (LWE.Distinguisher.ofWords (n := n) (m := fun k => m k + 1)
          (w := w) lweFirstBitFalse security A b)) = PMF.uniformOfFintype Bool := fun A => by
    simp_rw [LWE.Distinguisher.ofWords, lweFirstBitFalse, ProbComp.eval_pure]
    simp_rw [headD_toBinary_augmentedMatrix hw]
    exact (PMF.bind_pure_comp _ _).trans (map_parity_pi_coord hw 0)
  simp_rw [hrow, PMF.bind_const]
  exact Game.succProbability_eq_iff_apply_true_eq.mpr (by simp [PMF.uniformOfFintype_apply])

private theorem succProbability_realEnsemble_lweFirstBitFalse {n m w η : ℕ → ℕ} {security : ℕ}
    (hn : n security = 1) (hw : 0 < w security) (hη : η security = 0) :
    Game.succProbability (distinguishingGame
      (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) security)
      (lweFirstBitFalse security)) = 3 / 4 := by
  rw [LWE.distinguishingGame_realEnsemble, LWE.realGame, hη, LWE.pi_noiseLaw_zero]
  simp only [PMF.monad_bind_eq_bind, PMF.pure_bind]
  simp_rw [LWE.eval_realExperiment, LWE.Distinguisher.ofWords, lweFirstBitFalse, ProbComp.eval_pure]
  simp_rw [headD_toBinary_augmentedMatrix hw]
  have hmul (x y : ZMod (2 ^ w security)) :
      decide ((x * y).val % 2 = 0) = (decide (x.val % 2 = 0) || decide (y.val % 2 = 0)) := by
    have hmod : (x * y).val % 2 = ((x.val % 2) * (y.val % 2)) % 2 := by
      rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 hw.ne'), Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one x.val with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y.val with hy | hy <;> simp [hmod, hx, hy]
  have hsum (A : _root_.Matrix (Fin (m security + 1)) (Fin (n security)) (ZMod (2 ^ w security)))
      (s : Fin (n security) → ZMod (2 ^ w security)) :
      (A *ᵥ s + 0) 0 = A 0 ⟨0, by omega⟩ * s ⟨0, by omega⟩ := by
    simpa [_root_.Matrix.mulVec, dotProduct] using Fintype.sum_eq_single ⟨0, by omega⟩ fun j hj =>
      absurd (Fin.ext (by omega : j.val = (⟨0, by omega⟩ : Fin (n security)).val)) hj
  simp_rw [hsum, hmul]
  have hA : (PMF.uniformOfFintype (_root_.Matrix (Fin (m security + 1)) (Fin (n security))
        (ZMod (2 ^ w security)))).map (fun A => decide ((A 0 ⟨0, by omega⟩).val % 2 = 0)) =
      PMF.uniformOfFintype Bool := by
    change ((PMF.uniformOfFintype (Fin (m security + 1) → Fin (n security) →
        ZMod (2 ^ w security))).map (fun A => decide (((A 0) ⟨0, by omega⟩).val % 2 = 0))) = _
    rw [← Function.comp_def (fun r : Fin (n security) → ZMod (2 ^ w security) =>
        decide ((r ⟨0, by omega⟩).val % 2 = 0)), ← PMF.map_comp,
      ← Probability.PMF.pi_uniformOfFintype, Probability.PMF.pi_map_eval]
    exact map_parity_pi_coord hw (⟨0, by omega⟩ : Fin (n security))
  rw [show ((PMF.uniformOfFintype (Fin (n security) → ZMod (2 ^ w security))).bind fun s =>
      (PMF.uniformOfFintype (_root_.Matrix (Fin (m security + 1)) (Fin (n security))
        (ZMod (2 ^ w security)))).bind fun A =>
        PMF.pure (decide ((A 0 ⟨0, by omega⟩).val % 2 = 0) ||
          decide ((s ⟨0, by omega⟩).val % 2 = 0))) =
      ((PMF.uniformOfFintype Bool).bind fun bs =>
        (PMF.uniformOfFintype Bool).bind fun ba => PMF.pure (ba || bs)) from by
    nth_rw 1 [← map_parity_pi_coord hw (⟨0, by omega⟩ : Fin (n security))]
    rw [← hA]
    simp only [PMF.bind_map, Function.comp_def]]
  refine Game.succProbability_eq_iff_apply_true_eq.mpr ?_
  simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, PMF.pure_apply,
    Fintype.card_bool, Fintype.sum_bool, Bool.true_or, Bool.false_or, ↓reduceIte,
    Bool.true_eq_false, Nat.cast_ofNat, mul_one, mul_zero, add_zero]
  rw [show (2 : ℝ≥0∞)⁻¹ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by simp]
  norm_cast; rw [← NNReal.coe_inj]; push_cast; norm_num

/-- Asymptotic refutation of `(m + 1)`-sample `DecisionLWE` whenever
`n k = 1 ∧ 0 < w k ∧ η k = 0` holds infinitely often (for arbitrary `m, w : ℕ → ℕ`, including
`m k = 0` and uncomputable schedules). -/
theorem not_decisionLWE_of_noiseless {n m w η : ℕ → ℕ}
    (hfreq : ∃ᶠ security in Filter.atTop,
      n security = 1 ∧ 0 < w security ∧ η security = 0) :
    ¬ DecisionLWE n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) := by
  intro hLWE
  have hfreqQuarter : ∃ᶠ security in Filter.atTop,
      (1 / 4 : ℝ≥0) ≤ Game.advantage
        (distinguishingGame
          (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) security)
          (lweFirstBitFalse security))
        (distinguishingGame
          (LWE.uniformEnsemble n (fun k => m k + 1) w security)
          (lweFirstBitFalse security)) :=
    hfreq.mono fun security ⟨hn, hwPos, hη⟩ => by
      have h1 := succProbability_realEnsemble_lweFirstBitFalse (m := m) (w := w) hn hwPos hη
      have h2 := succProbability_uniformEnsemble_lweFirstBitFalse (n := n) (m := m) (w := w) hwPos
      rw [← NNReal.coe_le_coe, Game.coe_advantage, h1, h2]
      push_cast
      norm_num
  exact not_negligible_of_frequently_ge (by norm_num) hfreqQuarter
    (hLWE.encoded lweFirstBitFalse isPPT_lweFirstBitFalse)

end Cslib.Crypto
