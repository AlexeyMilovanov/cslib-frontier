/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.AmpGeneratorCircuit
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.BitPolynomial
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Circuit
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.MXCircuit
import CslibFrontier.MachineLearning.UniformLearning.NisanWigderson
import CslibFrontier.MachineLearning.UniformLearning.NisanWigderson.BestOf
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Nisan–Wigderson design, AC⁰[2] generator circuits, and membership-query learner tests -/

set_option linter.privateModule false

namespace CslibFrontierTests.NisanWigderson

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Unbounded
open Cslib.Crypto.PRG.NisanWigderson Cslib.MachineLearning.UniformLearning Cslib.Probability Finset

/-! ### Bit-indexed polynomial design -/

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def r5 : Fin 3 ↪ ZMod 5 := Fin.castLEEmb (by decide : 3 ≤ 5)

private def num5 : ZMod 5 ≃ Fin 5 := Equiv.refl _

/-- Concrete coordinate read and shared-cell intersection bound over `ZMod 5`. -/
example (z : Fin (3 * 5) → Bool) :
    (Design.bitPolynomial 2 r5 num5).restrict (BitString.equivFin 2 ![true, true]) z 2 = z 13 ∧
    (1 : Fin (3 * 5)) ∈
      bitPolyBlock r5 num5 ![true, false] ∩ bitPolyBlock r5 num5 ![true, true] ∧
    #(bitPolyBlock r5 num5 ![true, false] ∩ bitPolyBlock r5 num5 ![true, true]) ≤ 2 - 1 := by
  refine ⟨by rw [Design.restrict_bitPolynomial, Equiv.symm_apply_apply]; congr 1,
    mem_inter.2 ⟨mem_bitPolyBlock.2 (by decide +kernel), mem_bitPolyBlock.2 (by decide +kernel)⟩,
    card_bitPolyBlock_inter_le r5.injective (by decide)⟩

/-! ### AC⁰[2] selection and amplified generator circuits -/

private theorem computes_parityOnCircuit_univ (n : ℕ) :
    (parityOnCircuit (univ : Finset (Fin n))).Computes (extInterpretation (modGate 2))
      (single (parity n)) :=
  fun x => funext fun o => eval_parityOnCircuit _ x o

/-- Selection circuit parity composition, unique block-membership test, and amplified parity
generator circuit bounds (`n' = 8`, size `≤ 389`, depth `≤ 8`). -/
example (n ℓ : ℕ) (i : BitString ℓ) (j : Fin n)
    (z : Fin (n * 2 ^ binaryFieldDegree n) → Bool)
    (z3 : Fin ((2 * 3 + 2) * 2 ^ binaryFieldDegree (2 * 3 + 2)) → Bool) :
    ((parityOnCircuit univ).comp (mxCircuit n ℓ)).eval (extInterpretation (modGate 2))
        (Fin.append i z) 0 =
      parity n ((Design.binaryPolynomial n ℓ).restrict (BitString.equivFin ℓ i) z) ∧
    ((parityOnCircuit univ).comp (mxCircuit n ℓ)).depth ≤ 5 ∧
    (∃! v : Fin (2 ^ binaryFieldDegree n),
      (memCircuit n ℓ j v).eval (extInterpretation (modGate 2)) i 0 = true) ∧
    (glAmpGeneratorCircuit (Signature.Hom.id _) (parityOnCircuit univ) 2 ℓ z3).Computes
      (extInterpretation (modGate 2)) (single ((MCSP.truthTable ℓ).symm
        (generator (Design.binaryPolynomial (2 * 3 + 2) ℓ) (glAmp (parity 3) 2) z3))) ∧
    (glAmpGeneratorCircuit (Signature.Hom.id _) (parityOnCircuit univ) 2 ℓ z3).size ≤ 389 ∧
    (glAmpGeneratorCircuit (Signature.Hom.id _) (parityOnCircuit univ) 2 ℓ z3).depth ≤ 8 := by
  refine ⟨by rw [Circuit.eval_comp, eval_mxCircuit, eval_parityOnCircuit]; rfl,
    (Circuit.depth_comp_le _ _).trans (by
      have := depth_mxCircuit_le n ℓ; rw [depth_parityOnCircuit]; omega),
    ?_,
    (computes_parityOnCircuit_univ 3).glAmpGeneratorCircuit _ 2 ℓ z3,
    (size_glAmpGeneratorCircuit_le _ _ 2 ℓ z3).trans (by simp),
    (depth_glAmpGeneratorCircuit_le _ _ 2 ℓ z3).trans (by simp [depth_parityOnCircuit])⟩
  simp only [eval_memCircuit, decide_eq_true_iff, Design.mem_block_binaryPolynomial_iff]
  exact ⟨_, fun c => congrFun ((BitString.equivFin _).symm_apply_apply _) c,
    fun w hw => (Equiv.symm_apply_eq _).1 (funext hw)⟩

/-! ### Reconstruction learner and best-of amplification on two disjoint singletons -/

private def D2 : Design 2 1 0 2 where
  block := ![{0}, {1}]
  card_block := by decide
  card_inter_le := by decide

private def orTest (y : Fin 2 → Bool) : Bool := y 0 || y 1

/-- Hypothesis circuit overhead, weak learning, and best-of amplification on two singletons. -/
example (t : Trial 2 2) :
    (∃ F : BooleanFunction (2 + 1),
      complexity Boolean.interpretation (single F) ≤
        complexity Boolean.interpretation (single orTest) + 9 ∧
        ∀ (f : BooleanFunction 1) x, trialGuess D2 f orTest t x = F (Fin.append (fun i =>
          if h : i.val < (trialPoints D2 t).length then f ((trialPoints D2 t)[i.val])
          else false) x)) ∧
    (nwLearner D2 (fun y => !orTest y)).Learns (PMF.uniformOfFintype (Trial 2 2))
      {fun _ => false} (1 / 2 - 3 / 4 / (2 * 2)) (1 - 3 / 4 / (2 * 2)) ∧
    (QueryLearner.bestOf (nwLearner D2 fun y => !orTest y) 8 1000).Learns
      (QueryLearner.bestOfSeed (PMF.uniformOfFintype (Trial 2 2)) 8 1000) {fun _ => false}
      (1 / 2 - 3 / 4 / (4 * 2)) (1 / 2) := by
  have hcard : #{y : Fin 2 → Bool | orTest y = true} = 3 := by decide
  have h2 := Real.log_two_lt_d9
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨F, hF, hev⟩ := complexity_trialGuess_answers_le (q := 2) D2 orTest t
      ((length_trialPoints_le D2 t).trans (by norm_num))
    exact ⟨F, hF.trans (by omega), fun f x => hev f _ (fun i hi => dite_eq_left hi) x⟩
  · have h := nwLearner_learns_of_dens D2 orTest (C := {fun _ => false}) (δ := 3 / 4)
      (by rw [Finset.nnratCast_dens, hcard]; simp) (by rintro f rfl z; rfl)
    simpa using h
  · refine bestOf_nwLearner_learns_of_dens D2 orTest (C := {fun _ => false}) (δ := 3 / 4)
      (by norm_num) (by rw [Finset.nnratCast_dens, hcard]; simp) (by rintro f rfl z; rfl)
      (by norm_num) ?_ ?_
    · have h4 : Real.log (2 / (1 / 2)) = 2 * Real.log 2 := by
        rw [show (2 : ℝ) / (1 / 2) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [h4]; norm_num at h2 ⊢; linarith
    · have h64 : Real.log (4 * (8 : ℕ) / (1 / 2)) = 6 * Real.log 2 := by
        rw [show (4 : ℝ) * (8 : ℕ) / (1 / 2) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
      rw [h64]; norm_num at h2 ⊢; linarith

end CslibFrontierTests.NisanWigderson
