/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.NativeDegree

/-!
# Quadratic simulation of exact division and remainder

The checked operations fault on divisor zero and check the result against the
word bound. Both projections of the same long-division machine have linear
encoded output size.
-/

public section

namespace Cslib.WordRAM

open Cslib.GenericRAM Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInDegree

/-- The checked quotient and remainder have quadratic time and linear output size. -/
theorem checkedDivMod {f : BinOp} (kind : f = .div ∨ f = .mod) :
    ComputableInDegree (Basis.exact.genericModel.checkedOp (.bin f)) encWidthOperands
      (encSilentOption encNat) 2 1 := by
  have args := (operand_degree 0).prod (operand_degree 1)
  have hval : ComputableInDegree (fun p : ℕ × (Fin 2 → ℕ) => f.eval (p.2 0) (p.2 1))
      encWidthOperands encNat 2 1 := by
    rcases kind with rfl | rfl
    · exact (ComputableInDegree.binary_divMod.fst'.comp args).mono
    · exact (ComputableInDegree.binary_divMod.snd'.comp args).mono
  have checked := checkFits_degree (k := 2) le_rfl hval
  have zero := natEq.comp ((operand_degree 1).prod (const 0))
  have h := ite_le zero (const none) checked (d := 2) (e := 1) (by decide) (by decide)
  apply h.of_enc_eq
  intro ⟨w, xs⟩
  apply congrArg (encSilentOption encNat)
  rcases kind with rfl | rfl
  · by_cases hz : xs 1 = 0 <;> by_cases hf : Fits w (xs 0 / xs 1) <;>
      simp [Model.checkedOp, Basis.genericModel, StandardOp.evalExact, hz, hf, BinOp.eval]
  · by_cases hz : xs 1 = 0 <;> by_cases hf : Fits w (xs 0 % xs 1) <;>
      simp [Model.checkedOp, Basis.genericModel, StandardOp.evalExact, hz, hf, BinOp.eval]

end Cslib.WordRAM
