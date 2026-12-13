/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.DivisionDegree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BinaryBitwise
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower

/-!
# Cubic certificates for the full exact word-RAM basis

The shift count is saturated before producing the binary power of two or
dropping low digits. Arithmetic faults and the final fitting-word test
retain the exact basis semantics.

## Main results

* `Basis.exact.checkedOp_degree` gives a degree bound for each checked primitive.
* `Basis.exact.cubicPrimitives_hasDegree` packages these bounds for simulation.
-/

public section

namespace Cslib.WordRAM

open Cslib.GenericRAM Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInDegree

/-- Exact left shift has cubic cost even for a shift count larger than the word width. -/
private theorem checkedExactShiftLeft_degree :
    ComputableInDegree (Basis.exact.genericModel.checkedOp (.bin .shiftLeft))
      encWidthOperands (encSilentOption encNat) 3 1 := by
  have width := fst encUnary (encPi encNat (Index := Fin 2))
  have count := binaryMinUnary.comp (width.prod (operand_degree 1))
  have hp : ComputableInDegree (fun n : ℕ => 2 ^ n) encUnary encNat 1 1 := by
    simpa only [encUnary_apply, List.length_replicate] using two_pow_length encUnary
  have power := hp.comp count
  have value := (computableInDegree_mul.comp ((operand_degree 0).prod power)).mono
    (d' := 3) (e' := 1)
  apply (checkFits_degree (k := 2) (by decide) value).of_enc_eq
  intro ⟨w, x⟩
  exact congrArg (encSilentOption encNat) (checkedShiftLeft_eq w (x 0) (x 1))

/-- Each checked exact primitive has cubic time and space and a linear encoded output. -/
theorem Basis.exact.checkedOp_degree (op : Basis.exact.Op) :
    ComputableInDegree (Basis.exact.genericModel.checkedOp op)
      encWidthOperands (encSilentOption encNat) 3 1 := by
  cases op with
  | width =>
    have width := fst encUnary (encPi encNat (Index := Fin 0))
    exact checkFits_degree (k := 0) (by decide) ((ComputableInDegree.unaryToNat.comp width).mono)
  | bin f =>
    let args := (operand_degree 0).prod (operand_degree 1)
    cases f
    · exact checkedAdd_degree.mono (by decide) le_rfl
    · exact checkedExactSub_degree.mono (by decide) le_rfl
    · exact checkedMul_degree
    · exact (checkedDivMod (Or.inl rfl)).mono (by decide) le_rfl
    · exact (checkedDivMod (Or.inr rfl)).mono (by decide) le_rfl
    · exact checkFits_degree (k := 2) (by decide) ((natAnd.comp args).mono)
    · exact checkFits_degree (k := 2) (by decide) ((natOr.comp args).mono)
    · exact checkFits_degree (k := 2) (by decide) ((natXor.comp args).mono)
    · exact checkedExactShiftLeft_degree
    · exact checkFits_degree (k := 2) (by decide) ((natShiftRight.comp args).mono)

/-- The complete native primitive bundle for the exact basis. -/
noncomputable def Basis.exact.cubicPrimitives :
    Basis.exact.genericModel.NativePrimitives Basis.exact.encoding :=
  Basis.nativePrimitivesOfDegree _ (d := 3) (by decide) Basis.exact.checkedOp_degree

/-- Every primitive in the exact bundle has degree at most three. -/
theorem Basis.exact.cubicPrimitives_hasDegree : Basis.exact.cubicPrimitives.HasDegree 3 :=
  Basis.nativePrimitivesOfDegree_hasDegree _ (by decide) Basis.exact.checkedOp_degree

end Cslib.WordRAM
