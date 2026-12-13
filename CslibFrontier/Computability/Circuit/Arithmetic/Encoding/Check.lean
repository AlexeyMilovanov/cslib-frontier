/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Encoding
public import CslibFrontier.Computability.Circuit.Encoding.Check
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Checking arithmetic gate codes

The shared gate checker applies to the existing arithmetic signature and operator encoding, for
every carrier and every encoding of its constants: the arity of an operation is read off its tag,
so constants of unbounded length (such as binary integers or rationals) are admitted. The input
count and entire gate list are runtime data, and full-code validation checks the output wires
alongside the gates.

## Main results

* `Arithmetic.computableInPolyTime_codeCheck`: uniform arithmetic gate validation.
* `Arithmetic.computableInPolyTime_isSome_ofCode`: uniform validation of a complete raw code,
  output wires included.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM

/-- The arity of an arithmetic operation is read off its tag: two for the Boolean tags of addition
and multiplication, zero for a constant, whatever the constant's encoding. -/
private theorem computableInPolyTime_arity {F : Type} (eF : F ↪ List Bool) :
    ComputableInPolyTime (arithSignature F).Arity (ArithOp.encoding eF) encNat :=
  ((ComputableInPolyTime.sumElim (.const 2) (.const 0)).comp
    ((ComputableInPolyTime.id' (encIn := ArithOp.encoding eF)).of_enc_eq
      (g := ArithOp.equivSum) (encD := encSum encBool eF) fun _ => rfl)).of_enc_eq
    fun op => by cases op <;> rfl

/-- Arithmetic gate validation is polynomial-time for unary input count, binary wire indices
and any scalar carrier with its supplied encoding. -/
@[fun_prop]
theorem computableInPolyTime_codeCheck {F γ : Type}
    {eF : F ↪ List Bool} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {gates : γ → List (ArithOp F × List ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hgates : ComputableInPolyTime gates encIn
      (encList (Circuit.encGate (ArithOp.encoding eF)))) :
    ComputableInPolyTime (fun a => codeCheck (arithSignature F) (n a) (gates a))
      encIn encBool :=
  Circuits.computableInPolyTime_codeCheck (σ := arithSignature F)
    (computableInPolyTime_arity eF) hn hgates

/-- Deciding whether a raw arithmetic code, output wires included, is the code of a circuit with
`n` inputs and `m` outputs (`Circuit.isSome_ofCode_iff`) is polynomial-time for unary `n` and `m`,
binary wire indices and any scalar carrier with its supplied encoding. -/
@[fun_prop]
theorem computableInPolyTime_isSome_ofCode {F γ : Type}
    {eF : F ↪ List Bool} {encIn : γ ↪ List Bool}
    {n m : γ → ℕ} {code : γ → List (ArithOp F × List ℕ) × List ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hcode : ComputableInPolyTime code encIn (Circuit.encCode (ArithOp.encoding eF))) :
    ComputableInPolyTime
      (fun a => (Circuit.ofCode (σ := arithSignature F) (n a) (m a) (code a)).isSome)
      encIn encBool :=
  Circuits.computableInPolyTime_isSome_ofCode (σ := arithSignature F)
    (computableInPolyTime_arity eF) hn hm hcode

end Cslib.Circuits.Arithmetic
