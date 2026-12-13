/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Checking circuit gate codes

The existing `Program.IsCodeFrom` predicate has one Boolean checker for arbitrary signatures.
Its native certificate charges the operator's supplied encoding and a certified binary arity
function. Only actual argument lists are traversed; neither arity nor wire numbers drive an
allocation. The input count is unary and wire numbers are binary. Output-wire validity and
output-count agreement are separate checks.

## Main definitions

* `Cslib.Circuits.codeCheck`: arity and backward-reference validation.

## Main results

* `Cslib.Circuits.codeCheck_eq_true_iff`: exact agreement with `Program.IsCodeFrom`.
* `Cslib.Circuits.computableInPolyTime_codeCheck`: uniform validation given certified binary arity.
* `Cslib.Circuits.computableInPolyTime_isSome_ofCode`: deciding whether a raw code, output wires
  included, is the code of a circuit with given unary input and output counts.
-/

@[expose] public section

namespace Cslib.Circuits

open Turing.MultiTapeTM

/-! ### Checking codes -/

/-- Whether a list of gates is the code of a program on `n` inputs (`Program.IsCodeFrom`), as a
Boolean test: every entry has the arity of its operation and reads only inputs and earlier
gates. -/
def codeCheck (σ : Signature) (n : ℕ) (gates : List (σ.Op × List ℕ)) : Bool :=
  gates.zipIdx.all fun ((op, args), idx) =>
    decide (args.length = σ.Arity op) && args.all (· < n + idx)

private theorem all_zipIdx_eq_true_iff {σ : Signature} {n : ℕ} (k : ℕ)
    (gates : List (σ.Op × List ℕ)) :
    ((gates.zipIdx k).all fun g =>
      decide (g.1.2.length = σ.Arity g.1.1) && g.1.2.all (· < n + g.2)) = true ↔
      Program.IsCodeFrom σ n k gates := by
  induction gates generalizing k with
  | nil => simp [Program.IsCodeFrom]
  | cons g gates ih =>
    rw [List.zipIdx_cons, List.all_cons, Bool.and_eq_true, ih, Program.isCodeFrom_cons]
    simp

/-- `codeCheck σ n gates` returns `true` iff `gates` is a valid program code on `n` inputs. -/
theorem codeCheck_eq_true_iff {σ : Signature} {n : ℕ} {gates : List (σ.Op × List ℕ)} :
    codeCheck σ n gates = true ↔ Program.IsCodeFrom σ n 0 gates :=
  all_zipIdx_eq_true_iff 0 gates

open ComputableInPolyTime

/-- Gate validation is polynomial-time in the full encoded input, for unary input count and
binary wire indices, when computing an operation's binary arity is polynomial-time. No bound
on the numeric arity is required: comparison uses the actual argument-list length. -/
protected theorem computableInPolyTime_codeCheck {σ : Signature} {eOp : σ.Op ↪ List Bool}
    (harity : ComputableInPolyTime σ.Arity eOp encNat)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {gates : γ → List (σ.Op × List ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hgates : ComputableInPolyTime gates encIn (encList (Circuit.encGate eOp))) :
    ComputableInPolyTime (fun a => codeCheck σ (n a) (gates a)) encIn encBool := by
  polytime [codeCheck]

/-- Whether a raw code is the code of a circuit with `n` inputs and `m` outputs
(`Circuit.isSome_ofCode_iff`: the gate list passes `codeCheck`, and there are `m` output wires, each
an input or a gate) is decided in polynomial time in the full encoded input, for unary `n` and `m`
and binary wire numbers, when computing an operation's binary arity is polynomial-time. -/
protected theorem computableInPolyTime_isSome_ofCode {σ : Signature} {eOp : σ.Op ↪ List Bool}
    (harity : ComputableInPolyTime σ.Arity eOp encNat)
    {γ : Type} {encIn : γ ↪ List Bool} {n m : γ → ℕ}
    {code : γ → List (σ.Op × List ℕ) × List ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hcode : ComputableInPolyTime code encIn (Circuit.encCode eOp)) :
    ComputableInPolyTime (fun a => (Circuit.ofCode (σ := σ) (n a) (m a) (code a)).isSome)
      encIn encBool := by
  have hck := Circuits.computableInPolyTime_codeCheck harity hn hcode.fst'
  have hlen : ComputableInPolyTime (fun a => decide ((code a).2.length = m a)) encIn encBool := by
    polytime
  have hall : ComputableInPolyTime
      (fun a => (code a).2.all (· < n a + (code a).1.length)) encIn encBool :=
    allWithInput hcode.snd' (binary_lt' (snd _ _)
      ((unary_to_binary.comp
        (unary_add' hn ((length (enc := Circuit.encGate eOp)).comp hcode.fst'))).comp (fst _ _)))
  refine ((hck.bool_and' hlen).bool_and' hall).of_enc_eq fun a => congrArg encBool ?_
  rw [Bool.eq_iff_iff, Circuit.isSome_ofCode_iff, Bool.and_eq_true, Bool.and_eq_true,
    codeCheck_eq_true_iff, decide_eq_true_eq, List.all_eq_true]
  simp only [decide_eq_true_eq, and_assoc]

end Cslib.Circuits
