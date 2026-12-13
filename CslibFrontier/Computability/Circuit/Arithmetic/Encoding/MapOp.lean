/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Arithmetic.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime

/-!
# Mapping the constants of encoded arithmetic circuit codes

`Cslib.Circuits.ArithOp.map f` replaces every constant `a` of an arithmetic operation by `f a` and
keeps additions and multiplications. On the tagged encoding `Cslib.Circuits.ArithOp.encoding` this
rewrites the payload of a constant and copies the two Boolean tags, so it is polynomial-time
whenever `f` is, for the encodings of the two carriers. The map may read the whole input: a
conversion between number representations ignores it, while a reduction modulo a runtime modulus
reads the modulus.

By `Cslib.Circuits.Circuit.code_mapOp`, mapping the constants of a circuit maps the operations of
its gate list and keeps all wire numbers, so the same holds for complete raw codes.

## Main results

* `Cslib.Circuits.Arithmetic.computableInPolyTime_arithOp_map`: mapping the constant of an encoded
  operation.
* `Cslib.Circuits.Arithmetic.computableInPolyTime_code_arithOp_map`: mapping the constants of an
  encoded raw code.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM ComputableInPolyTime

variable {F G γ : Type} {eF : F ↪ List Bool} {eG : G ↪ List Bool} {encIn : γ ↪ List Bool}
  {f : γ → F → G}

/-- Mapping the constant of an encoded arithmetic operation along a map that may read the input is
polynomial-time when the map is, on the pair of the input and the constant. -/
theorem computableInPolyTime_arithOp_map {op : γ → ArithOp F}
    (hop : ComputableInPolyTime op encIn (ArithOp.encoding eF))
    (hf : ComputableInPolyTime (fun p : γ × F => f p.1 p.2) (encProd encIn eF) eG) :
    ComputableInPolyTime (fun a => ArithOp.map (f a) (op a)) encIn (ArithOp.encoding eG) := by
  have htag : ComputableInPolyTime (fun a => ArithOp.equivSum (op a)) encIn
      (encSum encBool eF) := hop.of_enc_eq fun _ => rfl
  refine (by polytime : ComputableInPolyTime
    (fun a => (ArithOp.equivSum (op a)).elim (fun b => (Sum.inl b : Bool ⊕ G))
      fun c => Sum.inr (f a c)) encIn (encSum encBool eG)).of_enc_eq fun a => ?_
  generalize op a = o
  cases o <;> rfl

/-- Mapping the constants of an encoded raw arithmetic circuit code along a map that may read the
input is polynomial-time when the map is, on the pair of the input and a constant. The gate list
and all wire numbers are kept, as in `Circuit.code_mapOp`. -/
theorem computableInPolyTime_code_arithOp_map {code : γ → List (ArithOp F × List ℕ) × List ℕ}
    (hcode : ComputableInPolyTime code encIn (Circuit.encCode (ArithOp.encoding eF)))
    (hf : ComputableInPolyTime (fun p : γ × F => f p.1 p.2) (encProd encIn eF) eG) :
    ComputableInPolyTime
      (fun a => ((code a).1.map fun g => (ArithOp.map (f a) g.1, g.2), (code a).2))
      encIn (Circuit.encCode (ArithOp.encoding eG)) := by
  let encP := encProd encIn (Circuit.encGate (ArithOp.encoding eF))
  have hop : ComputableInPolyTime (fun p : γ × (ArithOp F × List ℕ) => p.2.1) encP
      (ArithOp.encoding eF) := by polytime
  have hargs : ComputableInPolyTime (fun p : γ × (ArithOp F × List ℕ) => p.2.2) encP
      (encList encNat) := by polytime
  have hf' : ComputableInPolyTime (fun q : (γ × (ArithOp F × List ℕ)) × F => f q.1.1 q.2)
      (encProd encP eF) eG :=
    hf.comp (by polytime : ComputableInPolyTime
      (fun q : (γ × (ArithOp F × List ℕ)) × F => (q.1.1, q.2)) (encProd encP eF)
      (encProd encIn eF))
  exact (mapWithInput hcode.fst' ((computableInPolyTime_arithOp_map hop hf').prod hargs)).prod
    hcode.snd'

end Cslib.Circuits.Arithmetic
