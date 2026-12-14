/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.EncLen
import Cslib.Foundations.Data.Polynomial.Monotone

/-!
# `NP` is closed under bounded existential quantification

If `B` is a problem in `NP` on pairs of an instance and a witness, then the instances that have a
witness of polynomially bounded encoded length in `B` form a problem in `NP`
(`Cslib.Complexity.mem_NP_setOf_exists_mem`): a certificate consists of the witness followed by a
certificate of the pair. `Cslib.Complexity.mem_NP_of_witness` is the case where `B` is decided
deterministically.

## Main results

* `Cslib.Complexity.mem_NP_setOf_exists_mem`: a polynomially bounded existential quantifier in
  front of a problem in `NP` gives a problem in `NP`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

variable {α β : Type} {enc : α ↪ List Bool} {encW : β ↪ List Bool}

/-- **`NP` is closed under polynomially bounded existential quantification.** If `B ∈ NP` is a
problem on pairs and witnesses are parsed by a decoder, the instances `a` with some `b` of encoded
length at most `p (enc a).length` such that `(a, b) ∈ B` form a problem in `NP`. -/
theorem mem_NP_setOf_exists_mem (D : Decoder encW) {B : Set (α × β)}
    (hB : B ∈ NP (encProd enc encW)) (p : Polynomial ℕ) :
    {a | ∃ b, (encW b).length ≤ p.eval (enc a).length ∧ (a, b) ∈ B} ∈ NP enc := by
  obtain ⟨q, V, hV, hBV⟩ := mem_NP.mp hB
  have hset : {a | ∃ b, (encW b).length ≤ p.eval (enc a).length ∧ (a, b) ∈ B} =
      {a | ∃ y : β × List Bool, (encW y.1).length ≤ p.eval (enc a).length ∧
        y.2.length = q.eval (encProd enc encW (a, y.1)).length ∧ V ((a, y.1), y.2) = true} := by
    ext a
    simp [hBV, Prod.exists]
  rw [hset]
  refine mem_NP_of_witness (encW := encProd encW encBits) (D.pair Decoder.bits)
    (p := 2 * p + 1 + q.comp (2 * Polynomial.X + 1 + p))
    (check := fun x : α × (β × List Bool) =>
      decide ((encW x.2.1).length ≤ p.eval (enc x.1).length) &&
        (decide (x.2.2.length = q.eval (encProd enc encW (x.1, x.2.1)).length) &&
          V ((x.1, x.2.1), x.2.2)))
    ?_ (fun a y => by simp) fun a y hy => ⟨y, hy, ?_⟩
  · have hpair : ComputableInPolyTime (fun x : α × (β × List Bool) => (x.1, x.2.1))
        (encProd enc (encProd encW encBits)) (encProd enc encW) := by fun_prop
    have _ := (encoding_length (encProd enc encW)).comp hpair
    fun_prop
  · obtain ⟨hb, hu, -⟩ := hy
    have _ : q.eval (encProd enc encW (a, y.1)).length ≤
        q.eval (2 * (enc a).length + 1 + p.eval (enc a).length) :=
      q.eval_mono (by enc_len)
    enc_len [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X]

end Cslib.Complexity
