/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Complexity
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.PPoly
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Tactic.EncLen

/-!
# Merlin–Arthur verifiers have small tests

Arthur's test of a fixed proof, a Boolean function of his random string, has polynomially many
gates, uniformly in the instance and the proof
(`Cslib.Complexity.EasyWitness.exists_complexity_test_le`). This is the size of the test that the
pseudorandom generator of the derandomization step of the easy-witness lemma
[Impagliazzo, Kabanets and Wigderson, 2002][ImpagliazzoKabanetsWigderson2002] has to fool.

## Main results

* `Cslib.Complexity.EasyWitness.exists_complexity_test_le`.

## References

* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time
  vs. probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
-/

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean

public section

namespace Cslib.Complexity.EasyWitness

/-- **Arthur's tests are small.** For a polynomial-time verifier there is a polynomial `S` such
that, for every instance `z` and every proof `y`, the Boolean function of the random string
`ρ ↦ V (z, y ++ ρ)` has circuit complexity at most `S (|z|)`: the circuit for the verifier on
inputs of the given length has polynomial size, and fixing the instance and the proof as constants
costs two gates. -/
theorem exists_complexity_test_le {q p : Polynomial ℕ} {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd encBits encBits) encBool) :
    ∃ S : Polynomial ℕ, ∀ (z : List Bool) (y : Fin (q.eval z.length) → Bool),
      complexity interpretation
        (single fun ρ : BitString (p.eval z.length) => V (z, List.ofFn y ++ List.ofFn ρ)) ≤
        S.eval z.length := by
  obtain ⟨L, hL, hVL⟩ := PPoly.exists_of_polyTime hV
  obtain ⟨c, hc⟩ := mem_PPoly_iff_exists_mem_SIZE.mp hL
  refine ⟨Polynomial.C c * (2 * Polynomial.X + 2 + q + p) ^ c + 2, fun z y => ?_⟩
  refine (complexity_le_of_append_take L (delimit z ++ List.ofFn y) (le_refl (p.eval z.length))
    fun r => ?_).trans ?_
  · rw [hVL, List.take_of_length_le (by simp), List.append_assoc, encProd_apply, encBits_apply,
      encBits_apply]
  · have h : complexity interpretation
        (single (L.slice ((delimit z ++ List.ofFn y).length + p.eval z.length))) ≤
        c * ((delimit z ++ List.ofFn y).length + p.eval z.length + 1) ^ c := hc _
    have e : (delimit z ++ List.ofFn y).length + p.eval z.length + 1 =
        2 * z.length + 2 + q.eval z.length + p.eval z.length := by enc_len [List.length_ofFn]
    rw [e] at h
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat] using Nat.add_le_add_right h 2

end Cslib.Complexity.EasyWitness
