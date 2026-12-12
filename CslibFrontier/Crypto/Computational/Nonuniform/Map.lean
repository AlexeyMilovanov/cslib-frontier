/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Tactic.RealizePPT

/-!
# Postprocessing with a nonuniform parameter

`IndistinguishableWithAdvice.map` postprocesses both ensembles by a map computable from the unary
parameter. A reduction against adversaries with advice may also postprocess by a map that depends
on a word `param n` that no machine computes from `n`, such as a challenge index chosen
nonuniformly: the reduction reads `param n` from its own advice, next to the distinguisher's advice.

## Main results

* `Cslib.Crypto.IndistinguishableWithAdvice.map_param`: postprocessing by `f n (param n)` when the
  advice also carries `param n`.
* `Cslib.Crypto.NonuniformlyIndistinguishable.map_param`: postprocessing by `f n (param n)` for any
  polynomially bounded word family `param`.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

/-- **Postprocessing with a parameter word read from advice.** If `X` and `Y` are
indistinguishable with the advice words `(param n, advice n)`, then postprocessing both by
`f n (param n)`, for `f` polynomial-time on `(1ⁿ, param, sample)`, keeps them indistinguishable
with the advice `advice`. -/
theorem IndistinguishableWithAdvice.map_param {X Y : ℕ → PMF (List Bool)}
    {advice param : ℕ → List Bool}
    (h : IndistinguishableWithAdvice (fun n => encProd encBits encBits (param n, advice n)) X Y)
    {f : ℕ → List Bool → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun q : ℕ × List Bool × List Bool => f q.1 q.2.1 q.2.2)
      (encProd encUnary (encProd encBits encBits)) encBits) :
    IndistinguishableWithAdvice advice (fun n => (X n).map (f n (param n)))
      (fun n => (Y n).map (f n (param n))) := by
  intro test htest
  unfold encAdvisedInput encAdvisedInputWith at htest
  have hpre : IsPPTOn encAdvisedInput encBool (fun input : (ℕ × List Bool) × List Bool =>
      test ((input.1.1, dropDelimited input.1.2),
        f input.1.1 (undelimit input.1.2) input.2)) := by
    unfold encAdvisedInput encAdvisedInputWith
    realize_ppt
  simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map,
    Function.comp_def, undelimit_encProd_encBits, dropDelimited_encProd_encBits] using h _ hpre

/-- **Postprocessing with a nonuniform parameter.** Nonuniformly indistinguishable ensembles stay
so after postprocessing both by `f n (param n)`, for every word family `param` of polynomially
bounded length and `f` polynomial-time on `(1ⁿ, param, sample)`. -/
theorem NonuniformlyIndistinguishable.map_param {X Y : ℕ → PMF (List Bool)}
    (h : NonuniformlyIndistinguishable X Y) {param : ℕ → List Bool}
    (hparam : PolynomiallyBounded (fun n => (param n).length))
    {f : ℕ → List Bool → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun q : ℕ × List Bool × List Bool => f q.1 q.2.1 q.2.2)
      (encProd encUnary (encProd encBits encBits)) encBits) :
    NonuniformlyIndistinguishable (fun n => (X n).map (f n (param n)))
      (fun n => (Y n).map (f n (param n))) := fun advice hadvice =>
  (h _ ((((PolynomiallyBounded.const 2).mul hparam).add (.const 1)).add hadvice |>.mono_of_le
    fun n => by simp)).map_param hf

end Cslib.Crypto
