/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Game
import Mathlib.Data.Set.Finite.List

/-!
# Sampled indistinguishability of quantum UC executions

Each execution returns a Boolean output law. A shared auxiliary-input sampler supplies the
word on which the execution runs.

## Main definitions

`Close` compares Boolean laws on auxiliary words drawn by a uniform strict-PPT sampler.
`AdviceClose` allows any common sequence of polynomial-length words.

## Main result

`AdviceClose.toClose` restricts advice to uniform strict-PPT samplers.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational

open Cslib.Probability Turing.MultiTapeTM

/-- The Boolean output law at a security parameter and auxiliary input. -/
abbrev Run := ℕ → List Bool → Game

/-- Draw one auxiliary input and run the execution on that word. -/
@[expose] noncomputable def sampled (run : Run) (draw : ℕ → ProbComp (List Bool)) (k : ℕ) : Game :=
  (draw k).eval.bind (run k)

/-- Negligible advantage for each uniform strict-PPT auxiliary-input sampler. -/
abbrev Close (x y : Run) : Prop :=
  Game.Indistinguishable (sampled x) (sampled y) (IsPPTOn encUnary encBits)

/-- Negligible advantage on each polynomial-length sequence of auxiliary inputs. -/
@[expose] def AdviceClose (x y : Run) : Prop :=
  ∀ z : ℕ → List Bool, PolynomiallyBounded (fun k => (z k).length) →
    Negligible (fun k => Game.advantage (x k (z k)) (y k (z k)))

/-- Indistinguishability for arbitrary polynomial-length advice implies sampled
indistinguishability. At each parameter, the advantage is bounded by the maximum over the sampler's
support. Strict PPT gives a polynomial bound on the lengths of these maximizing words. -/
theorem AdviceClose.toClose {x y : Run} (h : AdviceClose x y) : Close x y := by
  classical
  intro draw hdraw
  obtain ⟨c, d, hlength⟩ := hdraw.length_le
  have hbound (k : ℕ) (z : List Bool) (hz : z ∈ (draw k).eval.support) :
      z.length ≤ c * (k + 1) ^ d := by
    simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hlength k z hz
  have hmax (k : ℕ) : ∃ z ∈ (draw k).eval.support, ∀ w ∈ (draw k).eval.support,
      Game.advantage (x k w) (y k w) ≤ Game.advantage (x k z) (y k z) :=
    (draw k).eval.support.exists_max_image (fun z => Game.advantage (x k z) (y k z))
      ((List.finite_length_le Bool (c * (k + 1) ^ d)).subset fun z hz => hbound k z hz)
      (draw k).eval.support_nonempty
  choose z hz hle using hmax
  exact negligible_of_le (h z (PolynomiallyBounded.of_forall_le c d fun k => hbound k _ (hz k)))
    (fun k => Game.advantage_bind_le_of_support (draw k).eval _ _ (hle k))

end Cslib.Crypto.Protocols.UC.Quantum.Computational
