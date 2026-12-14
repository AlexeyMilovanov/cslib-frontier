/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.PRG.LeakageHybrid
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.Combinators
import CslibFrontier.Probability.PMF
import Cslib.Crypto.Primitives.PRG.Basic

/-!
# A toy instance of the hybrid reduction for injected noise

A secret bit `s` is masked by every bit of an `m`-bit noise string: the attacker sees
`(s ^^ r 0, ..., s ^^ r (m - 1))`, a toy model of `m` traces with one bit of injected noise each.
With uniform noise the view is uniform whatever `s` is, so every attacker guesses `s` with
probability exactly `p = 1/2` (`succProbability_maskedBit_uniform`). The hybrid reduction then
bounds the success with generator noise by `1/2 + Adv_G(t') + δ`, with `t' = m + t + 1`: `m`
gates for the leakage map and one for the success check (`succProbability_maskedBit_le`), and
the XOR combiner keeps it with `m` more gates (`succProbability_maskedBit_add_le`).
-/

@[expose] public section

namespace CslibFrontierTests.PRGLeakageHybrid

open Cslib Cslib.Crypto Cslib.Crypto.PRG Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.Probability.PMF
open scoped NNReal

variable {k m : ℕ}

/-- The view: the secret bit added to every noise bit. -/
def maskedBit (s : Bool) (_ : Unit) (r : BitString m) : BitString m := (fun _ => s) + r

/-- The attacker succeeds when its one output bit is the secret. -/
def guessed (s : Bool) (y : BitString 1) : Bool := y 0 == s

/-- The toy experiment for an attacker `attacker` and noise law `noise`. -/
noncomputable def game (attacker : BitString m → BitString 1) (noise : PMF (BitString m)) :
    Game :=
  leakageGame (uniformOfFintype Bool) (PMF.pure ()) maskedBit attacker guessed noise

/-- With uniform noise, every attacker guesses the secret with probability exactly `1/2`. -/
theorem succProbability_maskedBit_uniform (attacker : BitString m → BitString 1) :
    (Game.succProbability (game attacker (uniformOfFintype (BitString m))) : ℝ) = 1 / 2 := by
  have hview (s : Bool) : (uniformOfFintype (BitString m)).bind
      (fun r => PMF.pure (guessed s (attacker (maskedBit s () r)))) =
      (uniformOfFintype (BitString m)).bind (fun y => PMF.pure (attacker y 0 == s)) := by
    conv_rhs => rw [← uniformOfFintype_map_equiv (Equiv.addLeft fun _ : Fin m => s)]
    rw [PMF.bind_map]
    rfl
  have hguess (b : Bool) : (uniformOfFintype Bool).bind (fun s => PMF.pure (b == s)) =
      uniformOfFintype Bool := by
    cases b
    · have h := uniformOfFintype_map_equiv (⟨not, not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool)
      simpa [PMF.map, Function.comp_def] using h
    · simp
  have hgame : game attacker (uniformOfFintype (BitString m)) = uniformOfFintype Bool := by
    simp only [game, leakageGame, monad_bind_eq_bind, monad_pure_eq_pure, PMF.pure_bind]
    rw [PMF.bind_comm]
    simp only [hview]
    rw [PMF.bind_comm]
    simp only [hguess, PMF.bind_const]
  rw [hgame, Game.coe_succProbability, uniformOfFintype_apply]
  simp

/-- The leakage map costs at most `m` gates. -/
theorem complexity_maskedBit_le (s : Bool) :
    complexity interpretation (maskedBit (m := m) s ()) ≤ m :=
  complexity_add_left_le _

/-- The success check costs at most one gate. -/
theorem complexity_guessed_le (s : Bool) :
    complexity interpretation (single (guessed s)) ≤ 1 := by
  cases s
  · rw [show guessed false = fun y => !y 0 from funext fun y => by simp [guessed]]
    exact (Synthesis.of_mem (s := inputs 1) ⟨0, rfl⟩).not.complexity_le
  · rw [show guessed true = fun y => y 0 from funext fun y => by simp [guessed]]
    exact (Synthesis.of_mem (s := inputs 1) ⟨0, rfl⟩).complexity_le.trans (Nat.zero_le 1)

/-- **The bound composes.** An attacker with `t` gates against generator noise on a seed at
statistical distance at most `δ` from uniform guesses the secret with probability at most
`1/2 + Adv_G(m + t + 1) + δ`. -/
theorem succProbability_maskedBit_le (G : Generator (BitString k) (BitString m))
    (seed : PMF (BitString k)) (attacker : BitString m → BitString 1) {t : ℕ} {δ : ℝ}
    {ε : ℝ≥0} (hattacker : complexity interpretation attacker ≤ t)
    (hG : G.Secure (IsCircuitTest (m + t + 1)) ε)
    (hseed : dist seed (uniformOfFintype (BitString k)) ≤ δ) :
    (Game.succProbability (game attacker (seed.map G)) : ℝ) ≤ 1 / 2 + ε + δ :=
  succProbability_leakageGame_map_le _ _ _ _ _ G seed hattacker
    (fun s _ _ _ => complexity_maskedBit_le s) (fun s _ => complexity_guessed_le s) hG hseed
    (succProbability_maskedBit_uniform attacker).le

/-- **The XOR combiner on the toy.** A mask `x` drawn independently of the seed, from any law,
added to the generator's output leaves the bound `1/2 + Adv_G(m + m + t + 1) + δ`. -/
theorem succProbability_maskedBit_add_le (G : Generator (BitString k) (BitString m))
    (seed : PMF (BitString k)) (mask : PMF (BitString m)) (attacker : BitString m → BitString 1)
    {t : ℕ} {δ : ℝ} {ε : ℝ≥0} (hattacker : complexity interpretation attacker ≤ t)
    (hG : G.Secure (IsCircuitTest (m + m + t + 1)) ε)
    (hseed : dist seed (uniformOfFintype (BitString k)) ≤ δ) :
    (Game.succProbability (game attacker (do
        let x ← mask
        let key ← seed
        return x + G key)) : ℝ) ≤ 1 / 2 + ε + δ :=
  succProbability_leakageGame_add_map_le _ _ _ _ _ G seed mask hattacker
    (fun s _ _ _ => complexity_maskedBit_le s) (fun s _ => complexity_guessed_le s) hG hseed
    (succProbability_maskedBit_uniform attacker).le

/-- The one-bit generator `id` has exactly uniform output, so it is perfectly secure. -/
theorem secure_id (Admissible : Adversary (BitString 1) → Prop) :
    (Generator.mk (id : BitString 1 → BitString 1)).Secure Admissible 0 :=
  Generator.secure_zero_of_outputDist_eq _ (by simp [Generator.outputDist, PMF.map_id]) _

/-- The hypotheses can hold together: with the perfectly secure one-bit generator `id` and a
uniform seed, an attacker of any size guesses the secret with probability at most `1/2`. -/
example (attacker : BitString 1 → BitString 1) :
    (Game.succProbability
      (game attacker ((uniformOfFintype (BitString 1)).map (Generator.mk id))) : ℝ) ≤
      1 / 2 := by
  simpa using succProbability_maskedBit_le (ε := 0) (Generator.mk id) _ attacker le_rfl
    (secure_id _) (dist_self _).le

/-- The XOR combiner's hypotheses can hold together too, for any mask law: here a fixed mask and
a seed at statistical distance at most `1/4` from uniform give the bound `3/4 < 1`. -/
example (attacker : BitString 1 → BitString 1) (seed : PMF (BitString 1))
    (hseed : dist seed (uniformOfFintype (BitString 1)) ≤ 1 / 4) :
    (Game.succProbability (game attacker (do
        let x ← PMF.pure (fun _ => true : BitString 1)
        let key ← seed
        return x + Generator.mk id key)) : ℝ) ≤ 3 / 4 := by
  have h := succProbability_maskedBit_add_le (ε := 0) (Generator.mk id) seed
    (PMF.pure fun _ => true) attacker le_rfl (secure_id _) hseed
  norm_num at h ⊢
  linarith

end CslibFrontierTests.PRGLeakageHybrid
