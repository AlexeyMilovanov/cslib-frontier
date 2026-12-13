/-
Copyright (c) 2026 Henning Dieterichs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henning Dieterichs
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Cellular
import CslibFrontier.Computability.Languages.LSystem.Families

/-!
# Real-time cellular automata strictly extend the regular languages

Over every nonempty finite alphabet, `Cslib.Automata.CA.isRegular_ssubset_realTime` strengthens
`Cslib.Automata.CA.isRegular_subset_realTime` to a strict inclusion. The separating language
consists of all words whose length is a power of two. It is nonregular even over a unary
alphabet by `Cslib.Language.not_isRegular_pow2Length`.

## Recognizing the witness

Start every input cell at `1` and replace its bit by the XOR of its two neighbors. Blanks
remain `0`. On a half-line of ones the origin sees `1` at rounds `0, 1, 3, 7, 15, …`.
For a word of length `n > 0` the origin sees the same trace through round `n - 1`.

The key is cancellation: after two updates at an odd position, the middle bit contributes
twice. The odd cells alone therefore reproduce the same dynamics at half speed.

## Main results

* `Cslib.Automata.CA.isRegular_ssubset_realTime`: strict inclusion over every nonempty finite
  alphabet.
* `Cslib.Automata.CA.pow2Length_mem_realTime`: recognition over any finite alphabet.
-/

public section

namespace Cslib.Automata.CA

universe u

-- First analyze the half-line: the left neighbor of cell zero is always off.
private def xorStep (row : ℕ → Bool) : ℕ → Bool
  | 0 => row 1
  | i + 1 => row i ^^ row (i + 2)

-- Sampling the odd cells after two steps gives one step on the sampled row.
private theorem xor_sample (row : ℕ → Bool) (t : ℕ) :
    xorStep^[2 * t] row 1 = xorStep^[t] (fun i => row (2 * i + 1)) 0 := by
  let sample (r : ℕ → Bool) (i : ℕ) := r (2 * i + 1)
  have commute : Function.Semiconj sample (xorStep^[2]) xorStep := by
    intro r
    funext i
    change xorStep (xorStep r) (2 * i + 1) = xorStep (sample r) i
    cases i <;> simp [xorStep, sample, Nat.mul_succ]
  rw [Function.iterate_mul]
  exact congrFun (commute.iterate_right t row) 0

-- At round `2s + 1` the origin repeats round `s`. At `2s + 2` it is off, since all
-- odd cells are off after the first step and the sampled dynamics preserves that row.
private theorem xor_origin (t : ℕ) :
    xorStep^[t] (fun _ => true) 0 = true ↔ ∃ k : ℕ, t + 1 = 2 ^ k := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => exact iff_of_true rfl ⟨0, rfl⟩
    | succ t =>
      have double : (∃ k : ℕ, t.succ + 1 = 2 ^ k) ↔ ∃ k : ℕ, t + 2 = 2 ^ k * 2 := by
        constructor
        · rintro ⟨_ | k, hk⟩
          · simp at hk
          · exact ⟨k, hk⟩
        · exact fun ⟨k, hk⟩ => ⟨k + 1, hk⟩
      rw [Function.iterate_succ_apply', xorStep, double]
      obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' t
      · calc
          xorStep^[2 * s] (fun _ => true) 1 = true
              ↔ xorStep^[s] (fun _ => true) 0 = true := by rw [xor_sample]
          _ ↔ ∃ k : ℕ, s + 1 = 2 ^ k := ih s (by omega)
          _ ↔ ∃ k : ℕ, 2 * s + 2 = 2 ^ k * 2 := exists_congr fun _ => by omega
      · rw [Function.iterate_succ_apply, xor_sample]
        have fixed : xorStep (fun _ => false) = fun _ => false := by
          funext i
          cases i <;> rfl
        change xorStep^[s] (fun _ => false) 0 = true ↔ _
        rw [Function.iterate_fixed fixed]
        exact iff_of_false Bool.false_ne_true fun ⟨k, hk⟩ => by omega

-- Retaining the letter makes the input map injective and distinguishes the fixed blanks.
private def xorMachine (α : Type u) [Finite α] : Recognizer α where
  State := Option α × Bool
  input := Function.Embedding.some.trans (.sectL _ true)
  blank := (none, false)
  rule l c r := (c.1, c.1.isSome && (l.2 ^^ r.2))
  quiescent := rfl
  accept := {q | q.2 = true}

variable {α : Type u} [Finite α]

private theorem xor_left (w : List α) (t : ℕ) :
    (xorMachine α).step^[t] ((xorMachine α).initial w) (-1) = (none, false) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Recognizer.step, ih]
    rfl

-- The finite word and the half-line agree throughout the backward cone of the readout.
private theorem xor_state (w : List α) (t i : ℕ) (h : i + t < w.length) :
    (xorMachine α).step^[t] ((xorMachine α).initial w) i =
      (some (w[i]'(by omega)), xorStep^[t] (fun _ => true) i) := by
  induction t generalizing i with
  | zero =>
    change w[i]?.elim (xorMachine α).blank (xorMachine α).input = _
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Recognizer.step, ← Int.natCast_add_one,
      ih i (by omega), ih (i + 1) (by omega), Function.iterate_succ_apply' xorStep]
    cases i with
    | zero =>
      rw [Int.natCast_zero, zero_sub, xor_left]
      exact Prod.ext rfl (Bool.false_xor _)
    | succ i =>
      rw [Int.natCast_succ, add_sub_cancel_right, ih i (by omega)]
      rfl

/-- A single XOR bit per letter recognizes power-of-two lengths at round `n - 1`. -/
theorem pow2Length_mem_realTime (α : Type u) [Finite α] :
    ({w | ∃ k : ℕ, w.length = 2 ^ k} : Language α) ∈ realTime α := by
  refine ⟨xorMachine α, ?_⟩
  ext w
  cases w with
  | nil =>
    rw [Recognizer.nil_mem_accepts]
    change false = true ↔ ∃ k : ℕ, 0 = 2 ^ k
    exact iff_of_false Bool.false_ne_true fun ⟨k, hk⟩ => (Nat.two_pow_pos k).ne hk
  | cons a w =>
    rw [Recognizer.mem_accepts, List.length_cons, Nat.add_sub_cancel, ← Int.natCast_zero,
      xor_state (a :: w) w.length 0 (by simp)]
    exact xor_origin w.length

/-- Real-time cellular automata strictly extend the regular languages on every nonempty
finite alphabet. The witness depends only on input length. -/
theorem isRegular_ssubset_realTime (α : Type u) [Finite α] [Nonempty α] :
    {L : Language α | L.IsRegular} ⊂ realTime α :=
  ⟨isRegular_subset_realTime α,
    fun h => Language.not_isRegular_pow2Length α (h (pow2Length_mem_realTime α))⟩

end Cslib.Automata.CA
