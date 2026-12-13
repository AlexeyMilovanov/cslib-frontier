/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Data.Finset.Card

/-!
# Counting distinct words accepted by a binary automaton

The input has a table of labelled transitions, one initial state, one accepting state, and a
specified word length. The Boolean state vectors used by the sampler implement the upstream
automaton's multistep transition relation.

## Main definitions

* `Cslib.Complexity.SharpNFA.Instance`: binary automaton instance with a fixed word length.
* `Cslib.Complexity.SharpNFA.Instance.automaton`: interpretation as an upstream
  `Cslib.Automata.NA.FinAcc`.
* `Cslib.Complexity.SharpNFA.Instance.predecessor`: canonical first witnessing predecessor.
* `Cslib.Complexity.SharpNFA.Instance.reachable`: Boolean state-reachability vector after a prefix.
* `Cslib.Complexity.SharpNFA.Instance.reachableAtLength`: Boolean length-`n` reachability vector.
* `Cslib.Complexity.SharpNFA.acceptedWordCount`: number of distinct accepted words of `x.length`.

## Main results

* `Cslib.Complexity.SharpNFA.Instance.reachable_iff`: `reachable` agrees with the multistep
  transition relation `MTr`.
* `Cslib.Complexity.SharpNFA.Instance.reachableAtLength_iff`: `reachableAtLength` decides whether
  some word of the requested length reaches a state.
-/

public section

namespace Cslib.Complexity.SharpNFA

open Automata

/-- A binary automaton with indexed states and a specified word length. -/
structure Instance where
  /-- Number of states. -/
  states : ℕ
  /-- The length of words to count. -/
  length : ℕ
  /-- The initial state. -/
  start : Fin states
  /-- The accepting state. -/
  accept : Fin states
  /-- Transition table, indexed by source state, letter, and destination state. -/
  transition : Fin states → Bool → Fin states → Bool

/-- Interpret the input table in the upstream automaton semantics. -/
@[expose] def Instance.automaton (x : Instance) : NA.FinAcc (Fin x.states) Bool where
  Tr i b j := x.transition i b j = true
  start := {x.start}
  accept := {x.accept}

/-- The first witnessing predecessor for a destination and letter, in state order. -/
@[expose] def Instance.predecessor (x : Instance) (row : Fin x.states → Bool) (b : Bool)
    (j : Fin x.states) : Option (Fin x.states) :=
  (List.finRange x.states).find? fun i => row i && x.transition i b j

/-- The state membership vector after reading a prefix. -/
@[expose] def Instance.reachable (x : Instance) (w : List Bool) : Fin x.states → Bool :=
  w.foldl (fun row b j => (x.predecessor row b j).isSome) (fun j => decide (x.start = j))

/-- One-letter step equation for `Instance.reachable`. -/
theorem Instance.reachable_append (x : Instance) (w : List Bool) (b : Bool)
    (j : Fin x.states) :
    x.reachable (w ++ [b]) j = (x.predecessor (x.reachable w) b j).isSome := by
  simp [reachable, List.foldl_append]

/-- Cached membership agrees with the multistep transition relation. -/
theorem Instance.reachable_iff (x : Instance) (w : List Bool) (j : Fin x.states) :
    x.reachable w j = true ↔ x.automaton.MTr x.start w j := by
  induction w using List.reverseRecOn generalizing j with
  | nil => simp [reachable, LTS.MTr.nil_iff]
  | append_singleton w b ih =>
    rw [reachable_append, LTS.MTr.append_iff]
    simp [predecessor, List.isSome_find?, ih, LTS.MTr.singleton_iff, automaton]

/-- States reachable by at least one word of a specified length. -/
@[expose] def Instance.reachableAtLength (x : Instance) : ℕ → Fin x.states → Bool
  | 0 => fun j => decide (x.start = j)
  | n + 1 => fun j =>
    (x.predecessor (x.reachableAtLength n) false j).isSome ||
      (x.predecessor (x.reachableAtLength n) true j).isSome

/-- The length-only reachability test detects a word accepted at the requested state. -/
theorem Instance.reachableAtLength_iff (x : Instance) (n : ℕ) (j : Fin x.states) :
    x.reachableAtLength n j = true ↔
      ∃ w : List Bool, w.length = n ∧ x.automaton.MTr x.start w j := by
  induction n generalizing j with
  | zero => simp [reachableAtLength, LTS.MTr.nil_iff]
  | succ n ih =>
    have extend (b : Bool) :
        (x.predecessor (x.reachableAtLength n) b j).isSome = true ↔
          ∃ w : List Bool, w.length = n ∧ x.automaton.MTr x.start (w ++ [b]) j := by
      simp only [predecessor, List.isSome_find?, List.any_eq_true, List.mem_finRange,
        Bool.and_eq_true, true_and, ih, LTS.MTr.append_iff, LTS.MTr.singleton_iff]
      constructor
      · rintro ⟨i, ⟨w, hn, hw⟩, htr⟩
        exact ⟨w, hn, i, hw, htr⟩
      · rintro ⟨w, hn, i, hw, htr⟩
        exact ⟨i, ⟨w, hn, hw⟩, htr⟩
    rw [reachableAtLength, Bool.or_eq_true, extend false, extend true]
    constructor
    · rintro (⟨w, hn, hw⟩ | ⟨w, hn, hw⟩)
      · exact ⟨w ++ [false], by simp [hn], hw⟩
      · exact ⟨w ++ [true], by simp [hn], hw⟩
    · rintro ⟨w, hn, hw⟩
      induction w using List.reverseRecOn with
      | nil => simp at hn
      | append_singleton w b _ =>
        have hlen : w.length = n := by simpa using hn
        cases b
        · exact Or.inl ⟨w, hlen, hw⟩
        · exact Or.inr ⟨w, hlen, hw⟩

/-- Count accepted words of the given length, counting each word once. -/
@[expose] def acceptedWordCount (x : Instance) : ℕ :=
  (Finset.univ.filter fun w : Fin x.length → Bool =>
    x.reachable (List.ofFn w) x.accept).card

end Cslib.Complexity.SharpNFA
