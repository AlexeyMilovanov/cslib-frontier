/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordTraversal
public import CslibFrontier.Computability.WordRAM.WordStack

/-!
# Correctness of the physical preorder stack

A two-word stack entry stores one pending degree and gate. The native transition computes
the abstract scanner's verdict even for malformed certificate words. Every successful
transition realizes the scanner's new agenda, including the order of both split children.

The refinement uses the stack implementation of the preorder check in place of the
interval test in the proof of Lemma 16.2. It covers a single step on a nonempty agenda.

## Main results

* `step_refines_scan` gives the 44-tick bound, the stack invariant and the memory frame.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 16, Lemma 16.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.Traversal

open Cslib.WordRAM

/-- A pending node occupies a degree word followed by its gate index. -/
@[expose] def nodeSpec (s : ℕ) : RecordSpec (PendingNode s) 2 where
  toWords a := ![a.degree, a.gate.val]

/-- The pointer just past the active stack and all its pending degree/gate pairs. -/
@[expose] def StackAt {s : ℕ} (q : State) (todo : List (PendingNode s)) : Prop :=
  q.top = q.base + todo.length * 2 ∧ WordStack.Holds (nodeSpec s) q.base todo q.mem

/-- Run the abstract preorder transition on the physical six words. -/
@[expose] def next (m s n : ℕ) (q : State) (todo : List (PendingNode s)) :=
  (decode m s n (rowAt q)).bind fun a => scan todo [a]

private theorem splitHolds {s b : ℕ} {mem : ℕ → ℕ}
    {todo : List (PendingNode s)}
    (h : WordStack.Holds (nodeSpec s) b todo mem) (u v : PendingNode s) :
    WordStack.Holds (nodeSpec s) b (u :: v :: todo)
      (writeWords mem (b + todo.length * 2) ![v.degree, v.gate.val, u.degree, u.gate.val]) := by
  have h' := (h.push_write v).push_write u
  rw [List.length_cons, Nat.succ_mul, ← Nat.add_assoc] at h'
  exact h'

/-- On a represented nonempty agenda, one native transition returns the abstract
scanner's verdict and represents the complete new agenda whenever it succeeds. -/
private theorem advanced_spec {m s n d : ℕ} (q : State) (g : Fin (s + 1))
    (todo : List (PendingNode s)) (hs : StackAt q (⟨d, g⟩ :: todo)) :
    let y := advanced m s n q g
    let after := next m s n q (⟨d, g⟩ :: todo)
    y.verdict = after.isSome.toNat ∧ ∀ items, after = some items → StackAt y items := by
  obtain ⟨ht, hpair, htail⟩ := hs
  have hptr : q.top - 2 = q.base + todo.length * 2 := by simp at ht; omega
  have hd : q.mem (q.top - 2) = d := by rw [hptr]; exact hpair 0
  cases ha : decode m s n (rowAt q) with
  | none =>
    simp [advanced, inspected, next, ha]
  | some a =>
    have hw := encode_of_decode ha
    simp only [next, advanced, inspected, hd, ha, Option.bind_some]
    rw [← hw]
    rcases a with ⟨a, i⟩ | ⟨a, k, e, l, r⟩
    · by_cases hv : d = 1 ∧ a = g
      · simp [scan, hv, encode, StackAt, hptr, htail]
      · simp [scan, hv, encode]
    · by_cases hv : a = g ∧ k.val = d ∧ 0 < e.val ∧ e.val < d
      · have hp := splitHolds htail ⟨e.val, l⟩ ⟨d - e.val, r⟩
        simp only [scan, ite_eq_left hv]
        have hlen : q.base + todo.length * 2 + 4 =
            q.base + (todo.length + 1 + 1) * 2 := by omega
        simpa [encode, StackAt, hptr, pushed] using And.intro hlen hp
      · simp only [scan, ite_eq_right hv]
        simp

/-- A transition consumes exactly six words and preserves memory outside the two child slots. -/
private theorem advanced_frame {m s n : ℕ} (q : State) (g : Fin (s + 1)) :
    let y := advanced m s n q g
    y.cursor = q.cursor + 6 ∧ y.base = q.base ∧ y.remaining = q.remaining ∧
      ∀ a, a < q.top - 2 ∨ q.top - 2 + 4 ≤ a → y.mem a = q.mem a := by
  unfold advanced
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  · refine ⟨rfl, rfl, rfl, fun a ha => writeWords_of_not_owns ?_⟩
    change ¬(q.top - 2 ≤ a ∧ a < q.top - 2 + 4)
    omega

/-- Starting from a physical stack with a pending node, the fixed program returns the
abstract scanner's success bit and, on success, the stack for the next iteration. -/
theorem step_refines_scan {m s n d w : ℕ} (q : State) (g : Fin (s + 1))
    (todo : List (PendingNode s)) (hs : StackAt q (⟨d, g⟩ :: todo))
    (hd : Fits w d) (ht : Fits w (q.top + 2)) (hc : Fits w (q.cursor + 6)) :
    ∃ y : State, ExecWithin w step (q.data m s n) (y.data m s n) 44 ∧
      y.verdict = (next m s n q (⟨d, g⟩ :: todo)).isSome.toNat ∧
      (∀ items, next m s n q (⟨d, g⟩ :: todo) = some items → StackAt y items) ∧
      y.cursor = q.cursor + 6 ∧ y.base = q.base ∧ y.remaining = q.remaining ∧
      ∀ a, a < q.top - 2 ∨ q.top - 2 + 4 ≤ a → y.mem a = q.mem a := by
  have htop := hs.1
  simp only [List.length_cons, Nat.succ_mul] at htop
  have hp : q.top - 2 = q.base + todo.length * 2 := by omega
  have hdeg : q.mem (q.top - 2) = d := by rw [hp]; exact hs.2.1 0
  have hgate : q.mem (q.top - 2 + 1) = g.val := by rw [hp]; exact hs.2.1 1
  have h := advanced_spec (m := m) (n := n) q g todo hs
  exact ⟨_, step_exec q g hgate (by omega) (hdeg ▸ hd) ht hc, h.1, h.2, advanced_frame q g⟩

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.Traversal
