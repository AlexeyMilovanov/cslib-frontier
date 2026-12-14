/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Stations

/-!
# Spanning paths through a line of stations

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikStationLine.lean.
-/

public section

namespace Cslib.Complexity.Plesnik.Station

variable {A V W : Type} {n k : ℕ}

/-- A row of n copies of one station followed by a given terminal station.
    The terminal station may itself be another row. -/
@[expose] def Line (V W : Type) : Nat → Type
  | 0 => W
  | n + 1 => Sum V (Line V W n)

instance lineDecidable (V W : Type) [DecidableEq V] [DecidableEq W] (n : Nat) :
    DecidableEq (Line V W n) :=
  match n with
  | 0 => inferInstanceAs (DecidableEq W)
  | n + 1 =>
    letI := lineDecidable V W n
    inferInstanceAs (DecidableEq (Sum V (Line V W n)))

/-- Concatenate `n` copies of the same station followed by a final station. -/
@[expose]
def line [DecidableEq V] (a : Station V) (b : Station W) : (n : Nat) → Station (Line V W n)
  | 0 => b
  | n + 1 => a.append (line a b n)

/-- Include a vertex of the indexed repeated station in the line. -/
@[expose] def atCell {V W : Type} : (n : Nat) → Fin n → V → Line V W n
  | 0, i => Fin.elim0 i
  | n + 1, i => Fin.cases Sum.inl (fun j v => Sum.inr (atCell n j v)) i

/-- Include a vertex of the final station in the line. -/
@[expose] def atTail {V W : Type} : (n : Nat) → W → Line V W n
  | 0, w => w
  | n + 1, w => .inr (atTail n w)

/-- A vertex in a repeated cell keeps its station's enabled slots. -/
theorem enabled_atCell [DecidableEq V] (a : Station V) (b : Station W) (k : Nat)
    (i : Fin k) (v : V) (s : Bool) :
    (line a b k).enabled (atCell k i v) s = a.enabled v s := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih => exact Fin.cases rfl (fun j => ih j) i

/-- A vertex in the terminal station keeps its station's enabled slots. -/
theorem enabled_atTail [DecidableEq V] (a : Station V) (b : Station W) (k : Nat)
    (v : W) (s : Bool) :
    (line a b k).enabled (atTail k v) s = b.enabled v s := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- An internal arc of a repeated station keeps its destination and remains
internal when included in the line. -/
theorem internal_atCell [DecidableEq V] (a : Station V) (b : Station W) (k : ℕ)
    (i : Fin k) (v : V) (s : Bool) (inside : v ≠ a.exit) :
    (line a b k).dest (atCell k i v) s = atCell k i (a.dest v s) ∧
      atCell k i v ≠ (line a b k).exit := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨?_, Sum.inl_ne_inr⟩
      change (if v = a.exit then Sum.inr (line a b k).entry else Sum.inl (a.dest v s)) =
        Sum.inl (a.dest v s)
      simp only [inside, ite_false]
    · obtain ⟨hd, hn⟩ := ih j
      exact ⟨congrArg Sum.inr hd, fun e => hn (Sum.inr.inj e)⟩

/-- An internal arc of the final station keeps its destination and remains
internal when included in the line. -/
theorem internal_atTail [DecidableEq V] (a : Station V) (b : Station W) (k : ℕ)
    (v : W) (s : Bool) (inside : v ≠ b.exit) :
    (line a b k).dest (atTail k v) s = atTail k (b.dest v s) ∧
      atTail k v ≠ (line a b k).exit := by
  induction k with
  | zero => exact ⟨rfl, inside⟩
  | succ k ih =>
    exact ⟨congrArg Sum.inr ih.1, fun e => ih.2 (Sum.inr.inj e)⟩

/-- Assemble a slot selection on the line from its station selections. -/
def assign {V W : Type} : (n : Nat) → (Fin n → V → Bool) → (W → Bool) → Line V W n → Bool
  | 0, _, last => last
  | n + 1, rows, last => Sum.elim (rows 0) (assign n (fun j => rows j.succ) last)

@[simp] theorem assign_cell {V W : Type} (n : Nat) (rows : Fin n → V → Bool) (last : W → Bool)
    (i : Fin n) (v : V) : assign n rows last (atCell n i v) = rows i v := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih => exact Fin.cases rfl (fun j => ih (fun k => rows k.succ) j) i

@[simp] theorem assign_tail {V W : Type} (n : Nat) (rows : Fin n → V → Bool) (last : W →
  Bool) (w : W) :
    assign n rows last (atTail n w) = last w := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (fun k => rows k.succ)

theorem line_iff [DecidableEq V] (a : Station V) (b : Station W) (n : Nat) (p : Line V W n → Bool) :
    (line a b n).Uses p ↔ (∀ j, a.Uses (fun v => p (atCell n j v))) ∧
      b.Uses (fun w => p (atTail n w)) := by
  induction n with
  | zero =>
    exact ⟨fun h => ⟨fun j => Fin.elim0 j, h⟩, And.right⟩
  | succ n ih =>
    let f := fun v : V => p (.inl v)
    let rem := fun w : Line V W n => p (.inr w)
    have eq : p = Sum.elim f rem := funext (fun z => by cases z <;> rfl)
    change (a.append (line a b n)).Uses p ↔ _
    rw [eq, append_iff, ih]
    exact ⟨fun ⟨head, tail, last⟩ => ⟨Fin.cases head tail, last⟩,
      fun ⟨rows, last⟩ => ⟨rows 0, (fun j => rows j.succ), last⟩⟩

theorem line_assign [DecidableEq V] (a : Station V) (b : Station W) (n : Nat)
    (rows : Fin n → V → Bool) (last : W → Bool) (first : ∀ j, a.Uses (rows j)) (final : b.Uses
      last) :
    (line a b n).Uses (assign n rows last) := by
  rw [line_iff]; simpa using And.intro first final

end Cslib.Complexity.Plesnik.Station
