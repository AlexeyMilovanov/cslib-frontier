/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Paths

/-!
# Directed clause and exclusive-or gadgets

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikGadgets.lean.
-/

public section

namespace Cslib.Complexity.Plesnik

/-! Directed arc transcriptions from J. Plesník, Information Processing Letters 8
(1979), pp. 200–201, Figs. 2–4, DOI 10.1016/0020-0190(79)90023-1. -/

namespace ExclusiveOr

/-- Figure 4. Top vertices are 0,1,2,3 from left to right. Bottom vertices
    are 4,5,6,7 in the same order. External inputs enter 0 or 7, and external
    outputs leave 3 or 4. -/
@[expose] def next : Fin 8 → List (Fin 8)
  | 0 => [4] | 1 => [0, 2] | 2 => [6] | 3 => [2]
  | 4 => [5] | 5 => [1] | 6 => [5, 7] | 7 => [3]

/-- Test whether an XOR vertex is one of the two exit vertices. -/
@[expose] def terminal (v : Fin 8) := v == 3 || v == 4

/-- The spanning path from the top input to the top output of the XOR gadget. -/
@[expose] def top : List (Fin 8) := [0, 4, 5, 1, 2, 6, 7, 3]
/-- The spanning path from the bottom input to the bottom output of the XOR gadget. -/
@[expose] def bottom : List (Fin 8) := [7, 3, 2, 6, 5, 1, 0, 4]

end ExclusiveOr

namespace ThreeOr

/-- Figure 2. Number levels from bottom to top. In each level of eight,
    offsets 0 and 1 are the two ends of the old double arc, 2 and 3 are
    bottom and top in the right column, 4 and 5 in the middle column,
    and 6 and 7 in the left column. The right bypass is the direct arc
    from offset 0 to 1. The left column closes around all three levels. -/
@[expose] def next : Fin 24 → List (Fin 24)
  | 0 => [1, 2] | 1 => [8] | 2 => [4] | 3 => [1, 2]
  | 4 => [6, 5] | 5 => [3] | 6 => [23] | 7 => [5, 6]
  | 8 => [9, 10] | 9 => [16] | 10 => [12] | 11 => [9, 10]
  | 12 => [14, 13] | 13 => [11] | 14 => [7] | 15 => [13, 14]
  | 16 => [17, 18] | 17 => [] | 18 => [20] | 19 => [17, 18]
  | 20 => [22, 21] | 21 => [19] | 22 => [15] | _ => [21, 22]

/-- Test whether a clause vertex is its designated exit. -/
@[expose] def terminal (v : Fin 24) := v == 17

/-- A path from the clause entry to its exit that uses every vertex exactly once. -/
@[expose] def Spanning (p : List (Fin 24)) : Prop :=
  Trace next terminal [] 0 p ∧ p.Perm (List.finRange 24)

/-- The enumerated spanning paths from the clause gadget's entry to its exit. -/
@[expose] def spanningPaths :=
  (traces next terminal 24 [] 0).filter (fun p => decide (p.Perm (List.finRange 24)))

theorem checked_paths (p : List (Fin 24)) : p ∈ spanningPaths ↔ Spanning p := by
  simp only [spanningPaths, List.mem_filter, mem_traces, decide_eq_true_eq, Spanning]
  constructor
  · exact fun ⟨⟨t, _⟩, perm⟩ => ⟨t, perm⟩
  · rintro ⟨t, perm⟩
    exact ⟨⟨t, by have := perm.length_eq; simp at this;omega⟩, perm⟩

/-- The three path indicators in clause-position order. -/
abbrev State := Bool × Bool × Bool
/-- The three indicators for arcs entering the literal detours. -/
@[expose] def entry (p : List (Fin 24)) : State := (usesArc 0 2 p, usesArc 8 10 p, usesArc 16 18 p)
/-- Read the indicator for one of the three clause positions. -/
@[expose] def bit (state : State) : Fin 3 → Bool :=
  let (low, middle, high) := state
  fun
  | 0 => low
  | 1 => middle
  | _ => high

-- The finite path enumerator recurses through the 24 gadget vertices.
private theorem check :
    spanningPaths.length = 12 ∧
    ∀ a b c : Bool, (spanningPaths.map entry).contains (a, b, c) = (a || b || c) := by
  decide +kernel

/-- Every nonzero three-bit literal pattern is realized, and the all-false
    pattern is impossible. The clause admits 12 directed Hamiltonian paths,
    so counting paths is different from counting truth assignments. -/
theorem exact_patterns (a b c : Bool) :
    (∃ p, Spanning p ∧ entry p = (a, b, c)) ↔ (a = true ∨ b = true ∨ c = true) := by
  have eq := check.2 a b c
  constructor
  · rintro ⟨p, h, sig⟩
    have mem := List.mem_map.mpr ⟨p, (checked_paths p).mpr h, sig⟩
    rw [← List.contains_iff_mem] at mem
    rwa [eq, Bool.or_eq_true, Bool.or_eq_true, or_assoc] at mem
  · intro h
    have mem : (spanningPaths.map entry).contains (a, b, c) = true := by
      rwa [eq, Bool.or_eq_true, Bool.or_eq_true, or_assoc]
    obtain ⟨p, hp, pat⟩ := List.mem_map.mp (List.contains_iff_mem.mp mem)
    exact ⟨p, (checked_paths p).mp hp, pat⟩

end ThreeOr
end Cslib.Complexity.Plesnik
