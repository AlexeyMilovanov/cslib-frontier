/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.XorChoice
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Tactic.PolyTime

/-!
# Recognizing disjoint triangles in an incidence encoding

For edges of weight two, a triangle is an isolated component exactly when all three
pairs occur and every edge meets its vertex set evenly. The latter condition is a
three-column parity check. The test scans the original words, with no supplied
partition of the vertex set.
-/

public section

namespace Cslib.Complexity.XorChoice

open Turing.MultiTapeTM

/-- Some incidence word contains both vertices. -/
@[expose] def Adjacent (ws : List (List Bool)) (i j : ℕ) : Prop :=
  ∃ w ∈ ws, w.getD i false = true ∧ w.getD j false = true

/-- In a graph of weight-two words, the three vertices form an isolated triangle.
The last condition excludes edges meeting the triangle at just one endpoint. -/
@[expose] def IsolatedTriangle (ws : List (List Bool)) (i j k : ℕ) : Prop :=
  i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ Adjacent ws i j ∧ Adjacent ws j k ∧ Adjacent ws k i ∧
    ∀ w ∈ ws, (w.getD i false ^^ w.getD j false) = w.getD k false

/-- The incidence words are distinct across all colors and every vertex lies in
an isolated triangle. Used with weight-two words of the target width. -/
@[expose] def TriangleUnion (a : XorChoiceInstance) : Prop :=
  a.lists.flatten.Nodup ∧ ∀ i < a.target.length, ∃ j < a.target.length,
    ∃ k < a.target.length, IsolatedTriangle a.lists.flatten i j k

private def triangleWords : List (List Bool) :=
  [[true, true, false], [true, false, true], [false, true, true]]

private example : TriangleUnion ⟨[triangleWords], [false, false, false]⟩ := by
  unfold TriangleUnion IsolatedTriangle Adjacent
  decide

private example : ¬ TriangleUnion ⟨[triangleWords, triangleWords], [false, false, false]⟩ := by
  intro h
  exact (by decide : ¬ [triangleWords, triangleWords].flatten.Nodup) h.1

private example : ¬ TriangleUnion ⟨[triangleWords], [false, false, false, false]⟩ := by
  unfold TriangleUnion IsolatedTriangle Adjacent
  decide

private def edge (ws : List (List Bool)) (i j : ℕ) : Bool :=
  ws.any fun w => w.getD i false && w.getD j false

private def checkTriangles (a : XorChoiceInstance) : Bool :=
  let ws := a.lists.flatten
  let vs := List.range a.target.length
  decide ws.Nodup && vs.all fun i => vs.any fun j => vs.any fun k =>
    (i != j) && (j != k) && (k != i) && edge ws i j && edge ws j k && edge ws k i &&
      ws.all fun w => (w.getD i false ^^ w.getD j false) == w.getD k false

/-- Checking the triangle condition preserves NP membership. -/
theorem TriangleUnion.mem_NP {L : Set XorChoiceInstance} (h : L ∈ NP encXorChoice) :
    {a | TriangleUnion a ∧ a ∈ L} ∈ NP encXorChoice := by
  have hp : ComputableInPolyTime checkTriangles encXorChoice encBool := by
    polytime [checkTriangles, edge]
  refine mem_NP_of_guard hp h fun a => ?_
  simp only [checkTriangles, TriangleUnion, Set.mem_ofPred_eq]
  generalize a.lists.flatten = ws
  simp [edge, IsolatedTriangle, Adjacent, and_assoc]

end Cslib.Complexity.XorChoice
