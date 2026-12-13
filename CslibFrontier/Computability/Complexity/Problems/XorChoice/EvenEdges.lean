/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.XorChoice.Three
import CslibFrontier.Foundations.Data.BitString.Parity

/-!
# Choosing one edge of each color with even degrees

Use incidence words on the vertices `0,…,n-1`. A word of weight two represents an
undirected edge with distinct endpoints. A list is a color class. Equal edges of
different colors are counted separately, including when both are chosen.
The target field of the XOR encoding supplies the vertex count and must be all zero.

## Main results

* `Cslib.Complexity.XorChoice.mem_iff_evenDegree` characterizes arbitrary zero-target
  selections by even degrees, also for hyperedges.
* `Cslib.Complexity.XorChoice.EvenEdges.npComplete` gives NP-completeness with three
  distinct edges per color.
* `Cslib.Complexity.XorChoice.EvenEdges.triangleUnion_npComplete` restricts the entire
  edge set to a disjoint union of triangles.
-/

public section

namespace Cslib.Complexity.XorChoice

open Finset

private theorem xor_zero_iff_even {y : List Bool} (hy : ∀ b ∈ y, b = false)
    {k : ℕ} (w : Fin k → BitString y.length) :
    BitString.listXor y.length (List.ofFn fun j => List.ofFn (w j)) = y ↔
      ∀ i, Even #{j | w j i = true} := by
  have he : List.ofFn (fun _ : Fin y.length => false) = y := by
    rw [List.ofFn_const]
    exact (List.eq_replicate_iff.mpr ⟨rfl, hy⟩).symm
  rw [BitString.listXor_eq_ofFn_sum]
  conv_lhs =>
    rhs
    rw [← he]
  rw [List.ofFn_injective.eq_iff, funext_iff]
  refine forall_congr' fun i => ?_
  simp only [BitString.ofList_ofFn]
  rw [Finset.sum_apply, ← parityOn_eq_sum, parityOn, decide_eq_false_iff_not, Nat.even_iff]
  omega

/-- At zero target every vertex must occur in an even number of selected words.
Choosing actual bit strings enforces the width of each selected edge, even if the
input lists contain other widths. The equivalence also holds for hyperedges. -/
theorem mem_iff_evenDegree {a : XorChoiceInstance} (hz : ∀ b ∈ a.target, b = false) :
    a ∈ XorChoice ↔
      ∃ w : Fin a.lists.length → BitString a.target.length,
        (∀ j, List.ofFn (w j) ∈ a.lists.get j) ∧ ∀ i, Even #{j | w j i = true} := by
  constructor
  · rintro ⟨ws, hw, hlen, hx⟩
    let v := fun j : Fin a.lists.length => ws.get (j.cast hw.length_eq)
    let w := fun j => BitString.ofList a.target.length (v j)
    have he (j) : List.ofFn (w j) = v j :=
      BitString.ofFn_ofList (hlen _ (List.get_mem _ _))
    refine ⟨w, fun j => ?_, (xor_zero_iff_even hz w).mp ?_⟩
    · rw [he]
      exact hw.get j.isLt (j.cast hw.length_eq).isLt
    · have hws : List.ofFn v = ws :=
        (List.ofFn_congr hw.length_eq.symm ws.get).symm.trans (List.ofFn_get ws)
      simpa only [he, hws] using hx
  · rintro ⟨w, hw, he⟩
    refine ⟨List.ofFn fun j => List.ofFn (w j), ?_, ?_, (xor_zero_iff_even hz w).mpr he⟩
    · rw [List.forall₂_iff_get]
      refine ⟨by simp, fun i hi hi' => ?_⟩
      simpa using hw ⟨i, hi⟩
    · intro v hv
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      simp

/-- Select one of three distinct edges of each color so every vertex has even degree.
Vertices are indexed by positions in the zero word. Each row is a color class. -/
@[expose] def EvenEdges : Set XorChoiceInstance :=
  {a | (∀ r ∈ a.lists, r.Nodup ∧ ∀ w ∈ r, w.count true = 2) ∧
    (∀ r ∈ a.lists, r.length = 3 ∧ ∀ w ∈ r, w.length = a.target.length) ∧
    (∀ b ∈ a.target, b = false) ∧
    ∃ w : Fin a.lists.length → BitString a.target.length,
      (∀ j, List.ofFn (w j) ∈ a.lists.get j) ∧ ∀ i, Even #{j | w j i = true}}

theorem evenEdges_eq_threeZeroPairs : EvenEdges = ThreeZeroPairs := by
  ext a
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hz =>
    (mem_iff_evenDegree hz).symm

/-- Even-degree selection with exactly three distinct edges per color is NP-complete. -/
theorem EvenEdges.npComplete : NPComplete encXorChoice EvenEdges :=
  evenEdges_eq_threeZeroPairs.symm ▸ ThreeZeroPairs.npComplete

/-- Selecting one edge of each color with even degrees remains NP-complete when
the whole graph is a disjoint union of triangles and each color occurs three times. -/
theorem EvenEdges.triangleUnion_npComplete :
    NPComplete encXorChoice {a | TriangleUnion a ∧ a ∈ EvenEdges} := by
  rw [evenEdges_eq_threeZeroPairs]
  exact ThreeZeroTriangles.npComplete

end Cslib.Complexity.XorChoice
