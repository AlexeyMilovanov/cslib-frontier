/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing
import CslibFrontier.Foundations.Geometry.Orthogonal.Subdivision
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Routes
import CslibFrontier.Foundations.Geometry.Orthogonal.Neighborhood
import CslibFrontier.Foundations.Geometry.Orthogonal.Trim
import Mathlib.Data.List.GetD

/-!
# Unit refinement of an orthogonal drawing

Scale the grid and list the unit steps of every route. The refined drawing has
the same graph, including the order of all vertices and edge occurrences. A
positive dilation preserves all incidences and bounds the refined coordinates.
-/

public section

namespace Cslib.Complexity.Graph

open Orthogonal

/-- Scale the positions and replace every scaled route by its unit subdivision. -/
def OrthogonalDrawing.unitRefinement (d : OrthogonalDrawing) (k : ℕ) :
    OrthogonalDrawing :=
  ⟨d.positions.map (k • ·), d.routes.map (subdivide ∘ dilateRoute k)⟩

private theorem unitRefinement_route {G : Graph} {d : OrthogonalDrawing}
    (hd : G.IsPlanarOrthogonalDrawing d) (k : ℕ) {i : ℕ} (hi : i < G.edges.length) :
    (d.unitRefinement k).routes.getD i [] = subdivide (dilateRoute k (d.routes.getD i [])) := by
  have h : i < d.routes.length := hd.edgeCount ▸ hi
  rw [List.getD_eq_getElem _ _ (by simpa [OrthogonalDrawing.unitRefinement] using h),
    List.getD_eq_getElem _ _ h]
  simp [OrthogonalDrawing.unitRefinement]

/-- A declared vertex of a unit refinement is placed at its scaled original position. -/
theorem IsPlanarOrthogonalDrawing.drawingPosition_unitRefinement {G : Graph} {d : OrthogonalDrawing}
    (hd : G.IsPlanarOrthogonalDrawing d) (k : ℕ) {v : ℕ} (hv : v ∈ G.vertices) :
    G.drawingPosition (d.unitRefinement k) v = k • G.drawingPosition d v := by
  have h : G.vertices.idxOf v < d.positions.length :=
    hd.vertexCount ▸ List.idxOf_lt_length_of_mem hv
  unfold drawingPosition
  rw [List.getD_eq_getElem _ _ (by simpa [OrthogonalDrawing.unitRefinement] using h),
    List.getD_eq_getElem _ _ h]
  simp [OrthogonalDrawing.unitRefinement]

private theorem unitRefinement_support {G : Graph} {d : OrthogonalDrawing}
    (hd : G.IsPlanarOrthogonalDrawing d) {k : ℕ} (hk : k ≠ 0) {i : ℕ} (hi : i < G.edges.length) :
    support ((d.unitRefinement k).routes.getD i []) =
      (fun p : ℝ × ℝ => (k : ℝ) • p) '' support (d.routes.getD i []) := by
  rw [unitRefinement_route hd k hi,
    support_subdivide ((isOrthogonal_dilateRoute_iff hk _).2 (hd.orthogonal i hi)),
    support_dilateRoute]

/-- Every segment of a refined orthogonal route has unit Manhattan length. -/
theorem IsPlanarOrthogonalDrawing.unitRefinement_unit {G : Graph} {d : OrthogonalDrawing}
    (hd : G.IsPlanarOrthogonalDrawing d) {k : ℕ} (hk : k ≠ 0) {i : ℕ} (hi : i < G.edges.length)
    {e : Point × Point} (he : e ∈ ((d.unitRefinement k).routes.getD i []).consecutivePairs) :
    length e.1 e.2 = 1 := by
  rw [unitRefinement_route hd k hi] at he
  exact subdivide_unit ((isOrthogonal_dilateRoute_iff hk _).2 (hd.orthogonal i hi)) he

/-- Positive dilation and refinement preserve planarity and every edge occurrence. -/
theorem IsPlanarOrthogonalDrawing.unitRefinement {G : Graph} {d : OrthogonalDrawing}
    (hd : G.IsPlanarOrthogonalDrawing d) {k : ℕ} (hk : k ≠ 0) :
    G.IsPlanarOrthogonalDrawing (d.unitRefinement k) := by
  have injective : Function.Injective (fun p : ℝ × ℝ => (k : ℝ) • p) :=
    smul_right_injective _ (Nat.cast_ne_zero.mpr hk)
  refine ⟨by simp [OrthogonalDrawing.unitRefinement, hd.vertexCount],
    by simp [OrthogonalDrawing.unitRefinement, hd.edgeCount], hd.labelsNodup,
    hd.positionsNodup.map (fun _ _ eq => nsmul_point_injective hk eq), hd.endpointsDeclared,
    hd.loopless, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hu, hv⟩ := hd.endpointsDeclared _ (List.getElem_mem hi)
    have he := hd.endpoints i hi
    dsimp only at he ⊢
    rw [hd.drawingPosition_unitRefinement k hu, hd.drawingPosition_unitRefinement k hv,
      unitRefinement_route hd k hi]
    have shift {a b : Point} (h : (d.routes.getD i []).head? = some a ∧
        (d.routes.getD i []).getLast? = some b) :
        (subdivide (dilateRoute k (d.routes.getD i []))).head? = some (k • a) ∧
        (subdivide (dilateRoute k (d.routes.getD i []))).getLast? = some (k • b) := by
      rw [subdivide_head,
        subdivide_last ((isOrthogonal_dilateRoute_iff hk _).2 (hd.orthogonal i hi))]
      simp only [dilateRoute, List.head?_map, List.getLast?_map, h.1, h.2, Option.map_some,
        and_true]
    exact he.imp shift shift
  · intro i hi e he
    exact axisAligned_of_length_eq_one (hd.unitRefinement_unit hk hi he)
  · intro i hi
    rw [unitRefinement_route hd k hi]
    exact isSimple_of_unit_nodup
      (subdivide_nodup ((isOrthogonal_dilateRoute_iff hk _).2 (hd.orthogonal i hi))
        ((isSimple_dilateRoute_iff hk _).2 (hd.simple i hi)))
      (fun _ => subdivide_unit ((isOrthogonal_dilateRoute_iff hk _).2 (hd.orthogonal i hi)))
  · intro i hi v hv hm
    rw [hd.drawingPosition_unitRefinement k hv, realPoint_nsmul,
      unitRefinement_support hd hk hi, injective.mem_set_image] at hm
    exact hd.avoidsVertices i hi v hv hm
  · intro i hi j hj hne p hp hq
    rw [unitRefinement_support hd hk hi] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    rw [unitRefinement_support hd hk hj, injective.mem_set_image] at hq
    obtain ⟨v, hv, he, he', rfl⟩ := hd.contacts i hi j hj hne z hz hq
    exact ⟨v, hv, he, he', by rw [hd.drawingPosition_unitRefinement k hv, realPoint_nsmul]⟩

/-- A proper route has at least one more refined point than the dilation factor. -/
theorem IsPlanarOrthogonalDrawing.unitRefinement_length {G : Graph} {d : OrthogonalDrawing}
    (hd : G.IsPlanarOrthogonalDrawing d) (k : ℕ) {i : ℕ} (hi : i < G.edges.length) :
    k + 1 ≤ ((d.unitRefinement k).routes.getD i []).length := by
  have hlen := OrthogonalDrawing.sourceRoute_length_ge_two hd hi
  rw [OrthogonalDrawing.length_sourceRoute] at hlen
  have ho := hd.orthogonal i hi
  rw [unitRefinement_route hd k hi]
  rcases he : d.routes.getD i [] with _ | ⟨a, _ | ⟨b, r⟩⟩
  · rw [he] at hlen
    simp at hlen
  · rw [he] at hlen
    simp at hlen
  · rw [he] at ho
    have hseg := ho (a, b) (by simp [List.consecutivePairs])
    have hpos : 0 < length a b := length_pos_of_axisAligned hseg
    have hwire : 1 ≤ wireLength (a :: b :: r) := by
      simp only [wireLength, List.consecutivePairs, List.tail_cons, List.zip_cons_cons,
        List.map_cons, List.sum_cons]
      omega
    rw [subdivide_length, wireLength_dilateRoute]
    simp only [dilateRoute, List.map_cons, List.cons_ne_nil, ↓reduceIte]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right k hwire) 1

/-- A unit refinement uses the same rectangle with both side lengths multiplied by the scale. -/
theorem IsPlanarOrthogonalDrawing.unitRefinement_fits {G : Graph} {d : OrthogonalDrawing}
    (hd : G.IsPlanarOrthogonalDrawing d) {k w h : ℕ} (hk : k ≠ 0) (hf : drawingFits d w h) :
    drawingFits (d.unitRefinement k) (k * w) (k * h) := by
  have bounds {p : Point} (hp : 0 ≤ p.1 ∧ p.1 ≤ w ∧ 0 ≤ p.2 ∧ p.2 ≤ h) :
      0 ≤ (k • p).1 ∧ (k • p).1 ≤ (k * w : ℕ) ∧
        0 ≤ (k • p).2 ∧ (k • p).2 ≤ (k * h : ℕ) := by
    simp only [Prod.smul_fst, Prod.smul_snd, Int.nsmul_eq_mul, Nat.cast_mul]
    exact ⟨mul_nonneg (Int.natCast_nonneg _) hp.1,
      mul_le_mul_of_nonneg_left hp.2.1 (Int.natCast_nonneg _),
      mul_nonneg (Int.natCast_nonneg _) hp.2.2.1,
      mul_le_mul_of_nonneg_left hp.2.2.2 (Int.natCast_nonneg _)⟩
  refine ⟨?_, ?_⟩
  · intro a ha
    change a ∈ d.positions.map (k • ·) at ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact bounds (hf.1 p hp)
  · intro route hroute p hp
    change route ∈ d.routes.map (subdivide ∘ dilateRoute k) at hroute
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hroute
    obtain ⟨i, hi, hir⟩ := List.getElem_of_mem hr
    have ho : IsOrthogonal (dilateRoute k r) := by
      apply (isOrthogonal_dilateRoute_iff hk _).2
      rw [← hir, ← List.getD_eq_getElem _ _ hi]
      exact hd.orthogonal i (hd.edgeCount ▸ hi)
    have hm : realPoint p ∈ support (dilateRoute k r) :=
      support_subdivide ho ▸ Or.inl ⟨p, hp, rfl⟩
    exact point_bounds_of_mem_support ho (fun q hq => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
      exact bounds (hf.2 r hr x hx)) hm

end Cslib.Complexity.Graph
