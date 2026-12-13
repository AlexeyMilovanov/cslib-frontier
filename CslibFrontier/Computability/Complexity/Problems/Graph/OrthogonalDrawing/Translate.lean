/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing
public import CslibFrontier.Foundations.Geometry.Orthogonal.Macrocell
import Mathlib.Data.List.GetD

/-!
# Translating planar orthogonal drawings

Translate all positions and routes by one integer displacement. Planarity is preserved
because translation preserves the complete real support of each route up to the same
displacement.
-/

public section

namespace Cslib.Complexity.Graph

open Orthogonal

/-- Displace all positions and route points by the same integer vector. -/
@[expose] def OrthogonalDrawing.translate (d : OrthogonalDrawing) (v : Point) :
    OrthogonalDrawing :=
  ⟨d.positions.map (· + v), d.routes.map (Orthogonal.translate v)⟩

/-- The translated position of a declared vertex is displaced by the same vector. -/
theorem IsPlanarOrthogonalDrawing.drawingPosition_translate {G : Graph} {d : OrthogonalDrawing}
    (h : G.IsPlanarOrthogonalDrawing d) (v : Point) {u : ℕ} (hu : u ∈ G.vertices) :
    G.drawingPosition (d.translate v) u = G.drawingPosition d u + v := by
  have hi : G.vertices.idxOf u < d.positions.length := by
    rw [h.vertexCount]
    exact List.idxOf_lt_length_of_mem hu
  unfold drawingPosition
  rw [List.getD_eq_getElem _ _ (by simpa [OrthogonalDrawing.translate] using hi),
    List.getD_eq_getElem _ _ hi]
  simp [OrthogonalDrawing.translate]

/-- A common translation of the vertices and routes preserves a planar orthogonal drawing. -/
theorem IsPlanarOrthogonalDrawing.translate {G : Graph} {d : OrthogonalDrawing}
    (h : G.IsPlanarOrthogonalDrawing d) (v : Point) :
    G.IsPlanarOrthogonalDrawing (d.translate v) := by
  have route (i : ℕ) (hi : i < G.edges.length) :
      (d.translate v).routes.getD i [] = Orthogonal.translate v (d.routes.getD i []) := by
    have hd : i < d.routes.length := by simpa only [h.edgeCount] using hi
    rw [List.getD_eq_getElem _ _ (by simpa [OrthogonalDrawing.translate] using hd),
      List.getD_eq_getElem _ _ hd]
    simp [OrthogonalDrawing.translate]
  refine ⟨by simp [OrthogonalDrawing.translate, h.vertexCount],
    by simp [OrthogonalDrawing.translate, h.edgeCount], h.labelsNodup,
    h.positionsNodup.map (fun _ _ eq => add_right_cancel eq),
    h.endpointsDeclared, h.loopless, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hsource, htarget⟩ := h.endpointsDeclared G.edges[i] (List.getElem_mem hi)
    have he := h.endpoints i hi
    dsimp only at he ⊢
    rw [route i hi, h.drawingPosition_translate v hsource, h.drawingPosition_translate v htarget]
    have shift {a b : Point} {r : Route} (hab : r.head? = some a ∧ r.getLast? = some b) :
        (Orthogonal.translate v r).head? = some (a + v) ∧
          (Orthogonal.translate v r).getLast? = some (b + v) := by
      simp [Orthogonal.translate, List.head?_map, List.getLast?_map, hab.1, hab.2]
    exact he.imp shift shift
  · intro i hi
    exact route i hi ▸ (isOrthogonal_translate_iff _ _).2 (h.orthogonal i hi)
  · intro i hi
    exact route i hi ▸ (isSimple_translate_iff _ _).2 (h.simple i hi)
  · intro i hi u hu hm
    rw [route i hi, h.drawingPosition_translate v hu, realPoint_add] at hm
    exact h.avoidsVertices i hi u hu ((mem_support_translate_iff _ _ _).1 hm)
  · intro i hi j hj hne p hp hq
    have old (k : ℕ) (hk : k < G.edges.length)
        (hm : p ∈ support ((d.translate v).routes.getD k [])) :
        p - realPoint v ∈ support (d.routes.getD k []) := by
      apply (mem_support_translate_iff v _ (p - realPoint v)).1
      simpa only [route k hk, sub_add_cancel] using hm
    obtain ⟨u, hu, h1, h2, heq⟩ := h.contacts i hi j hj hne _ (old i hi hp) (old j hj hq)
    exact ⟨u, hu, h1, h2, by
      rw [h.drawingPosition_translate v hu, realPoint_add, ← heq, sub_add_cancel]⟩

end Cslib.Complexity.Graph
