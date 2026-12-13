/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Undirected
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Routes
import CslibFrontier.Computability.Complexity.Problems.Graph.Ports
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.UnitRefinement
import CslibFrontier.Foundations.Geometry.Orthogonal.Neighborhood
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import CslibFrontier.Foundations.Data.List.Counting
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-!
# Orthogonal routes for the Hamiltonian vertex split

In a positive integer dilation, an incidence with only one edge on its side
can use the first two unit steps of that edge for its two gadget connectors.
If both ends of the edge are used, the steps at opposite ends are separated.
The split drawing has the ordinary vertex labels and stored edge order of
`Graph.split` and uses at most five times each side of the original rectangle.
-/

public section

namespace Cslib.Complexity.Graph

open Orthogonal OrthogonalDrawing

private structure Slice (r : Route) where
  first : ℕ
  last : ℕ
  nontrivial : first < last
  inBounds : last < r.length

namespace Slice

variable {r : Route}

/-- The consecutive listed points from the first index through the last index. -/
private def points (s : Slice r) : Route :=
  (r.drop s.first).take (s.last - s.first + 1)

private theorem length (s : Slice r) : s.points.length = s.last - s.first + 1 := by
  simp only [points, List.length_take, List.length_drop]
  have := s.inBounds
  have := s.nontrivial
  omega

private theorem getElem (s : Slice r) {i : ℕ} (hi : i < s.points.length) :
    s.points[i] = r.getD (s.first + i) (0, 0) := by
  have hi' := hi
  rw [s.length] at hi'
  rw [List.getD_eq_getElem _ _ (by have := s.inBounds; have := s.nontrivial; omega)]
  simp only [points, List.getElem_take, List.getElem_drop]

private theorem getLast?_eq (s : Slice r) :
    s.points.getLast? = some (r.getD s.last (0, 0)) := by
  have h : s.points.length - 1 < s.points.length := by rw [s.length]; omega
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem h, s.getElem h]
  congr 2
  have := s.nontrivial
  rw [s.length]
  omega

private theorem head?_eq (s : Slice r) :
    s.points.head? = some (r.getD s.first (0, 0)) := by
  have h : 0 < s.points.length := by rw [s.length]; omega
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h, s.getElem h, Nat.add_zero]

private theorem mem_iff (s : Slice r) {p : Point} :
    p ∈ s.points ↔ ∃ j, s.first ≤ j ∧ j ≤ s.last ∧ r.getD j (0, 0) = p := by
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    rw [s.getElem hi]
    rw [s.length] at hi
    exact ⟨s.first + i, by omega, by have := s.nontrivial; omega, rfl⟩
  · rintro ⟨i, hlo, hhi, rfl⟩
    have hi : i - s.first < s.points.length := by rw [s.length]; omega
    have he := s.getElem hi
    rw [Nat.add_sub_of_le hlo] at he
    exact he ▸ List.getElem_mem hi

private theorem consecutivePairs_iff (s : Slice r) {a b : Point} :
    (a, b) ∈ s.points.consecutivePairs ↔ ∃ j, s.first ≤ j ∧ j < s.last ∧
      r.getD j (0, 0) = a ∧ r.getD (j + 1) (0, 0) = b := by
  rw [List.mem_consecutivePairs_iff_exists_getElem]
  constructor
  · rintro ⟨i, hi, ha, hb⟩
    simp only [s.getElem] at ha hb
    rw [s.length] at hi
    exact ⟨s.first + i, by omega, by have := s.nontrivial; omega, ha,
      by simpa only [Nat.add_assoc] using hb⟩
  · rintro ⟨i, hlo, hhi, ha, hb⟩
    have hi : i - s.first + 1 < s.points.length := by rw [s.length]; omega
    refine ⟨i - s.first, hi, ?_, ?_⟩
    · rw [s.getElem, Nat.add_sub_of_le hlo, ha]
    · rw [s.getElem, ← Nat.add_assoc, Nat.add_sub_of_le hlo, hb]

private theorem pairs_subset (s : Slice r) {e : Point × Point}
    (he : e ∈ s.points.consecutivePairs) :
    e ∈ r.consecutivePairs := by
  obtain ⟨i, _, h, h1, h2⟩ := s.consecutivePairs_iff.mp he
  have hlt : i + 1 < r.length := (Nat.succ_le_of_lt h).trans_lt s.inBounds
  rw [List.getD_eq_getElem _ _ (by omega)] at h1
  rw [List.getD_eq_getElem _ _ hlt] at h2
  exact List.mem_consecutivePairs_iff_exists_getElem.mpr ⟨i, hlt, h1, h2⟩

private theorem points_sublist (s : Slice r) : s.points.Sublist r :=
  (List.take_sublist _ _).trans (List.drop_sublist _ _)

private theorem isSimple (s : Slice r) (hn : r.Nodup)
    (hu : ∀ e ∈ r.consecutivePairs, Orthogonal.length e.1 e.2 = 1) : IsSimple s.points :=
  isSimple_of_unit_nodup (hn.sublist s.points_sublist)
    (fun _ he => hu _ (s.pairs_subset he))

private theorem support_subset (s : Slice r) : support s.points ⊆ support r := by
  rintro p (⟨q, hq, rfl⟩ | ⟨e, he, hp⟩)
  · exact Or.inl ⟨q, s.points_sublist.subset hq, rfl⟩
  · exact Or.inr ⟨e, s.pairs_subset he, hp⟩

private theorem eq_of_getD_eq (hn : r.Nodup) {i j : ℕ} (hi : i < r.length) (hj : j < r.length)
    (h : r.getD i (0, 0) = r.getD j (0, 0)) : i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact hn.getElem_inj_iff.mp h

/-- Ordered intervals of a simple unit path can meet only at their common boundary. -/
private theorem contact (s t : Slice r) (horder : s.last ≤ t.first) (hn : r.Nodup)
    (hu : ∀ e ∈ r.consecutivePairs, Orthogonal.length e.1 e.2 = 1)
    {p : ℝ × ℝ} (hp : p ∈ support s.points) (hq : p ∈ support t.points) :
    s.last = t.first ∧ p = realPoint (r.getD s.last (0, 0)) := by
  have hseg (e : Point × Point) (he : e ∈ s.points.consecutivePairs)
      (f : Point × Point) (hf : f ∈ t.points.consecutivePairs) :
      e ≠ f ∧ e ≠ (f.2, f.1) := by
    obtain ⟨i, _, hsi, h1, _⟩ := s.consecutivePairs_iff.mp he
    obtain ⟨j, hj, htj, h2, h3⟩ := t.consecutivePairs_iff.mp hf
    have hi : i < r.length := hsi.trans s.inBounds
    have hj' : j + 1 < r.length := (Nat.succ_le_of_lt htj).trans_lt t.inBounds
    constructor
    · intro h
      have eq := eq_of_getD_eq hn hi (by omega) (h1.trans ((congrArg Prod.fst h).trans h2.symm))
      omega
    · intro h
      have eq := eq_of_getD_eq hn hi hj' (h1.trans ((congrArg Prod.fst h).trans h3.symm))
      omega
  obtain ⟨x, hx, hy, rfl⟩ := contact_unit_routes (fun _ he => hu _ (s.pairs_subset he))
    (fun _ he => hu _ (t.pairs_subset he)) hseg hp hq
  obtain ⟨i, _, hi, he⟩ := s.mem_iff.mp hx
  obtain ⟨j, hj, hj', hf⟩ := t.mem_iff.mp hy
  have eq := eq_of_getD_eq hn (hi.trans_lt s.inBounds) (hj'.trans_lt t.inBounds) (he.trans hf.symm)
  obtain rfl : i = s.last := by omega
  exact ⟨by omega, congrArg realPoint he.symm⟩

end Slice

private abbrev Declared (G : Graph) := {v : ℕ // v ∈ G.vertices}

private structure SplitFrame (G : Graph) where
  drawing : OrthogonalDrawing
  planar : G.IsPlanarOrthogonalDrawing drawing
  unit : ∀ (e : Fin G.edges.length) (p : Point × Point),
    p ∈ (drawing.routes.getD e.val []).consecutivePairs → Orthogonal.length p.1 p.2 = 1
  room : ∀ e : Fin G.edges.length, 6 ≤ (drawing.routes.getD e.val []).length
  loneSide : ∀ v : Declared G, ∃ side, ∃! e : Fin G.edges.length,
    G.edgeEndpoint e.val side = v.val

namespace SplitFrame

variable {G : Graph}

private def path (f : SplitFrame G) (e : Fin G.edges.length) : Route :=
  sourceRoute G f.drawing e.val

private theorem length_path (f : SplitFrame G) (e : Fin G.edges.length) : 6 ≤ (f.path e).length :=
  length_sourceRoute _ _ _ ▸ f.room e

private theorem path_nodup (f : SplitFrame G) (e : Fin G.edges.length) : (f.path e).Nodup :=
  (sourceRoute_regular f.planar e.isLt).2.1

private theorem path_unit (f : SplitFrame G) (e : Fin G.edges.length)
    {p : Point × Point} (hp : p ∈ (f.path e).consecutivePairs) :
    Orthogonal.length p.1 p.2 = 1 := by
  unfold path sourceRoute at hp
  split at hp
  · exact f.unit e p hp
  · simp only [consecutivePairs_reverse, List.mem_map, List.mem_reverse] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have h : Orthogonal.length q.2 q.1 = Orthogonal.length q.1 q.2 := by
      simpa [wireLength, List.consecutivePairs] using wireLength_reverse [q.1, q.2]
    exact h.trans (f.unit e q hq)

private def vertexAt (f : SplitFrame G) (e : Fin G.edges.length) (side : Bool) : Declared G :=
  ⟨G.edgeEndpoint e.val side, G.edgeEndpoint_mem f.planar.endpointsDeclared e.isLt side⟩

private noncomputable def chosenSide (f : SplitFrame G) (v : Declared G) : Bool :=
  Classical.choose (f.loneSide v)

private noncomputable def chosenEdge (f : SplitFrame G) (v : Declared G) : Fin G.edges.length :=
  Classical.choose (Classical.choose_spec (f.loneSide v))

private theorem chosenEdge_spec (f : SplitFrame G) (v : Declared G) :
    G.edgeEndpoint (f.chosenEdge v).val (f.chosenSide v) = v.val ∧
      ∀ e : Fin G.edges.length,
        G.edgeEndpoint e.val (f.chosenSide v) = v.val → e = f.chosenEdge v :=
  Classical.choose_spec (Classical.choose_spec (f.loneSide v))

private theorem vertexAt_chosen (f : SplitFrame G) (v : Declared G) :
    f.vertexAt (f.chosenEdge v) (f.chosenSide v) = v :=
  Subtype.ext (f.chosenEdge_spec v).1

private theorem chosenEdge_of_side (f : SplitFrame G) (e : Fin G.edges.length) (side : Bool)
    (h : f.chosenSide (f.vertexAt e side) = side) :
    f.chosenEdge (f.vertexAt e side) = e := by
  apply Eq.symm
  apply (f.chosenEdge_spec (f.vertexAt e side)).2 e
  rw [h]
  rfl

private def farIndex (f : SplitFrame G) (e : Fin G.edges.length) : ℕ := (f.path e).length - 1

private theorem farIndex_bound (f : SplitFrame G) (e : Fin G.edges.length) :
    f.farIndex e < (f.path e).length := by
  have := f.length_path e
  unfold farIndex
  omega

private theorem farIndex_ge (f : SplitFrame G) (e : Fin G.edges.length) : 5 ≤ f.farIndex e := by
  have := f.length_path e
  unfold farIndex
  omega

private theorem path_end (f : SplitFrame G) (e : Fin G.edges.length) (side : Bool) :
    (f.path e).getD (if side then 0 else f.farIndex e) (0, 0) =
      G.drawingPosition f.drawing (f.vertexAt e side).val := by
  obtain ⟨hs, hf⟩ := sourceRoute_endpoints f.planar e.isLt
  cases side
  · have h : (f.path e)[f.farIndex e]? =
        some (G.drawingPosition f.drawing (f.vertexAt e false).val) := by
      rw [List.getLast?_eq_getElem?] at hf
      exact hf
    change ((f.path e)[f.farIndex e]?).getD (0, 0) = _
    rw [h, Option.getD_some]
  · have h : (f.path e).head? =
        some (G.drawingPosition f.drawing (f.vertexAt e true).val) := hs
    change ((f.path e)[0]?).getD (0, 0) = _
    rw [← List.head?_eq_getElem?, h, Option.getD_some]

/-- Both kinds of chosen incidence visit the split vertices in decreasing part order. -/
private noncomputable def positionIndex (f : SplitFrame G) (v : Declared G) (part : ℕ) : ℕ :=
  if f.chosenSide v then 2 - part else f.farIndex (f.chosenEdge v) - part

private noncomputable def point (f : SplitFrame G) (v : Declared G) (part : ℕ) : Point :=
  (f.path (f.chosenEdge v)).getD (f.positionIndex v part) (0, 0)

private theorem point_center (f : SplitFrame G) (v : Declared G) :
    f.point v (if f.chosenSide v then 2 else 0) = G.drawingPosition f.drawing v.val := by
  have h := f.path_end (f.chosenEdge v) (f.chosenSide v)
  rw [f.vertexAt_chosen v] at h
  cases hv : f.chosenSide v <;> simpa [point, positionIndex, hv] using h

private noncomputable def gadgetSlice (f : SplitFrame G) (v : Declared G) (part : Bool) :
    Slice (f.path (f.chosenEdge v)) where
  first := f.positionIndex v (part.toNat + 1)
  last := f.positionIndex v part.toNat
  nontrivial := by
    have := f.farIndex_ge (f.chosenEdge v)
    cases part <;> unfold positionIndex <;> split <;> simp only [Bool.toNat_false,
      Bool.toNat_true] <;> omega
  inBounds := by
    have := f.farIndex_bound (f.chosenEdge v)
    have := f.length_path (f.chosenEdge v)
    unfold positionIndex
    split <;> omega

private noncomputable def clipDepth (f : SplitFrame G) (e : Fin G.edges.length) (side : Bool) : ℕ :=
  if f.chosenSide (f.vertexAt e side) = side then 2 else 0

private noncomputable def arcSlice (f : SplitFrame G) (e : Fin G.edges.length) :
    Slice (f.path e) where
  first := f.clipDepth e true
  last := f.farIndex e - f.clipDepth e false
  nontrivial := by
    have := f.farIndex_ge e
    unfold clipDepth
    split <;> split <;> omega
  inBounds := by
    have := f.farIndex_bound e
    omega

private theorem arcPoint (f : SplitFrame G) (e : Fin G.edges.length) (side : Bool) :
    (f.path e).getD (if side then (f.arcSlice e).first else (f.arcSlice e).last) (0, 0) =
      f.point (f.vertexAt e side) (if side then 0 else 2) := by
  by_cases h : f.chosenSide (f.vertexAt e side) = side
  · have he := f.chosenEdge_of_side e side h
    cases side <;> simp [arcSlice, clipDepth, point, positionIndex, h, he]
  · have he : f.chosenSide (f.vertexAt e side) = !side := by cases side <;> simpa using h
    have hc := f.point_center (f.vertexAt e side)
    have hEnd := f.path_end e side
    cases side
    · have hc' : f.point (f.vertexAt e false) 2 =
          G.drawingPosition f.drawing (f.vertexAt e false).val := by simpa [he] using hc
      simpa [arcSlice, clipDepth, h] using hEnd.trans hc'.symm
    · have hc' : f.point (f.vertexAt e true) 0 =
          G.drawingPosition f.drawing (f.vertexAt e true).val := by simpa [he] using hc
      simpa [arcSlice, clipDepth, h] using hEnd.trans hc'.symm

private theorem path_support (f : SplitFrame G) (e : Fin G.edges.length) :
    support (f.path e) = support (f.drawing.routes.getD e.val []) :=
  support_sourceRoute _ _ _

private theorem pointAt_mem (f : SplitFrame G) (e : Fin G.edges.length)
    {j : ℕ} (hj : j < (f.path e).length) :
    (f.path e).getD j (0, 0) ∈ f.path e := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

private theorem pointAt_support (f : SplitFrame G) (e : Fin G.edges.length)
    {j : ℕ} (hj : j < (f.path e).length) :
    realPoint ((f.path e).getD j (0, 0)) ∈ support (f.drawing.routes.getD e.val []) := by
  rw [← f.path_support e]
  exact Or.inl ⟨_, f.pointAt_mem e hj, rfl⟩

private theorem path_point_eq (f : SplitFrame G) (e : Fin G.edges.length)
    {i j : ℕ} (hi : i ≤ f.farIndex e) (hj : j ≤ f.farIndex e)
    (h : (f.path e).getD i (0, 0) = (f.path e).getD j (0, 0)) : i = j :=
  Slice.eq_of_getD_eq (f.path_nodup e) (hi.trans_lt (f.farIndex_bound e))
    (hj.trans_lt (f.farIndex_bound e)) h

private theorem path_center (f : SplitFrame G) (e : Fin G.edges.length)
    {i : ℕ} (hi : i ≤ f.farIndex e) (v : Declared G)
    (h : (f.path e).getD i (0, 0) = G.drawingPosition f.drawing v.val) :
    (v = f.vertexAt e true ∧ i = 0) ∨ (v = f.vertexAt e false ∧ i = f.farIndex e) := by
  have hm := f.pointAt_support e (hi.trans_lt (f.farIndex_bound e))
  rw [h] at hm
  have hv := f.planar.avoidsVertices e.val e.isLt v.val v.property hm
  have atFirst : (f.vertexAt e false).val = G.edges[e.val].1 := by
    simp only [vertexAt, edgeEndpoint, Bool.false_eq_true, ite_false,
      List.getD_eq_getElem _ _ e.isLt]
  have atSecond : (f.vertexAt e true).val = G.edges[e.val].2 := by
    simp only [vertexAt, edgeEndpoint, ite_true, List.getD_eq_getElem _ _ e.isLt]
  rcases hv with hv | hv
  · have hv' : v = f.vertexAt e false := Subtype.ext (hv.trans atFirst.symm)
    subst v
    exact Or.inr ⟨rfl, f.path_point_eq e hi le_rfl (h.trans (f.path_end e false).symm)⟩
  · have hv' : v = f.vertexAt e true := Subtype.ext (hv.trans atSecond.symm)
    subst v
    exact Or.inl ⟨rfl, f.path_point_eq e hi (Nat.zero_le _) (h.trans (f.path_end e true).symm)⟩

private theorem interior_owner (f : SplitFrame G) (e e' : Fin G.edges.length)
    {i j : ℕ} (hi : 0 < i) (hie : i < f.farIndex e) (hj : j ≤ f.farIndex e')
    (he : (f.path e).getD i (0, 0) = (f.path e').getD j (0, 0)) : e = e' ∧ i = j := by
  by_cases hne : e = e'
  · subst e'
    exact ⟨rfl, f.path_point_eq e hie.le hj he⟩
  · have hp := f.pointAt_support e (hie.le.trans_lt (f.farIndex_bound e))
    have hq := f.pointAt_support e' (hj.trans_lt (f.farIndex_bound e'))
    rw [← he] at hq
    obtain ⟨v, hv, _, _, h⟩ := f.planar.contacts e.val e.isLt e'.val e'.isLt
      (fun h => hne (Fin.ext h)) _ hp hq
    rcases f.path_center e hie.le ⟨v, hv⟩ (realPoint_injective h) with ⟨_, h⟩ | ⟨_, h⟩ <;>
      omega

private theorem positionIndex_le (f : SplitFrame G) (v : Declared G) {part : ℕ}
    (hpart : part ≤ 2) : f.positionIndex v part ≤ f.farIndex (f.chosenEdge v) := by
  have := f.farIndex_ge (f.chosenEdge v)
  unfold positionIndex
  split <;> omega

private theorem positionIndex_interior (f : SplitFrame G) (v : Declared G) {part : ℕ}
    (hpart : part ≤ 2) (hc : part ≠ (if f.chosenSide v then 2 else 0)) :
    0 < f.positionIndex v part ∧ f.positionIndex v part < f.farIndex (f.chosenEdge v) := by
  have := f.farIndex_ge (f.chosenEdge v)
  unfold positionIndex
  split_ifs at hc ⊢ <;> omega

private theorem point_on_path (f : SplitFrame G) (e : Fin G.edges.length)
    (v : Declared G) {part i : ℕ} (hpart : part ≤ 2) (hi : i ≤ f.farIndex e)
    (he : (f.path e).getD i (0, 0) = f.point v part) :
    ∃ side : Bool, v = f.vertexAt e side ∧ (if side then i ≤ 2 else f.farIndex e - 2 ≤ i) ∧
      ((part = (if f.chosenSide v then 2 else 0) ∧ i = if side then 0 else f.farIndex e) ∨
        (f.chosenSide v = side ∧ f.chosenEdge v = e ∧ i = f.positionIndex v part)) := by
  by_cases hc : part = if f.chosenSide v then 2 else 0
  · have he' := he.trans (hc ▸ f.point_center v)
    rcases f.path_center e hi v he' with ⟨hv, rfl⟩ | ⟨hv, rfl⟩
    · exact ⟨true, hv, Nat.zero_le 2, Or.inl ⟨hc, rfl⟩⟩
    · exact ⟨false, hv, Nat.sub_le .., Or.inl ⟨hc, rfl⟩⟩
  · obtain ⟨hlo, hhi⟩ := f.positionIndex_interior v hpart hc
    obtain ⟨hOwner, hIndex⟩ := f.interior_owner (f.chosenEdge v) e hlo hhi hi he.symm
    refine ⟨f.chosenSide v, ?_, ?_, Or.inr ⟨rfl, hOwner, hIndex.symm⟩⟩
    · rw [← hOwner, f.vertexAt_chosen v]
    · rw [← hOwner, ← hIndex]
      unfold positionIndex
      split <;> omega

end SplitFrame

private structure SplitPoint (G : Graph) where
  vertex : Declared G
  part : Fin 3

private inductive SplitArc (G : Graph)
  | gadget (v : Declared G) (part : Bool)
  | original (e : Fin G.edges.length)

namespace SplitArc

variable {G : Graph}

private noncomputable def owner (f : SplitFrame G) : SplitArc G → Fin G.edges.length
  | .gadget v _ => f.chosenEdge v
  | .original e => e

private noncomputable def span (f : SplitFrame G) (a : SplitArc G) : Slice (f.path (a.owner f)) :=
  match a with
  | .gadget v part => f.gadgetSlice v part
  | .original e => f.arcSlice e

private def endpoint (f : SplitFrame G) : SplitArc G → Bool → SplitPoint G
  | .gadget v part, b => ⟨v, ⟨part.toNat + b.toNat, by decide +revert⟩⟩
  | .original e, b => ⟨f.vertexAt e b, if b then 0 else 2⟩

private theorem path_end (f : SplitFrame G) (a : SplitArc G) (b : Bool) :
    (f.path (a.owner f)).getD (if b then (a.span f).first else (a.span f).last) (0, 0) =
      f.point (a.endpoint f b).vertex (a.endpoint f b).part.val := by
  rcases a with ⟨v, part⟩ | e
  · cases b <;> rfl
  · cases b <;> exact f.arcPoint e _

private theorem ordered (f : SplitFrame G) {a b : SplitArc G}
    (hne : a ≠ b) (hown : a.owner f = b.owner f) :
    (a.span f).last ≤ (b.span f).first ∨ (b.span f).last ≤ (a.span f).first := by
  rcases a with ⟨v, p⟩ | e <;> rcases b with ⟨w, q⟩ | e'
  · change f.chosenEdge v = f.chosenEdge w at hown
    have hFar := f.farIndex_ge (f.chosenEdge v)
    have hFar' := f.farIndex_ge (f.chosenEdge w)
    cases hs : f.chosenSide v <;> cases ht : f.chosenSide w
    · have he : v = w := by
        rw [← f.vertexAt_chosen v, ← f.vertexAt_chosen w, hown, hs, ht]
      subst w
      have hpq : p ≠ q := fun h => hne (congrArg (SplitArc.gadget v) h)
      cases p <;> cases q <;> simp [span, SplitFrame.gadgetSlice, SplitFrame.positionIndex, hs]
        at hpq ⊢
    · cases p <;> cases q <;>
        simp [span, SplitFrame.gadgetSlice, SplitFrame.positionIndex, hs, ht] <;> omega
    · cases p <;> cases q <;>
        simp [span, SplitFrame.gadgetSlice, SplitFrame.positionIndex, hs, ht] <;> omega
    · have he : v = w := by
        rw [← f.vertexAt_chosen v, ← f.vertexAt_chosen w, hown, hs, ht]
      subst w
      have hpq : p ≠ q := fun h => hne (congrArg (SplitArc.gadget v) h)
      cases p <;> cases q <;> simp [span, SplitFrame.gadgetSlice, SplitFrame.positionIndex, hs]
        at hpq ⊢
  · change f.chosenEdge v = e' at hown
    subst e'
    have hFar := f.farIndex_ge (f.chosenEdge v)
    have hV := f.vertexAt_chosen v
    cases hs : f.chosenSide v <;> rw [hs] at hV
    · exact Or.inr (by
        cases p <;> simp [span, SplitFrame.gadgetSlice, SplitFrame.arcSlice,
          SplitFrame.positionIndex, SplitFrame.clipDepth, hs, hV]; omega)
    · exact Or.inl (by
        simp [span, SplitFrame.gadgetSlice, SplitFrame.arcSlice, SplitFrame.positionIndex,
          SplitFrame.clipDepth, hs, hV])
  · change e = f.chosenEdge w at hown
    subst e
    have hFar := f.farIndex_ge (f.chosenEdge w)
    have hV := f.vertexAt_chosen w
    cases hs : f.chosenSide w <;> rw [hs] at hV
    · exact Or.inl (by
        cases q <;> simp [span, SplitFrame.gadgetSlice, SplitFrame.arcSlice,
          SplitFrame.positionIndex, SplitFrame.clipDepth, hs, hV]; omega)
    · exact Or.inr (by
        simp [span, SplitFrame.gadgetSlice, SplitFrame.arcSlice, SplitFrame.positionIndex,
          SplitFrame.clipDepth, hs, hV])
  · exact (hne (congrArg SplitArc.original hown)).elim

private theorem point_on_arc (f : SplitFrame G) (e : Fin G.edges.length) (u : SplitPoint G)
    {i : ℕ} (hlo : (f.arcSlice e).first ≤ i) (hhi : i ≤ (f.arcSlice e).last)
    (h : (f.path e).getD i (0, 0) = f.point u.vertex u.part.val) :
    ∃ side, u = (SplitArc.original e).endpoint f side := by
  rcases u with ⟨v, part⟩
  have hp : part.val ≤ 2 := by have := part.isLt; omega
  change (f.path e).getD i (0, 0) = f.point v part.val at h
  have hb : i ≤ f.farIndex e := hhi.trans (Nat.sub_le ..)
  obtain ⟨side, rfl, _, hcase⟩ := f.point_on_path e v hp hb h
  have hpart : part.val = if side then 0 else 2 := by
    rcases hcase with ⟨hc, rfl⟩ | ⟨hs, hOwner, hIndex⟩
    · cases side
      · by_cases hside : f.chosenSide (f.vertexAt e false) = false
        · have := f.farIndex_ge e
          simp [SplitFrame.arcSlice, SplitFrame.clipDepth, hside] at hhi
          omega
        · have ht : f.chosenSide (f.vertexAt e false) = true := by simpa using hside
          simpa [ht] using hc
      · by_cases hside : f.chosenSide (f.vertexAt e true) = true
        · simp [SplitFrame.arcSlice, SplitFrame.clipDepth, hside] at hlo
        · have hf : f.chosenSide (f.vertexAt e true) = false := by simpa using hside
          simpa [hf] using hc
    · have := f.farIndex_ge e
      rw [hIndex] at hlo hhi
      cases side
      · change part.val = 2
        simp [SplitFrame.arcSlice, SplitFrame.clipDepth, SplitFrame.positionIndex, hs, hOwner]
          at hhi
        omega
      · change part.val = 0
        simp [SplitFrame.arcSlice, SplitFrame.clipDepth, SplitFrame.positionIndex, hs] at hlo
        omega
  refine ⟨side, ?_⟩
  cases side
  · have hp' : part = 2 := Fin.ext hpart
    simp [endpoint, hp']
  · have hp' : part = 0 := Fin.ext hpart
    simp [endpoint, hp']

private theorem point_on_gadget (f : SplitFrame G) (w : Declared G) (p : Bool) (u : SplitPoint G)
    {i : ℕ} (hlo : (f.gadgetSlice w p).first ≤ i) (hhi : i ≤ (f.gadgetSlice w p).last)
    (h : (f.path (f.chosenEdge w)).getD i (0, 0) = f.point u.vertex u.part.val) :
    ∃ side, u = (SplitArc.gadget w p).endpoint f side := by
  rcases u with ⟨v, part⟩
  let e := f.chosenEdge w
  have hp : part.val ≤ 2 := by have := part.isLt; omega
  have hlast : i ≤ f.farIndex e :=
    hhi.trans (f.positionIndex_le w (by cases p <;> decide))
  change (f.path e).getD i (0, 0) = f.point v part.val at h
  obtain ⟨side, hv, hnear, _⟩ := f.point_on_path e v hp hlast h
  have hw : v = w := by
    have hw := f.vertexAt_chosen w
    have hfar := f.farIndex_ge (f.chosenEdge w)
    by_cases hs : side = f.chosenSide w
    · exact hv.trans (hs ▸ hw)
    · cases hside : f.chosenSide w <;> cases side
      · exact (hs hside.symm).elim
      · cases p <;>
          simp [SplitFrame.gadgetSlice, SplitFrame.positionIndex, hside] at hnear hlo hhi <;>
          omega
      · cases p <;>
          simp [SplitFrame.gadgetSlice, SplitFrame.positionIndex, hside, e] at hnear hlo hhi <;>
          omega
      · exact (hs hside.symm).elim
  rw [hw] at h ⊢
  have hi := f.path_point_eq e hlast (f.positionIndex_le w hp) h
  rw [hi] at hlo hhi
  have hwFar := f.farIndex_ge (f.chosenEdge w)
  have hpart : part.val = p.toNat ∨ part.val = p.toNat + 1 := by
    cases p <;> cases hside : f.chosenSide w <;>
      simp [SplitFrame.gadgetSlice, SplitFrame.positionIndex, hside] at hlo hhi ⊢ <;>
      omega
  rcases hpart with hl | hr
  · refine ⟨false, ?_⟩
    have hpart : part = (endpoint f (.gadget w p) false).part :=
      Fin.ext (by simpa [endpoint] using hl)
    cases hpart
    rfl
  · refine ⟨true, ?_⟩
    have hpart : part = (endpoint f (.gadget w p) true).part :=
      Fin.ext (by simpa [endpoint] using hr)
    cases hpart
    rfl

private theorem vertex_contact (f : SplitFrame G) (a : SplitArc G) (u : SplitPoint G)
    (h : realPoint (f.point u.vertex u.part.val) ∈ support (a.span f).points) :
    ∃ side, u = a.endpoint f side := by
  have hu := (mem_iff_realPoint_mem_support
    (fun _ he => f.path_unit (a.owner f) ((a.span f).pairs_subset he)) _).mpr h
  obtain ⟨i, hlo, hhi, hp⟩ := (a.span f).mem_iff.mp hu
  cases a
  · exact point_on_gadget f _ _ u hlo hhi hp
  · exact point_on_arc f _ u hlo hhi hp

private theorem common_vertex (f : SplitFrame G) (a b : SplitArc G) (hne : a ≠ b)
    {p : ℝ × ℝ} (hp : p ∈ support (a.span f).points) (hq : p ∈ support (b.span f).points) :
    ∃ u : SplitPoint G, (∃ side, u = a.endpoint f side) ∧ (∃ side, u = b.endpoint f side) ∧
      p = realPoint (f.point u.vertex u.part.val) := by
  suffices h : ∃ u : SplitPoint G, p = realPoint (f.point u.vertex u.part.val) by
    obtain ⟨u, rfl⟩ := h
    exact ⟨u, a.vertex_contact f u hp, b.vertex_contact f u hq, rfl⟩
  by_cases hown : a.owner f = b.owner f
  · have meet {r r' : Route} (s : Slice r) (t : Slice r') (he : r = r')
        (hn : r.Nodup) (hu : ∀ e ∈ r.consecutivePairs, Orthogonal.length e.1 e.2 = 1)
        (hs : p ∈ support s.points) (ht : p ∈ support t.points) :
        (s.last ≤ t.first → p = realPoint (r.getD s.last (0, 0))) := by
      subst r'
      exact fun h => (s.contact t h hn hu hs ht).2
    rcases ordered f hne hown with hab | hba
    · have he := meet (a.span f) (b.span f) (congrArg f.path hown)
        (f.path_nodup (a.owner f)) (fun _ => f.path_unit (a.owner f)) hp hq hab
      exact ⟨a.endpoint f false, he.trans (congrArg realPoint (a.path_end f false))⟩
    · have he := meet (b.span f) (a.span f) (congrArg f.path hown.symm)
        (f.path_nodup (b.owner f)) (fun _ => f.path_unit (b.owner f)) hq hp hba
      exact ⟨b.endpoint f false, he.trans (congrArg realPoint (b.path_end f false))⟩
  · have hp' := f.path_support (a.owner f) ▸ (a.span f).support_subset hp
    have hq' := f.path_support (b.owner f) ▸ (b.span f).support_subset hq
    obtain ⟨v, hv, _, _, he⟩ := f.planar.contacts _ (a.owner f).isLt _ (b.owner f).isLt
      (fun h => hown (Fin.ext h)) p hp' hq'
    let u : Declared G := ⟨v, hv⟩
    let part : Fin 3 := if f.chosenSide u then 2 else 0
    refine ⟨⟨u, part⟩, he.trans (congrArg realPoint ?_)⟩
    change G.drawingPosition f.drawing u.val = f.point u part.val
    rw [← f.point_center u]
    unfold part
    split <;> rfl

private theorem endpoint_ne (f : SplitFrame G) (a : SplitArc G) :
    a.endpoint f false ≠ a.endpoint f true := by
  intro h
  have hpart := congrArg (fun u : SplitPoint G => u.part.val) h
  cases a <;> simp [endpoint] at hpart

private theorem head_points (f : SplitFrame G) (a : SplitArc G) :
    (a.span f).points.head? =
      some (f.point (a.endpoint f true).vertex (a.endpoint f true).part.val) :=
  (a.span f).head?_eq.trans (congrArg some (a.path_end f true))

private theorem last_points (f : SplitFrame G) (a : SplitArc G) :
    (a.span f).points.getLast? =
      some (f.point (a.endpoint f false).vertex (a.endpoint f false).part.val) :=
  (a.span f).getLast?_eq.trans (congrArg some (a.path_end f false))

private theorem point_injective (f : SplitFrame G) :
    Function.Injective (fun u : SplitPoint G => f.point u.vertex u.part.val) := by
  rintro ⟨u, p⟩ ⟨v, q⟩ h
  change f.point u p.val = f.point v q.val at h
  have hasGadget : ∃ b c, (SplitArc.gadget v b).endpoint f c = (⟨v, q⟩ : SplitPoint G) := by
    have hq : q = 0 ∨ q = 1 ∨ q = 2 := by
      have hval : q.val = 0 ∨ q.val = 1 ∨ q.val = 2 := by have := q.isLt; omega
      rcases hval with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hq with rfl | rfl | rfl
    · exact ⟨false, false, rfl⟩
    · exact ⟨false, true, rfl⟩
    · exact ⟨true, true, rfl⟩
  obtain ⟨b, c, hc⟩ := hasGadget
  let a : SplitArc G := .gadget v b
  have he : f.point u p.val ∈ (a.span f).points := by
    rw [h]
    cases c
    · exact List.mem_of_getLast? (by simpa only [a, hc] using a.last_points f)
    · exact List.mem_of_head? (by simpa only [a, hc] using a.head_points f)
  obtain ⟨_, hv⟩ := a.vertex_contact f ⟨u, p⟩ (Or.inl ⟨_, he, rfl⟩)
  have huv : u = v := congrArg SplitPoint.vertex hv
  subst u
  have hidx := f.path_point_eq (f.chosenEdge v)
    (f.positionIndex_le v (by have := p.isLt; omega))
    (f.positionIndex_le v (by have := q.isLt; omega)) h
  have hpq : p = q := by
    apply Fin.ext
    have := p.isLt
    have := q.isLt
    have := f.farIndex_ge (f.chosenEdge v)
    unfold SplitFrame.positionIndex at hidx
    split at hidx <;> omega
  subst q
  rfl

end SplitArc


private def splitPoints (G : Graph) : List (SplitPoint G) :=
  G.vertices.attach.flatMap fun v => [⟨v, 0⟩, ⟨v, 1⟩, ⟨v, 2⟩]

private def splitArcs (G : Graph) : List (SplitArc G) :=
  (G.vertices.attach.flatMap fun v => [.gadget v false, .gadget v true]) ++
    (List.finRange G.edges.length).map .original

private def splitLabel {G : Graph} (p : SplitPoint G) : ℕ :=
  G.splitVertex p.vertex.val p.part.val

private theorem splitLabel_injective (G : Graph) :
    Function.Injective (splitLabel (G := G)) := by
  rintro ⟨v, p⟩ ⟨w, q⟩ h
  obtain ⟨hv, hp⟩ := (splitVertex_eq_splitVertex_iff_of_mem w.property).1 h
  obtain rfl : v = w := Subtype.ext hv
  obtain rfl : p = q := Fin.ext hp
  rfl

private theorem map_splitPoints (G : Graph) :
    (splitPoints G).map splitLabel = G.split.vertices := by
  calc
    _ = (G.vertices.attach.map Subtype.val).flatMap
        (fun v => [G.splitVertex v 0, G.splitVertex v 1, G.splitVertex v 2]) := by
      simp only [splitPoints, List.map_flatMap, List.flatMap_map,
        List.map_cons, List.map_nil, splitLabel, Fin.val_zero, Fin.val_one]
      rfl
    _ = _ := by rw [List.attach_map_subtype_val]; rfl

private def arcLabels {G : Graph} (f : SplitFrame G) (a : SplitArc G) : ℕ × ℕ :=
  (splitLabel (a.endpoint f false), splitLabel (a.endpoint f true))

private theorem map_splitArcs {G : Graph} (f : SplitFrame G) :
    (splitArcs G).map (arcLabels f) = G.split.edges := by
  simp only [splitArcs, List.map_append, List.map_flatMap, List.map_map]
  congr 1
  · calc
      _ = (G.vertices.attach.map Subtype.val).flatMap
          (fun v => [(G.splitVertex v 0, G.splitVertex v 1),
            (G.splitVertex v 1, G.splitVertex v 2)]) := by
        rw [List.flatMap_map]
        rfl
      _ = _ := by rw [List.attach_map_subtype_val]
  · conv_rhs => rw [← List.map_get_finRange (l := G.edges), List.map_map]
    apply List.map_congr_left
    intro e _
    simp [arcLabels, splitLabel, SplitArc.endpoint, SplitFrame.vertexAt, edgeEndpoint]

private theorem splitPoints_nodup {G : Graph} (h : G.vertices.Nodup) : (splitPoints G).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun v _ => ?_, h.attach.imp (fun {v w} hvw a ha b hb => ?_)⟩
  · change ([⟨v, 0⟩, ⟨v, 1⟩, ⟨v, 2⟩] : List (SplitPoint G)).Nodup
    simp [SplitPoint.mk.injEq]
  · have hv : a.vertex = v := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> rfl
    have hw : b.vertex = w := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> rfl
    exact fun he => hvw (hv.symm.trans ((congrArg SplitPoint.vertex he).trans hw))

private theorem splitArcs_nodup {G : Graph} (h : G.vertices.Nodup) : (splitArcs G).Nodup := by
  unfold splitArcs
  apply List.nodup_append.mpr
  refine ⟨?_, (List.nodup_finRange _).map (fun _ _ h => SplitArc.original.inj h), ?_⟩
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun v _ => by simp, h.attach.imp (fun {v w} hvw a ha b hb => ?_)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      intro h <;> exact hvw (SplitArc.gadget.inj h).1
  · intro a ha b hb h
    obtain ⟨v, _, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb
    subst a
    simp at ha

private theorem mem_splitPoints {G : Graph} (p : SplitPoint G) : p ∈ splitPoints G := by
  obtain ⟨v, part⟩ := p
  have hpart : part.val = 0 ∨ part.val = 1 ∨ part.val = 2 := by have := part.isLt; omega
  refine List.mem_flatMap.mpr ⟨v, List.mem_attach _ _, ?_⟩
  rcases hpart with h | h | h
  · have hp : part = 0 := Fin.ext h
    simp [hp]
  · have hp : part = 1 := Fin.ext h
    simp [hp]
  · have hp : part = 2 := Fin.ext h
    simp [hp]

private noncomputable def splitDrawing {G : Graph} (f : SplitFrame G) : OrthogonalDrawing :=
  ⟨(splitPoints G).map fun u => f.point u.vertex u.part.val,
    (splitArcs G).map fun a => (a.span f).points⟩

private theorem splitDrawing_position {G : Graph} (f : SplitFrame G) (u : SplitPoint G) :
    G.split.drawingPosition (splitDrawing f) (splitLabel u) = f.point u.vertex u.part.val := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem (mem_splitPoints u)
  have hn := (splitPoints_nodup f.planar.labelsNodup).map (fun _ _ h => splitLabel_injective G h)
  let labels := (splitPoints G).map splitLabel
  have hli : i < labels.length := by simpa [labels] using hi
  have hlabel : labels[i] = splitLabel u := by simp [labels, he]
  have idx : labels.idxOf (splitLabel u) = i := by
    rw [← hlabel]
    exact hn.idxOf_getElem i hli
  unfold drawingPosition
  rw [← map_splitPoints G]
  change ((splitDrawing f).positions).getD (labels.idxOf (splitLabel u)) (0, 0) = _
  rw [idx, List.getD_eq_getElem _ _ (by simpa [splitDrawing] using hi)]
  simp [splitDrawing, he]

private theorem splitDrawing_planar {G : Graph} (f : SplitFrame G) :
    G.split.IsPlanarOrthogonalDrawing (splitDrawing f) := by
  have labelCount : (splitPoints G).length = G.split.vertices.length := by
    rw [← map_splitPoints G, List.length_map]
  have arcCount : (splitArcs G).length = G.split.edges.length := by
    rw [← map_splitArcs f, List.length_map]
  have vertices := splitPoints_nodup f.planar.labelsNodup
  have arcs := splitArcs_nodup f.planar.labelsNodup
  let a (i : ℕ) (hi : i < G.split.edges.length) := (splitArcs G)[i]'(arcCount ▸ hi)
  have readLabel (i : ℕ) (hi : i < G.split.edges.length) :
      G.split.edges[i] = arcLabels f (a i hi) := by
    have h := congrArg (fun l : List (ℕ × ℕ) => l[i]?) (map_splitArcs f)
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (arcCount ▸ hi),
      List.getElem?_map, Option.map_some, Option.some.injEq] at h
    exact h.symm
  have readRoute (i : ℕ) (hi : i < G.split.edges.length) :
      (splitDrawing f).routes.getD i [] = ((a i hi).span f).points := by
    rw [List.getD_eq_getElem _ _ (by simpa [splitDrawing, arcCount] using hi)]
    simp only [splitDrawing, List.getElem_map, a]
  have declared (u : SplitPoint G) : splitLabel u ∈ G.split.vertices := by
    rw [← map_splitPoints G]
    exact List.mem_map_of_mem (mem_splitPoints u)
  have edgeMem {e : ℕ × ℕ} (he : e ∈ G.split.edges) :
      ∃ ar : SplitArc G, arcLabels f ar = e := by
    rw [← map_splitArcs f] at he
    obtain ⟨ar, _, h⟩ := List.mem_map.mp he
    exact ⟨ar, h⟩
  refine ⟨by simpa [splitDrawing] using labelCount, by simpa [splitDrawing] using arcCount,
    map_splitPoints G ▸ vertices.map (fun _ _ h => splitLabel_injective G h),
    vertices.map (fun _ _ h => SplitArc.point_injective f h), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨ar, rfl⟩ := edgeMem he
    exact ⟨declared _, declared _⟩
  · intro e he
    obtain ⟨ar, rfl⟩ := edgeMem he
    exact fun h => (ar.endpoint_ne f) (splitLabel_injective G h)
  · intro i hi
    dsimp only
    rw [readLabel i hi, readRoute i hi]
    exact Or.inr ⟨(a i hi).head_points f |>.trans (congrArg some (splitDrawing_position f _).symm),
      (a i hi).last_points f |>.trans (congrArg some (splitDrawing_position f _).symm)⟩
  · intro i hi p hp
    rw [readRoute i hi] at hp
    exact axisAligned_of_length_eq_one
      (f.path_unit ((a i hi).owner f) (((a i hi).span f).pairs_subset hp))
  · intro i hi
    rw [readRoute i hi]
    exact ((a i hi).span f).isSimple (f.path_nodup _) (fun _ => f.path_unit _)
  · intro i hi v hv hp
    rw [← map_splitPoints G] at hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    rw [splitDrawing_position f u, readRoute i hi] at hp
    obtain ⟨b, rfl⟩ := (a i hi).vertex_contact f u hp
    rw [readLabel i hi]
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro i hi j hj hne p hp hq
    rw [readRoute i hi] at hp
    rw [readRoute j hj] at hq
    have hab : a i hi ≠ a j hj := fun h => hne (arcs.getElem_inj_iff.mp h)
    obtain ⟨u, ⟨b, hb⟩, ⟨c, hc⟩, he⟩ := (a i hi).common_vertex f (a j hj) hab hp hq
    rw [readLabel i hi, readLabel j hj]
    refine ⟨splitLabel u, declared u, ?_, ?_, he.trans (congrArg realPoint
      (splitDrawing_position f u).symm)⟩
    · cases b
      · exact Or.inl (congrArg splitLabel hb)
      · exact Or.inr (congrArg splitLabel hb)
    · cases c
      · exact Or.inl (congrArg splitLabel hc)
      · exact Or.inr (congrArg splitLabel hc)

private theorem splitDrawing_fits {G : Graph} (f : SplitFrame G) {w h : ℕ}
    (hf : drawingFits f.drawing w h) : drawingFits (splitDrawing f) w h := by
  have pathBounds (e : Fin G.edges.length) {p : Point} (hp : p ∈ f.path e) :
      0 ≤ p.1 ∧ p.1 ≤ w ∧ 0 ≤ p.2 ∧ p.2 ≤ h := by
    have hidx : e.val < f.drawing.routes.length := by
      rw [f.planar.edgeCount]
      exact e.isLt
    have hroute : f.drawing.routes.getD e.val [] ∈ f.drawing.routes := by
      rw [List.getD_eq_getElem _ _ hidx]
      exact List.getElem_mem hidx
    unfold SplitFrame.path sourceRoute at hp
    split at hp
    · exact hf.2 _ hroute p hp
    · exact hf.2 _ hroute p (List.mem_reverse.mp hp)
  constructor
  · intro p hp
    change p ∈ (splitPoints G).map _ at hp
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hp
    exact pathBounds _ (f.pointAt_mem _ ((f.positionIndex_le u.vertex
      (by have := u.part.isLt; omega)).trans_lt (f.farIndex_bound _)))
  · intro r hr p hp
    change r ∈ (splitArcs G).map _ at hr
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
    exact pathBounds _ ((a.span f).points_sublist.subset hp)

/-- An orthogonal drawing survives the Hamiltonian vertex split within five times its width
and height when every vertex has a unique incoming or a unique outgoing edge occurrence.
At each vertex put both gadget connectors on that unique incidence, using the two unit
steps nearest the vertex in the dilated drawing. -/
theorem IsPlanarOrthogonalDrawing.exists_split {G : Graph} {d : OrthogonalDrawing}
    (hd : G.IsPlanarOrthogonalDrawing d) {w h : ℕ} (hf : drawingFits d w h)
    (hside : ∀ v ∈ G.vertices,
      G.edges.countP (fun e => e.1 == v) = 1 ∨ G.edges.countP (fun e => e.2 == v) = 1) :
    ∃ D, G.split.IsPlanarOrthogonalDrawing D ∧ drawingFits D (5 * w) (5 * h) := by
  have loneSide (v : Declared G) :
      ∃ b, ∃! e : Fin G.edges.length, G.edgeEndpoint e.val b = v.val := by
    have choose (b : Bool)
        (hc : G.edges.countP (fun e => (if b then e.2 else e.1) == v.val) = 1) :
        ∃! e : Fin G.edges.length, G.edgeEndpoint e.val b = v.val := by
      obtain ⟨e, he, hunique⟩ := List.existsUnique_fin_of_countP_eq_one hc
      have read (i : Fin G.edges.length) :
          ((if b then G.edges[i.val].2 else G.edges[i.val].1) == v.val) = true ↔
            G.edgeEndpoint i.val b = v.val := by
        simp [edgeEndpoint]
      exact ⟨e, (read e).1 he, fun i hi => hunique i ((read i).2 hi)⟩
    rcases hside v.val v.property with h | h
    · exact ⟨false, choose false h⟩
    · exact ⟨true, choose true h⟩
  let f : SplitFrame G :=
    ⟨d.unitRefinement 5, hd.unitRefinement (by decide), fun e _ hp =>
      hd.unitRefinement_unit (by decide : 5 ≠ 0) e.isLt hp,
      fun e => hd.unitRefinement_length 5 e.isLt, loneSide⟩
  exact ⟨splitDrawing f, splitDrawing_planar f, splitDrawing_fits f
    (hd.unitRefinement_fits (by decide : 5 ≠ 0) hf)⟩

-- The lone outgoing and lone incoming incidences may be opposite ends of the same edge.
private example :
    let G : Graph := ⟨[10, 20], [(10, 20)]⟩
    ∃ D, G.split.IsPlanarOrthogonalDrawing D ∧ drawingFits D 5 0 := by
  let G : Graph := ⟨[10, 20], [(10, 20)]⟩
  let d : OrthogonalDrawing := ⟨[(0, 0), (1, 0)], [[(0, 0), (1, 0)]]⟩
  have hG : G.IsPlanarOrthogonalDrawing d := by
    have index (i : ℕ) (hi : i < G.edges.length) : i = 0 := by simp [G] at hi; omega
    have hu : ∀ e ∈ ([(0, 0), (1, 0)] : Route).consecutivePairs,
        Orthogonal.length e.1 e.2 = 1 := by decide +kernel
    refine ⟨rfl, rfl, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      obtain rfl : e = (10, 20) := by simpa [G] using he
      decide +kernel
    · intro e he
      obtain rfl : e = (10, 20) := by simpa [G] using he
      decide +kernel
    · intro i hi
      obtain rfl := index i hi
      exact Or.inl ⟨rfl, rfl⟩
    · intro i hi e he
      obtain rfl := index i hi
      exact axisAligned_of_length_eq_one (hu e he)
    · intro i hi
      obtain rfl := index i hi
      exact isSimple_of_unit_nodup (by decide +kernel) hu
    · intro i hi v hv _
      obtain rfl := index i hi
      simpa [G] using hv
    · intro i hi j hj hne
      exact (hne ((index i hi).trans (index j hj).symm)).elim
  have hfit : drawingFits d 1 0 := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [d, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> decide +kernel
    · intro r hr p hp
      obtain rfl : r = [(0, 0), (1, 0)] := by simpa [d] using hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> decide +kernel
  apply hG.exists_split hfit
  intro v hv
  simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> decide +kernel

end Cslib.Complexity.Graph
