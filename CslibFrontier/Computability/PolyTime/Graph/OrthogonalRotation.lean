/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.RotationCertificate
import CslibFrontier.Computability.Geometry.Orthogonal.PointPolyTime
import CslibFrontier.Computability.PolyTime.Graph.OrthogonalRoutes
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import CslibFrontier.Tactic.PolyTime

/-!
# Native clockwise rotation computation from integer routes

The complete successor table is computed from the actual input graph and drawing in
polynomial time. Internal positions and cardinal ranks are unary; graph names, drawing
coordinates, and final certificate entries have their original binary encodings. The bound
holds on all raw input lists without geometric correctness or encoded-size premises.
-/

public section

namespace Cslib.Complexity.Graph.OrthogonalDrawing

open Cslib.Orthogonal Turing.MultiTapeTM

/-- Framed binary graph followed by its binary-coordinate drawing. -/
abbrev encDrawingInput := encProd encGraph encOrthogonalDrawing

/-- Framed graph/drawing input followed by a unary dart-list position. -/
abbrev encDrawingDart := encProd encDrawingInput encUnary

private theorem dartCount_polyTime :
    ComputableInPolyTime (fun p : Graph × OrthogonalDrawing => 2 * p.1.edges.length)
      encDrawingInput encUnary := by
  polytime [encDrawingInput]

@[local fun_prop]
private theorem endpoint_polyTime {α : Type} {enc : α ↪ List Bool}
    {G : α → Graph} {d : α → ℕ}
    (hG : ComputableInPolyTime G enc encGraph) (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun x => endpoint (G x) (d x)) enc encNat := by
  polytime [endpoint]

private theorem dartOrigin_polyTime :
    ComputableInPolyTime (fun p : (Graph × OrthogonalDrawing) × ℕ =>
      drawingPosition p.1.1 p.1.2 (endpoint p.1.1 p.2)) encDrawingDart encPoint := by
  refine computableInPolyTime_drawingPosition.comp'
    (g := fun p : (Graph × OrthogonalDrawing) × ℕ => (p.1, endpoint p.1.1 p.2)) ?_
  polytime [encDrawingDart, encDrawingInput]

private theorem route_polyTime :
    ComputableInPolyTime (fun p : (Graph × OrthogonalDrawing) × ℕ =>
      (sourceRoute p.1.1 p.1.2 (p.2 / 2)).reverse) encDrawingDart encRoute := by
  have _ := computableInPolyTime_sourceRoute.comp'
    (by polytime [encDrawingDart, encDrawingInput, encSourceIndex] :
      ComputableInPolyTime (fun p : (Graph × OrthogonalDrawing) × ℕ => (p.1, p.2 / 2))
        encDrawingDart encSourceIndex)
  polytime

private theorem exitNeighbor_polyTime :
    ComputableInPolyTime (fun p : (Graph × OrthogonalDrawing) × ℕ =>
      exitNeighbor p.1.1 p.1.2 p.2) encDrawingDart encPoint := by
  have _ := route_polyTime
  exact ComputableInPolyTime.ite_decide (by polytime [encDrawingDart]) (by polytime) (by polytime)

private theorem clockwiseRank_polyTime :
    ComputableInPolyTime (fun p : Point × Point => clockwiseRank p.1 p.2)
      (encProd encPoint encPoint) encUnary := by
  have _ := computableInPolyTime_direction
  polytime [clockwiseRank]

@[local fun_prop]
private theorem dartRank_polyTime {α : Type} {enc : α ↪ List Bool}
    {G : α → Graph} {D : α → OrthogonalDrawing} {d : α → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hD : ComputableInPolyTime D enc encOrthogonalDrawing)
    (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun x => dartRank (G x) (D x) (d x)) enc encUnary :=
  (clockwiseRank_polyTime.comp (dartOrigin_polyTime.prod exitNeighbor_polyTime)).comp'
    ((hG.prod hD).prod hd)

/-- Four scans of the actual dart list compute the candidate word on every raw input.
Coordinate magnitudes and vertex names do not determine any iteration count. -/
theorem computableInPolyTime_clockwiseCandidates :
    ComputableInPolyTime (fun p : (Graph × OrthogonalDrawing) × ℕ =>
      clockwiseCandidates p.1.1 p.1.2 p.2) encDrawingDart (encList encUnary) := by
  have _ := dartCount_polyTime
  simp only [clockwiseCandidates, Bool.decide_and]
  polytime [encDrawingDart, encDrawingInput]

/-- The literal clockwise successor table is native polynomial time under the existing
binary certificate encoding, with no valid-input or drawing-provider hypothesis. -/
theorem computableInPolyTime_rotationCertificate :
    ComputableInPolyTime (fun p : Graph × OrthogonalDrawing => rotationCertificate p.1 p.2)
      encDrawingInput encRotationCertificate := by
  have _ : ComputableInPolyTime (fun p : (Graph × OrthogonalDrawing) × ℕ =>
      clockwiseSuccessor p.1.1 p.1.2 p.2) encDrawingDart encNat := by
    have _ := computableInPolyTime_clockwiseCandidates
    polytime [clockwiseSuccessor, encDrawingDart]
  have _ := dartCount_polyTime
  polytime [rotationCertificate, encDrawingInput]

end Cslib.Complexity.Graph.OrthogonalDrawing
