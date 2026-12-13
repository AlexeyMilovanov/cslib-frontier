/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SAT.ExactOne.Drawing
public import CslibFrontier.Computability.Complexity.Problems.SAT.ExactOne.DrawingFinitePolyTime
public import CslibFrontier.Computability.PolyTime.Graph.OrthogonalRoutes
public import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Encoding
public import CslibFrontier.Logics.Propositional.CNF.ExactOne.PolyTime
public import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Geometry.Orthogonal.PointPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime

/-!
# Native polynomial-time positive incidence drawing compilation

Coordinates and original source labels use binary encodings. Clause, literal, and list indices
use unary counters bounded by the emitted lists. The finite profile and collar choices are fixed
independently of the input; there is no enumeration of the coordinate rectangle.

The certificates use the plain polynomial-time calculus throughout: captured list scans handle
source routes and clause blocks, and finite case analysis selects the fixed local templates.

The input, a source formula with its supplied binary-coordinate drawing, is encoded by
`DrawingFinitePolyTime.encInput`.

## Main results

Native certificates for source route normalization, constant-scale trimming, and the actual
positive drawing compiler.

## References

These are original native certificates for the explicit drawing construction.
-/

public section

namespace Cslib.Complexity.SAT.ExactOne.DrawingNative

open Graph.OrthogonalDrawing

open Cslib.Logic.PL Orthogonal Turing.MultiTapeTM
open DrawingFinitePolyTime (encInput)

private theorem point_scale (k : ℕ) :
    ComputableInPolyTime (fun p : Point => k • p) encPoint encPoint := by
  change ComputableInPolyTime
    (fun p : Point => ((k : ℤ) * p.1, (k : ℤ) * p.2)) _ _
  unfold encPoint
  fun_prop

attribute [local fun_prop] computableInPolyTime_pointAdd point_scale
  computableInPolyTime_direction computableInPolyTime_translate

private theorem route_dilate (k : ℕ) :
    ComputableInPolyTime (dilateRoute k) encRoute encRoute := by
  unfold dilateRoute encRoute
  fun_prop

private theorem point_cut (k radius : ℕ) :
    ComputableInPolyTime (fun p : Point × Point => cutPoint k radius p.1 p.2)
      (encProd encPoint encPoint) encPoint := by
  unfold cutPoint
  fun_prop

attribute [local fun_prop] route_dilate point_cut

private theorem cutStart_eq (k radius : ℕ) (r : Route) :
    cutStart k radius r =
      if r.length < 2 then dilateRoute k r else
        cutPoint k radius (r.getD 0 (0, 0)) (r.getD 1 (0, 0)) ::
          dilateRoute k r.tail := by
  rcases r with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp [cutStart, dilateRoute]

/-- Constant-scale endpoint trimming scans the supplied route and computes two point images. -/
@[fun_prop]
theorem cutStart (k radius : ℕ) :
    ComputableInPolyTime (Orthogonal.cutStart k radius) encRoute encRoute := by
  change ComputableInPolyTime (fun r => Orthogonal.cutStart k radius r) _ _
  simp only [cutStart_eq, encRoute]
  fun_prop

/-- The trimmed exterior of each indexed source edge is polynomial-time. -/
@[fun_prop]
theorem exteriorRoute (k radius : ℕ) :
    ComputableInPolyTime (fun p : (Graph × Graph.OrthogonalDrawing) × ℕ =>
      ExactOne.exteriorRoute k radius p.1.1 p.1.2 p.2) encSourceIndex encRoute :=
  (cutStart k radius).comp computableInPolyTime_sourceRoute

/-- Clause and literal indices of a source occurrence are unary; original labels stay binary. -/
@[fun_prop]
theorem sourceEdgeIndex :
    ComputableInPolyTime (fun p : CNF ℕ × (ℕ × ℕ) =>
      ExactOne.sourceEdgeIndex p.1 p.2.1 p.2.2)
      (encProd encCNF (encProd encUnary encUnary)) encUnary := by
  have := Cslib.Logic.PL.computableInPolyTime_occurrences encNat
  refine ComputableInPolyTime.idxOfWithInput (by polytime) ?_
  exact (by fun_prop : ComputableInPolyTime
    (fun p : CNF ℕ × (ℕ × ℕ) => (p.2.1, p.2.2, (p.1.getD p.2.1 []).getD p.2.2 (0, true)))
    (encProd encCNF (encProd encUnary encUnary))
    (encProd encUnary (encProd encUnary (encProd encNat encBool)))).of_enc_eq fun _ => rfl

private theorem graphDrawing :
    ComputableInPolyTime
      (fun p : CNF ℕ × Graph.OrthogonalDrawing => (SAT.incidenceGraph p.1, p.2))
      encInput (encProd encGraph Graph.encOrthogonalDrawing) := by
  fun_prop

private theorem sourceIndex (j : ℕ) :
    ComputableInPolyTime
      (fun p : (CNF ℕ × Graph.OrthogonalDrawing) × ℕ =>
        ((SAT.incidenceGraph p.1.1, p.1.2), ExactOne.sourceEdgeIndex p.1.1 p.2 j))
      (encProd encInput encUnary) encSourceIndex := by
  fun_prop

/-- Each actual source exit has a native finite cardinal-direction tag. -/
@[fun_prop]
theorem literalSide (j : ℕ) :
    ComputableInPolyTime
      (fun p : (CNF ℕ × Graph.OrthogonalDrawing) × ℕ => ExactOne.literalSide p.1.1 p.1.2 p.2 j)
      (encProd encInput encUnary) (encFinite (Fin 4)) := by
  simpa only [Function.comp_def, ExactOne.literalSide] using
    DrawingFinitePolyTime.computableInPolyTime_directionSide.comp
      (computableInPolyTime_sourceDirection.comp (sourceIndex j))

/-- Complete the present exits to one of the fixed ordered collars in native polynomial time. -/
@[fun_prop]
theorem clausePorts :
    ComputableInPolyTime
      (fun p : (CNF ℕ × Graph.OrthogonalDrawing) × ℕ => ExactOne.clausePorts p.1.1 p.1.2 p.2)
      (encProd encInput encUnary) DrawingFinitePolyTime.encPortAssignment :=
  DrawingFinitePolyTime.computableInPolyTime_clausePorts_of_literalSide literalSide

/-- The lower-left box origin uses the source's actual clause position and a constant dilation. -/
@[fun_prop]
theorem positiveBoxOrigin :
    ComputableInPolyTime
      (fun p : (CNF ℕ × Graph.OrthogonalDrawing) × ℕ =>
        ExactOne.positiveBoxOrigin p.1.1 p.1.2 p.2)
      (encProd encInput encUnary) encPoint := by
  have _ := CNF.computableInPolyTime_distinctVars encNat
  have _ := graphDrawing
  exact ((point_scale positiveScale).comp (computableInPolyTime_drawingPosition.comp
      (encIn := encProd encInput encUnary)
      (g := fun p : (CNF ℕ × Graph.OrthogonalDrawing) × ℕ =>
        ((SAT.incidenceGraph p.1.1, p.1.2), p.1.1.distinctVars.length + p.2))
      (by polytime))).of_enc_eq fun _ => rfl

/-- The actual dilated and trimmed inherited route is emitted without searching the plane. -/
@[fun_prop]
theorem positiveExterior (j : ℕ) :
    ComputableInPolyTime
      (fun p : (CNF ℕ × Graph.OrthogonalDrawing) × ℕ =>
        ExactOne.positiveExterior p.1.1 p.1.2 p.2 j)
      (encProd encInput encUnary) encRoute := by
  have := (exteriorRoute positiveScale positiveRadius).comp (sourceIndex j)
  polytime [ExactOne.positiveExterior]

private theorem take_zipIdx {A : Type*} (xs : List A) (i start : ℕ) :
    (xs.zipIdx start).take i = (xs.take i).zipIdx start := by
  induction xs generalizing i start with
  | nil => simp
  | cons a xs ih => cases i <;> simp [List.zipIdx_cons, ih]

private theorem signedOffset_eq_length (φ : CNF ℕ) (i : ℕ) :
    CNF.PositiveExactOneCompile.signedOffset φ i = (CNF.FromSAT.formula (φ.take i)).length := by
  simp only [CNF.PositiveExactOneCompile.signedOffset, CNF.PositiveExactOne.blockOffset,
    ← List.map_take, take_zipIdx, List.map_map, Function.comp_def, CNF.FromSAT.formula,
    List.length_flatMap]

/-- Prefix offsets are computed as lengths of the already certified signed clause compiler. -/
@[fun_prop]
theorem signedOffset :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => CNF.PositiveExactOneCompile.signedOffset p.1 p.2)
      (encProd encCNF encUnary) encUnary := by
  have := CNF.FromSAT.computableInPolyTime_formula encNat
  simp only [signedOffset_eq_length]
  polytime

private structure BlockInput where
  input : CNF ℕ × Graph.OrthogonalDrawing
  index : ℕ
  clause : Clause ℕ

/-- Source formula-drawing pair, unary clause index and clause, in that order; the first two fields
are framed. -/
private enc_structure encBlockInput : BlockInput where
  input : encInput, index : encUnary, clause : DrawingFinitePolyTime.encClause

private abbrev encRawVariable := DrawingFinitePolyTime.encRawVariable

/-- Output clause, clause-vertex position and literal routes, in that order; the first two fields
are framed. -/
private enc_structure encPlacedClause : PositivePlacedClause where
  clause : (encList (encProd encRawVariable encBool)),
  point : encPoint,
  routes : (encList encRoute)

private theorem blockIndex :
    ComputableInPolyTime (fun p : BlockInput => (p.input, p.index))
      encBlockInput (encProd encInput encUnary) := by
  fun_prop

private theorem blockOrigin :
    ComputableInPolyTime
      (fun p : BlockInput => ExactOne.positiveBoxOrigin p.input.1 p.input.2 p.index)
      encBlockInput encPoint := by
  simpa only [Function.comp_def] using positiveBoxOrigin.comp blockIndex

private theorem blockSignedOffset :
    ComputableInPolyTime
      (fun p : BlockInput => CNF.PositiveExactOneCompile.signedOffset p.input.1 p.index)
      encBlockInput encUnary := by
  have hp : ComputableInPolyTime (fun p : BlockInput => (p.input.1, p.index))
      encBlockInput (encProd encCNF encUnary) := by fun_prop
  simpa only [Function.comp_def] using signedOffset.comp hp

private theorem blockVariable (v : CNF.PositiveExactOneCompile.Variable ℕ) :
    ComputableInPolyTime (fun p : BlockInput =>
      profileVariableMap p.index (CNF.PositiveExactOneCompile.signedOffset p.input.1 p.index)
        p.clause v)
      encBlockInput encRawVariable := by
  rcases v with (n | ⟨i, k⟩) | ⟨⟨i, j⟩, k⟩
  · have hc : ComputableInPolyTime (fun p : BlockInput => p.clause)
        encBlockInput DrawingFinitePolyTime.encClause := by
      fun_prop
    have hn : ComputableInPolyTime (fun p : BlockInput => (p.clause.getD n (0, true)).1)
        encBlockInput encNat := by fun_prop
    unfold profileVariableMap encRawVariable DrawingFinitePolyTime.encRawVariable
      CNF.PositiveExactOneCompile.encVariable CNF.PositiveExactOne.encVariable
      CNF.FromSAT.encVariable
    fun_prop
  · unfold profileVariableMap encRawVariable DrawingFinitePolyTime.encRawVariable
      CNF.PositiveExactOneCompile.encVariable CNF.PositiveExactOne.encVariable
      CNF.FromSAT.encVariable
    fun_prop
  · have ho := blockSignedOffset
    have hoffset : ComputableInPolyTime (fun p : BlockInput =>
        CNF.PositiveExactOneCompile.signedOffset p.input.1 p.index + i)
        encBlockInput encUnary := by fun_prop
    unfold profileVariableMap encRawVariable DrawingFinitePolyTime.encRawVariable
      CNF.PositiveExactOneCompile.encVariable CNF.PositiveExactOne.encVariable
    fun_prop

private def incidenceFor (profile : ClauseProfile) (e : LocalIncidence) (p : BlockInput) : Route :=
  let stem := translate (ExactOne.positiveBoxOrigin p.input.1 p.input.2 p.index) e.route
  match (profileVariables profile).getD e.variableIndex (.inl (.inl 0)) with
  | .inl (.inl j) => stem ++ (ExactOne.positiveExterior p.input.1 p.input.2 p.index j).tail
  | _ => stem

private theorem incidenceFor_poly (profile : ClauseProfile) (e : LocalIncidence) :
    ComputableInPolyTime (incidenceFor profile e) encBlockInput encRoute := by
  have hs := computableInPolyTime_translate.comp
    (blockOrigin.prod (ComputableInPolyTime.const e.route))
  have he (j : ℕ) := (positiveExterior j).comp blockIndex
  unfold incidenceFor
  rcases (profileVariables profile).getD e.variableIndex (.inl (.inl 0)) with (j | _) | _
  · exact hs.listAppend' ((ComputableInPolyTime.tail (encA := encPoint)).comp (he j))
  all_goals exact hs

private theorem blockTag :
    ComputableInPolyTime (fun p : BlockInput =>
      (clauseProfile p.clause, ExactOne.clausePorts p.input.1 p.input.2 p.index))
      encBlockInput DrawingFinitePolyTime.encProfilePorts := by
  have hc : ComputableInPolyTime (fun p : BlockInput => p.clause)
      encBlockInput DrawingFinitePolyTime.encClause := by fun_prop
  have hp : ComputableInPolyTime (fun p : BlockInput => clauseProfile p.clause)
      encBlockInput (encFinite ClauseProfile) := by fun_prop
  exact hp.prod (by simpa only [Function.comp_def] using clausePorts.comp blockIndex)

private def placedBlockFor (tag : ClauseProfile × PortAssignment) (p : BlockInput) :
    List PositivePlacedClause :=
  let g := collaredPrefixGeometry (profilePrefixGeometry tag.1) tag.2
  (profileFormula tag.1).zipIdx.map fun a =>
    { clause := a.1.relabel (profileVariableMap p.index
        (CNF.PositiveExactOneCompile.signedOffset p.input.1 p.index) p.clause)
      point := ExactOne.positiveBoxOrigin p.input.1 p.input.2 p.index + g.clausePosition a.2
      routes := (g.incidenceRoutes.filter fun e => e.clauseIndex == a.2).map fun e =>
        incidenceFor tag.1 e p }

private theorem placedBlockFor_poly (tag : ClauseProfile × PortAssignment) :
    ComputableInPolyTime (placedBlockFor tag) encBlockInput (encList encPlacedClause) := by
  unfold placedBlockFor
  apply ComputableInPolyTime.mapConst
  intro a _
  have hc : ComputableInPolyTime (fun p : BlockInput => a.1.relabel
      (profileVariableMap p.index
        (CNF.PositiveExactOneCompile.signedOffset p.input.1 p.index) p.clause))
      encBlockInput (encList (encProd encRawVariable encBool)) := by
    unfold Clause.relabel
    apply ComputableInPolyTime.mapConst
    intro l _
    exact (blockVariable l.1).prod (ComputableInPolyTime.const l.2)
  have hp := computableInPolyTime_pointAdd.comp
    (blockOrigin.prod (ComputableInPolyTime.const
      ((collaredPrefixGeometry (profilePrefixGeometry tag.1) tag.2).clausePosition a.2)))
  have hr := ComputableInPolyTime.mapConst
    ((collaredPrefixGeometry (profilePrefixGeometry tag.1) tag.2).incidenceRoutes.filter
      fun e => e.clauseIndex == a.2) (fun e _ => incidenceFor_poly tag.1 e)
  fun_prop

private theorem positiveClauseBlock :
    ComputableInPolyTime (fun p : BlockInput =>
      ExactOne.positiveClauseBlock p.input.1 p.input.2 p.index p.clause)
      encBlockInput (encList encPlacedClause) := by
  convert ComputableInPolyTime.finite_cases blockTag placedBlockFor_poly using 1
  funext p
  rfl

private def auxiliaryBlockFor (tag : ClauseProfile × PortAssignment) (p : BlockInput) :
    List (CNF.PositiveExactOneCompile.Variable ℕ × Point) :=
  (profileVariables tag.1).zipIdx.filterMap fun v =>
    match v.1 with
    | .inl (.inl _) => none
    | _ => some (profileVariableMap p.index
        (CNF.PositiveExactOneCompile.signedOffset p.input.1 p.index) p.clause v.1,
        ExactOne.positiveBoxOrigin p.input.1 p.input.2 p.index +
          (collaredPrefixGeometry (profilePrefixGeometry tag.1) tag.2).variablePosition v.2)

private theorem auxiliaryBlockFor_poly (tag : ClauseProfile × PortAssignment) :
    ComputableInPolyTime (auxiliaryBlockFor tag) encBlockInput
      (encList (encProd encRawVariable encPoint)) := by
  have hlist (xs : List (CNF.PositiveExactOneCompile.Variable ℕ × ℕ)) :
      ComputableInPolyTime (fun p : BlockInput => xs.filterMap fun v =>
        match v.1 with
        | .inl (.inl _) => none
        | _ => some (profileVariableMap p.index
            (CNF.PositiveExactOneCompile.signedOffset p.input.1 p.index) p.clause v.1,
            ExactOne.positiveBoxOrigin p.input.1 p.input.2 p.index +
              (collaredPrefixGeometry (profilePrefixGeometry tag.1) tag.2).variablePosition v.2))
        encBlockInput (encList (encProd encRawVariable encPoint)) := by
    induction xs with
    | nil => exact ComputableInPolyTime.const []
    | cons v xs ih =>
      have hp := computableInPolyTime_pointAdd.comp
        (blockOrigin.prod (ComputableInPolyTime.const
          ((collaredPrefixGeometry (profilePrefixGeometry tag.1) tag.2).variablePosition v.2)))
      rcases v with ⟨(j | _) | _, n⟩
      · exact ih
      all_goals exact ((blockVariable _).prod hp).cons' ih
  exact hlist _

private theorem positiveAuxiliaryBlock :
    ComputableInPolyTime (fun p : BlockInput =>
      ExactOne.positiveAuxiliaryBlock p.input.1 p.input.2 p.index p.clause)
      encBlockInput (encList (encProd encRawVariable encPoint)) := by
  convert ComputableInPolyTime.finite_cases blockTag auxiliaryBlockFor_poly using 1
  funext p
  rfl

private theorem sourceClauses :
    ComputableInPolyTime (fun p : CNF ℕ × Graph.OrthogonalDrawing => p.1.zipIdx)
      encInput (encList (encProd DrawingFinitePolyTime.encClause encUnary)) := by
  unfold encInput encCNF DrawingFinitePolyTime.encClause
  fun_prop

private theorem clauseFrame :
    ComputableInPolyTime
      (fun p : (CNF ℕ × Graph.OrthogonalDrawing) × (Clause ℕ × ℕ) =>
        (⟨p.1, p.2.2, p.2.1⟩ : BlockInput))
      (encProd encInput (encProd DrawingFinitePolyTime.encClause encUnary)) encBlockInput := by
  fun_prop

private theorem positivePlacedClauses :
    ComputableInPolyTime
      (fun p : CNF ℕ × Graph.OrthogonalDrawing => ExactOne.positivePlacedClauses p.1 p.2)
      encInput (encList encPlacedClause) := by
  have hf := positiveClauseBlock.comp clauseFrame
  simpa only [Function.comp_def, ExactOne.positivePlacedClauses] using
    ComputableInPolyTime.flatMapWithInput sourceClauses hf

private theorem positiveAuxiliaryPositions :
    ComputableInPolyTime
      (fun p : CNF ℕ × Graph.OrthogonalDrawing => ExactOne.positiveAuxiliaryPositions p.1 p.2)
      encInput (encList (encProd encRawVariable encPoint)) := by
  have hf : ComputableInPolyTime
      (fun p : (CNF ℕ × Graph.OrthogonalDrawing) × (Clause ℕ × ℕ) =>
        ExactOne.positiveAuxiliaryBlock p.1.1 p.1.2 p.2.2 p.2.1)
      (encProd encInput (encProd DrawingFinitePolyTime.encClause encUnary))
      (encList (encProd encRawVariable encPoint)) := by
    simpa only [Function.comp_def] using positiveAuxiliaryBlock.comp clauseFrame
  exact ComputableInPolyTime.flatMapWithInput sourceClauses hf

private theorem sourceVariables :
    ComputableInPolyTime (fun p : CNF ℕ × Graph.OrthogonalDrawing => p.1.distinctVars)
      encInput (encList encNat) :=
  (CNF.computableInPolyTime_distinctVars encNat).comp
    (ComputableInPolyTime.fst encCNF Graph.encOrthogonalDrawing)

private theorem sourceVariablePosition :
    ComputableInPolyTime
      (fun p : (CNF ℕ × Graph.OrthogonalDrawing) × ℕ => positiveScale •
        Graph.drawingPosition (SAT.incidenceGraph p.1.1) p.1.2 (p.1.1.distinctVars.idxOf p.2) +
          positiveTranslation) (encProd encInput encNat) encPoint := by
  have _ := graphDrawing
  have _ := computableInPolyTime_drawingPosition.comp (encIn := encProd encInput encNat)
    (g := fun p : (CNF ℕ × Graph.OrthogonalDrawing) × ℕ =>
      ((SAT.incidenceGraph p.1.1, p.1.2), p.1.1.distinctVars.idxOf p.2)) (by polytime)
  fun_prop

private theorem positiveSourcePositions :
    ComputableInPolyTime
      (fun p : CNF ℕ × Graph.OrthogonalDrawing => ExactOne.positiveSourcePositions p.1 p.2)
      encInput (encList (encProd encRawVariable encPoint)) := by
  have := sourceVariablePosition
  simpa only [ExactOne.positiveSourcePositions] using
    ComputableInPolyTime.mapWithInput sourceVariables (by fun_prop)

private theorem positivePositionTable :
    ComputableInPolyTime
      (fun p : CNF ℕ × Graph.OrthogonalDrawing => ExactOne.positivePositionTable p.1 p.2)
      encInput (encList (encProd encRawVariable encPoint)) :=
  positiveSourcePositions.listAppend' positiveAuxiliaryPositions

private theorem positiveVariablePoint :
    ComputableInPolyTime
      (fun p : (CNF ℕ × Graph.OrthogonalDrawing) × CNF.PositiveExactOneCompile.Variable ℕ =>
        ExactOne.positiveVariablePoint p.1.1 p.1.2 p.2)
      (encProd encInput encRawVariable) encPoint := by
  have ht := positivePositionTable.comp (ComputableInPolyTime.fst encInput encRawVariable)
  have hk := (ComputableInPolyTime.map
    (ComputableInPolyTime.fst encRawVariable encPoint)).comp ht
  have hp := (ComputableInPolyTime.map
    (ComputableInPolyTime.snd encRawVariable encPoint)).comp ht
  have hi := ComputableInPolyTime.idxOfWithInput hk
    (ComputableInPolyTime.snd encInput encRawVariable)
  have eqIdx (xs : List (CNF.PositiveExactOneCompile.Variable ℕ))
      (v : CNF.PositiveExactOneCompile.Variable ℕ) :
      @List.idxOf _ instBEqOfDecidableEq v xs = xs.idxOf v := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.idxOf_cons, beq_iff_eq, ih]
  have hd := (ComputableInPolyTime.dropUnary (encA := encPoint)).comp (hp.prod hi)
  have h := (ComputableInPolyTime.headD (encA := encPoint) (0, 0)).comp hd
  simpa only [Function.comp_def, ExactOne.positiveVariablePoint, List.headD_eq_head?_getD,
    List.head?_drop, List.getD_eq_getElem?_getD, eqIdx] using h

private theorem rawVariables :
    ComputableInPolyTime
      (fun p : CNF ℕ × Graph.OrthogonalDrawing =>
        (CNF.PositiveExactOneCompile.rawFormula p.1).distinctVars)
      encInput (encList encRawVariable) := by
  have := CNF.computableInPolyTime_distinctVars encRawVariable
  polytime

private theorem outputVariables :
    ComputableInPolyTime
      (fun p : CNF ℕ × Graph.OrthogonalDrawing =>
        (CNF.PositiveExactOneCompile.rawFormula p.1).distinctVars.map
          (ExactOne.positiveVariablePoint p.1 p.2)) encInput (encList encPoint) :=
  ComputableInPolyTime.mapWithInput
    (encA := encRawVariable) (encB := encPoint) (encIn := encInput)
    (f := fun p v => ExactOne.positiveVariablePoint p.1 p.2 v) rawVariables positiveVariablePoint

private theorem outputClauses :
    ComputableInPolyTime
      (fun p : CNF ℕ × Graph.OrthogonalDrawing =>
        (ExactOne.positivePlacedClauses p.1 p.2).map fun c => c.point)
      encInput (encList encPoint) := by
  have := positivePlacedClauses
  polytime

private theorem outputRoutes :
    ComputableInPolyTime
      (fun p : CNF ℕ × Graph.OrthogonalDrawing =>
        (ExactOne.positivePlacedClauses p.1 p.2).flatMap fun c => c.routes)
      encInput (encList encRoute) := by
  have := positivePlacedClauses
  polytime

/-- The actual emitted drawing is natively polynomial-time on binary coordinates and labels.
The proof scans the explicit lists and dispatches among fixed local templates. -/
@[fun_prop]
theorem computableInPolyTime_positiveDrawing :
    ComputableInPolyTime
      (fun p : CNF ℕ × Graph.OrthogonalDrawing => ExactOne.positiveDrawing p.1 p.2)
      encInput Graph.encOrthogonalDrawing :=
  Graph.encOrthogonalDrawing_mk_polyTime (outputVariables.listAppend' outputClauses) outputRoutes

end Cslib.Complexity.SAT.ExactOne.DrawingNative
