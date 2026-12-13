/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem
public import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Finite ordered incidence rotation certificates

The graph and argument occurrences are exactly those of the existing CSP incidence model.
The constraint-side successor follows the original scope order, including repeated variables
and identical constraint records. Nullary constraints have no argument ports; their order test
is vacuous and no zero-length face is invented. A false nullary relation requires a separate
satisfiability guard, which is not an order condition.

This verifies a supplied rotation using the componentwise numerical Euler condition.
The source mapping is the ordered incidence multigraph of Fulla–Živný, arXiv:1602.06323v3,
Section 2.1, paragraph preceding Definition 1. Fulla–Živný use weighted valued constraints
of positive arity. This decision-CSP interface uses unweighted constraints and retains
nullary scopes. `CSP.admitsScopeFaceDrawing_iff_ordered_incidence` relates the numerical
condition to the scope-face model.

## Main results

* `Cslib.Complexity.CSP.verifyArgumentOrder_eq_true_iff`: exact original cyclic argument order.
* `Cslib.Complexity.CSP.exists_bounded_rotationCertificate_iff`: bounded certificate completeness.
* `Cslib.Complexity.CSP.computableInPolyTime_verifyRotationCertificate`: native supplied-certificate
  verification, with arbitrary encoded source variable labels.
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic.PL Turing.MultiTapeTM

variable {Rel V : Type} [DecidableEq V] {F : CSP Rel V}

/-- Constraint and scope positions of each existing argument occurrence, in edge-list order. -/
@[expose] def argumentPositions (F : CSP Rel V) : List (ℕ × ℕ) :=
  F.occurrences.map fun r => (r.constraint, r.pos)

/-- A constraint's actual scope length, read from the input list. Missing constraints return zero;
relation arities are never used as clocks. -/
@[expose] def scopeLength (F : CSP Rel V) (i : ℕ) : ℕ :=
  (F.map fun c => c.scope.length).getD i 0

/-- Edge position of the next argument, with last-to-first wraparound in its original scope. -/
@[expose] def argumentNextIndex (F : CSP Rel V) (i j : ℕ) : ℕ :=
  (argumentPositions F).idxOf (i, if j + 1 < scopeLength F i then j + 1 else 0)

omit [DecidableEq V] in
/-- Distinct occurrences have distinct position pairs, even with repeated variable labels. -/
theorem argumentPositions_nodup (F : CSP Rel V) : (argumentPositions F).Nodup := by
  refine F.occurrences_nodup.map_on fun a ha b hb hab => ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := CSP.mem_occurrences.mp ha
  obtain ⟨⟨k, l⟩, rfl⟩ := CSP.mem_occurrences.mp hb
  obtain rfl : i = k := Fin.ext (congrArg Prod.fst hab)
  obtain rfl : j = l := Fin.ext (congrArg Prod.snd hab)
  rfl

/-- Indexing `argumentPositions` at an occurrence's edge index recovers its constraint and
argument positions. -/
theorem getElem_argumentPositions (o : F.Occurrence) :
    (argumentPositions F)[incidenceEdgeIndex o]'(by
      simpa only [argumentPositions, List.length_map, incidenceGraph_edges]
        using incidenceEdgeIndex_lt o) = (o.constraint.val, o.pos.val) := by
  simp only [argumentPositions, List.getElem_map, incidenceEdgeIndex]
  rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem (CSP.mem_occurrences.mpr ⟨o, rfl⟩))]
  rfl

omit [DecidableEq V] in
/-- The executable length reader uses the occurrence's actual scope. -/
theorem scopeLength_occurrence (o : F.Occurrence) :
    scopeLength F o.constraint = F[o.constraint.val].scope.length := by
  rw [scopeLength, List.getD_eq_getElem _ _
      (by simpa only [List.length_map] using o.constraint.isLt),
    List.getElem_map]

private theorem nextPosition_finRotate {n : ℕ} (j : Fin n) :
    (if j.val + 1 < n then j.val + 1 else 0) = (finRotate n j).val := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    fin_index [coe_finRotate]

/-- The native next-index calculation is precisely the existing cyclic argument successor. -/
theorem argumentNextIndex_occurrence (o : F.Occurrence) :
    argumentNextIndex F o.constraint o.pos = incidenceEdgeIndex (argumentSuccessor o) := by
  unfold argumentNextIndex
  rw [scopeLength_occurrence o, nextPosition_finRotate]
  change (argumentPositions F).idxOf
    ((argumentSuccessor o).constraint.val, (argumentSuccessor o).pos.val) = _
  rw [← getElem_argumentPositions (argumentSuccessor o)]
  exact (argumentPositions_nodup F).idxOf_getElem _ _

/-- Verify the constraint-side successor at every actual argument occurrence. -/
@[expose] def verifyArgumentOrder (F : CSP Rel V) (c : Graph.RotationCertificate) : Bool :=
  F.occurrences.zipIdx.all fun entry =>
    decide (c.successor.getD (2 * entry.2 + 1) 0 =
      2 * argumentNextIndex F entry.1.constraint entry.1.pos + 1)

/-- Framed CSP followed by its finite graph-rotation certificate. The source variable encoding
is explicit; graph labels and certificate successor indices remain binary. -/
abbrev encCSPRotationCertificate (encRel : Rel ↪ List Bool) (encV : V ↪ List Bool) :=
  encProd (encCSP encRel encV) Graph.encRotationCertificate

/-- Verify supplied numerical genus zero and the original cyclic argument order together. -/
@[expose] def verifyRotationCertificate (F : CSP Rel V) (c : Graph.RotationCertificate) : Bool :=
  Graph.RotationCertificate.verifyGenusZero (incidenceGraph F) c && verifyArgumentOrder F c

/-- The executed argument-order check is exactly the existing `RespectsArgumentOrder` predicate
on the decoded rotation. -/
theorem verifyArgumentOrder_eq_true_iff {c : Graph.RotationCertificate}
    (h : Graph.RotationCertificate.verifyRotation (incidenceGraph F) c = true) :
    verifyArgumentOrder F c = true ↔
      RespectsArgumentOrder (Graph.RotationCertificate.decode (incidenceGraph F) c h) := by
  simp only [verifyArgumentOrder, List.all_eq_true, decide_eq_true_eq, RespectsArgumentOrder]
  refine ⟨fun hc o => ?_, fun hc entry he => ?_⟩
  · have hm : (o.record, incidenceEdgeIndex o) ∈ F.occurrences.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_idxOf (CSP.mem_occurrences.mpr ⟨o, rfl⟩))
    apply (Graph.Dart.indexEquiv _).injective
    apply Fin.ext
    change Graph.Dart.index ((Graph.RotationCertificate.decode _ _ h).rotate
      (incidenceDart o true)) = Graph.Dart.index (incidenceDart (argumentSuccessor o) true)
    rw [Graph.RotationCertificate.index_decode_rotate]
    simpa only [CSP.Occurrence.record, argumentNextIndex_occurrence, Graph.Dart.index,
      incidenceDart, Bool.toNat_true] using hc _ hm
  · obtain ⟨hi, hrecord⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)
    obtain ⟨o, ho⟩ := CSP.mem_occurrences.mp (List.getElem_mem hi)
    have hk : incidenceEdgeIndex o = entry.2 := by
      simpa only [incidenceEdgeIndex, ho] using F.occurrences_nodup.idxOf_getElem _ _
    have hh := congrArg Graph.Dart.index (hc o)
    rw [Graph.RotationCertificate.index_decode_rotate] at hh
    dsimp only [Graph.Dart.index, incidenceDart, Bool.toNat_true] at hh
    rw [← argumentNextIndex_occurrence] at hh
    change c.successor.getD (2 * entry.2 + 1) 0 =
      2 * argumentNextIndex F entry.1.constraint entry.1.pos + 1
    rw [← ho.trans hrecord, ← hk]
    exact hh

/-- Exact finite verification on the existing ordered incidence rotation, with no geometric
planarity or satisfiability assumption hidden in the statement. -/
theorem verifyRotationCertificate_eq_true_iff (F : CSP Rel V) (c : Graph.RotationCertificate) :
    verifyRotationCertificate F c = true ↔
      ∃ h : Graph.RotationCertificate.verifyRotation (incidenceGraph F) c = true,
        (Graph.RotationCertificate.decode (incidenceGraph F) c h).NumericalGenusZero ∧
          RespectsArgumentOrder (Graph.RotationCertificate.decode (incidenceGraph F) c h) := by
  simp only [verifyRotationCertificate, Bool.and_eq_true,
    Graph.RotationCertificate.verifyGenusZero_eq_true_iff]
  exact ⟨fun ⟨⟨h, he⟩, ho⟩ => ⟨h, he, (verifyArgumentOrder_eq_true_iff h).mp ho⟩,
    fun ⟨h, he, ho⟩ => ⟨⟨h, he⟩, (verifyArgumentOrder_eq_true_iff h).mpr ho⟩⟩

/-- Every existing ordered numerical genus-zero incidence rotation has an accepted finite
certificate. Original scope positions are retained; no embedding construction is assumed. -/
theorem verifyRotationCertificate_ofRotation
    (r : Graph.RotationSystem (incidenceGraph F)) (hg : r.NumericalGenusZero)
    (ho : RespectsArgumentOrder r) :
    verifyRotationCertificate F (Graph.RotationCertificate.ofRotation r) = true := by
  refine (verifyRotationCertificate_eq_true_iff _ _).mpr
    ⟨Graph.RotationCertificate.verifyRotation_ofRotation r (incidenceVertices_declared F), ?_⟩
  rw [Graph.RotationCertificate.decode_ofRotation r (incidenceVertices_declared F)]
  exact ⟨hg, ho⟩

/-- Supplied-certificate completeness with a concrete quadratic bound in the native incidence
graph's encoded length. The graph itself is constructed natively from the CSP. -/
theorem exists_bounded_rotationCertificate_iff (F : CSP Rel V) :
    (∃ r : Graph.RotationSystem (incidenceGraph F),
      r.NumericalGenusZero ∧ RespectsArgumentOrder r) ↔
      ∃ c : Graph.RotationCertificate,
        (Graph.encRotationCertificate c).length ≤
          10 * ((encGraph (incidenceGraph F)).length + 1) ^ 2 ∧
          verifyRotationCertificate F c = true := by
  refine ⟨fun ⟨r, hg, ho⟩ => ⟨_, Graph.RotationCertificate.length_enc_ofRotation_le r,
    verifyRotationCertificate_ofRotation r hg ho⟩, fun ⟨c, _, hc⟩ => ?_⟩
  obtain ⟨h, hg, ho⟩ := (verifyRotationCertificate_eq_true_iff _ _).mp hc
  exact ⟨_, hg, ho⟩

/-- The concrete incidence-certificate bound is polynomial in the source CSP bit length for
any fixed relation and variable encodings, including binary natural variable names. -/
theorem polyBounded_rotationCertificateBound (encRel : Rel ↪ List Bool)
    (encV : V ↪ List Bool) :
    PolyBounded (fun F : CSP Rel V => (encCSP encRel encV F).length)
      (fun F => 10 * ((encGraph (incidenceGraph F)).length + 1) ^ 2) := by
  growth_poly [computableInPolyTime_incidenceGraph encRel encV]

omit [DecidableEq V] in
/-- Computing the list of `(constraint, argument)` position pairs of all occurrences is
polynomial-time in unary coordinates. -/
theorem argumentPositions_polyTime (encRel : Rel ↪ List Bool) (encV : V ↪ List Bool) :
    ComputableInPolyTime (argumentPositions (Rel := Rel) (V := V)) (encCSP encRel encV)
      (encList (encProd encUnary encUnary)) := by
  unfold argumentPositions
  have ho := computableInPolyTime_occurrences encRel encV
  fun_prop

omit [DecidableEq V] in
private theorem scopeLength_polyTime (encRel : Rel ↪ List Bool) (encV : V ↪ List Bool) :
    ComputableInPolyTime (fun p : CSP Rel V × ℕ => scopeLength p.1 p.2)
      (encProd (encCSP encRel encV) encUnary) encUnary := by
  unfold scopeLength encCSP
  fun_prop

omit [DecidableEq V] in
/-- Compute a cyclic argument successor from unary constraint and argument occurrence indices.
The clock comes from actual scope/occurrence lists. This native runtime certificate covers
all raw CSPs and indices, including missing positions, without arity or rotation-validity
premises. -/
theorem argumentNextIndex_polyTime (encRel : Rel ↪ List Bool) (encV : V ↪ List Bool) :
    ComputableInPolyTime (fun p : (CSP Rel V × ℕ) × ℕ => argumentNextIndex p.1.1 p.1.2 p.2)
      (encProd (encProd (encCSP encRel encV) encUnary) encUnary) encUnary := by
  have hpos := argumentPositions_polyTime encRel encV
  have hlen := scopeLength_polyTime encRel encV
  unfold argumentNextIndex
  fun_prop

omit [DecidableEq V] in
/-- The original cyclic argument-order test is native polynomial-time. All counters come from
actual constraint, scope and occurrence lists, independently of relation arities and labels. -/
@[fun_prop] theorem computableInPolyTime_verifyArgumentOrder (encRel : Rel ↪ List Bool)
    (encV : V ↪ List Bool) :
    ComputableInPolyTime (fun p : CSP Rel V × Graph.RotationCertificate =>
      verifyArgumentOrder p.1 p.2) (encCSPRotationCertificate encRel encV) encBool := by
  unfold verifyArgumentOrder encCSPRotationCertificate
  refine ComputableInPolyTime.allWithInput
    (encA := encProd (encOccurrenceRecord encV) encUnary) (by polytime) ?_
  have _ := (argumentNextIndex_polyTime encRel encV).comp
    (encIn := encProd (encProd (encCSP encRel encV) Graph.encRotationCertificate)
      (encProd (encOccurrenceRecord encV) encUnary))
    (g := fun p => ((p.1.1, p.2.1.constraint), p.2.1.pos)) (by polytime)
  exact ComputableInPolyTime.decide_eq' (by polytime)
    (ComputableInPolyTime.unary_to_binary.comp (by polytime))

/-- Native polynomial-time verification of the supplied incidence rotation, componentwise
numerical genus zero and the CSP's actual cyclic argument order. This supplies no solver or
recognizer on a bare instance. -/
@[fun_prop] theorem computableInPolyTime_verifyRotationCertificate (encRel : Rel ↪ List Bool)
    (encV : V ↪ List Bool) :
    ComputableInPolyTime (fun p : CSP Rel V × Graph.RotationCertificate =>
      verifyRotationCertificate p.1 p.2) (encCSPRotationCertificate encRel encV) encBool := by
  have hg := computableInPolyTime_incidenceGraph encRel encV
  have ho := computableInPolyTime_verifyArgumentOrder encRel encV
  unfold verifyRotationCertificate encCSPRotationCertificate at ho ⊢
  fun_prop

end Cslib.Complexity.CSP
