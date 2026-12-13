/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem

/-!
# Endpoint fibers in actual CSP incidence coordinates

Equality of incidence endpoints distinguishes the variable and constraint sides, then compares
original variable labels or actual constraint positions. Repeated variables and constraints
retain separate darts; dense vertex names do not require an injection on source labels.
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic.PL

/-- Actual endpoint equality is exactly same side and the corresponding original label or
constraint-position equality. This includes parallel occurrences and arbitrary source labels. -/
theorem vertex_incidenceDart_eq_iff {Rel V : Type} [DecidableEq V] {F : CSP Rel V}
    (o p : F.Occurrence) (side other : Bool) :
    (incidenceDart o side).vertex = (incidenceDart p other).vertex ↔
      side = other ∧ (if side then o.constraint = p.constraint else o.var = p.var) := by
  have ho := incidenceGraph_bipartite (List.getElem_mem (incidenceEdgeIndex_lt o))
  have hp := incidenceGraph_bipartite (List.getElem_mem (incidenceEdgeIndex_lt p))
  rw [getElem_incidenceEdgeIndex] at ho hp
  rw [vertex_incidenceDart, vertex_incidenceDart]
  cases side <;> cases other <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
    ite_false, ite_true, true_and, false_and, iff_false, Fin.ext_iff]
  · exact List.idxOf_inj (CSP.mem_distinctVars.mpr o.var_mem)
  all_goals omega

/-- A dart at a constraint vertex comes from an argument of that row. The row may be nullary,
in which case there is no dart at its vertex. -/
theorem exists_constraint_incidenceDart {Rel V : Type} [DecidableEq V] {F : CSP Rel V}
    (i : Fin F.length) (d : Graph.Dart (incidenceGraph F)) (hd : d.vertex = F.numVars + i.val) :
    ∃ p : F.Occurrence, i = p.constraint ∧ incidenceDart p true = d := by
  obtain ⟨p, hp⟩ := exists_incidenceDart d
  have hvertex := (congrArg Graph.Dart.vertex hp).trans hd
  rw [vertex_incidenceDart] at hvertex
  cases hs : d.2 with
  | false =>
    have hb := incidenceGraph_bipartite (List.getElem_mem (incidenceEdgeIndex_lt p))
    rw [getElem_incidenceEdgeIndex] at hb
    simp only [hs, Bool.false_eq_true, ite_false] at hvertex
    have hlt : F.distinctVars.idxOf p.var < F.numVars := hb.1
    omega
  | true =>
    simp only [hs, ite_true] at hvertex
    exact ⟨p, Fin.ext (Nat.add_left_cancel hvertex.symm), by simpa only [hs] using hp⟩

end Cslib.Complexity.CSP
