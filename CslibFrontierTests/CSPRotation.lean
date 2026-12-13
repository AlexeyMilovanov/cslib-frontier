/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.CSP.Incidence
import CslibFrontier.Computability.Complexity.Problems.CSP.OneHot3.OrderAcceptance
import CslibFrontier.Computability.Complexity.Problems.CSP.PlanarSAT
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.ArgumentIndices
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.ArgumentPermutation
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.ArityOccurrence
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.Certificate
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.DiskContacts
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.LastArgument
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.Relabel
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Equality
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.PolyTime.CSP.Occurrence
import CslibFrontier.Computability.PolyTime.CSP.OneHotOrder
import CslibFrontier.Logics.Propositional.CNF.Compact.Relabel
import CslibFrontier.Logics.Propositional.CSP.Boolean
import CslibFrontier.Logics.Propositional.CSP.Occurrence.Enumeration
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.LastArgument
import Mathlib.Tactic.FinCases

/-!
# CSP occurrences, darts, and rotation system tests

Consolidated behavioral and boundary tests for CSP occurrences, incidence darts, argument
permutations, primal polygon rotations, and rotation certificates.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Merged.CSPArgumentPermutation

namespace CslibFrontierTests.CSPArgumentPermutation

open Cslib.Logic.PL Cslib.Complexity.CSP

private abbrev F : CSP Unit ℕ := [⟨(), [7, 7]⟩, ⟨(), []⟩, ⟨(), [7]⟩]
private def first : F.Occurrence := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
private def second : F.Occurrence := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
private def last : F.Occurrence := ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩

example : argumentPermutation F first = second := by decide
example : argumentPermutation F second = first := by decide
example : argumentPermutation F last = last := by decide

example : (argumentPermutation F).SameCycle first second :=
  (sameCycle_argumentPermutation first second).mpr rfl

example : ¬ (argumentPermutation F).SameCycle first last := by
  rw [sameCycle_argumentPermutation]
  decide


end CslibFrontierTests.CSPArgumentPermutation

end CslibFrontierTests.Merged.CSPArgumentPermutation

namespace CslibFrontierTests.Merged.CSPArityOccurrence

namespace CslibFrontierTests.CSPArityOccurrence

open Cslib.Logic.PL Cslib.Complexity.CSP

/-- Relation names are their arities; the first row has no argument occurrences. -/
def body : CSP ℕ ℕ := [⟨0, []⟩, ⟨3, [2 ^ 250, 7, 7]⟩]

private theorem width : body.WellFormed id := by
  simp [Cslib.Logic.PL.CSP.WellFormed, body]

private theorem row_bound : 1 < body.length := by simp [body]

example : (arityOccurrence body width ⟨1, row_bound⟩ (0 : Fin 3)).var = 2 ^ 250 := rfl

example : (argumentSuccessor (arityOccurrence body width ⟨1, row_bound⟩
    (2 : Fin 3))).var = 2 ^ 250 := by
  exact congrArg (fun o : body.Occurrence => o.var)
    (argumentSuccessor_arityOccurrence body width ⟨1, row_bound⟩ (2 : Fin 3))

-- The repeated name does not identify its two actual scope positions.
example : arityOccurrence body width ⟨1, row_bound⟩ (1 : Fin 3) ≠
    arityOccurrence body width ⟨1, row_bound⟩ (2 : Fin 3) := by decide +kernel

example : (arityOccurrence body width ⟨1, row_bound⟩ (1 : Fin 3)).var =
    (arityOccurrence body width ⟨1, row_bound⟩ (2 : Fin 3)).var := rfl

end CslibFrontierTests.CSPArityOccurrence

end CslibFrontierTests.Merged.CSPArityOccurrence

namespace CslibFrontierTests.Merged.CSPLastArgument

namespace CslibFrontierTests.CSPLastArgument

private theorem rotCert_eq {a b : Cslib.Complexity.Graph.RotationCertificate}
    (h : a.successor = b.successor) : a = b := by
  cases a; cases b; congr

open Cslib.Logic.PL Cslib.Complexity CSP CSP.OrderedBoundary Graph Graph.RotationSystem

private abbrev noneBefore : CSP Unit ℕ := []
private abbrev twoVars : CSP Unit ℕ := [⟨(), [7, 99]⟩]

private def twoVarsRotation : RotationSystem (incidenceGraph twoVars) where
  rotate := Equiv.swap ((⟨0, by decide⟩, true) : Dart (incidenceGraph twoVars))
    (⟨1, by decide⟩, true)
  sameCycle_iff := by decide +kernel

private theorem twoVarsGenus : twoVarsRotation.NumericalGenusZero := by
  have h := (RotationCertificate.verifyEuler_eq_true_iff
    (RotationCertificate.verifyRotation_ofRotation twoVarsRotation
      (incidenceVertices_declared twoVars))).mp (by decide +kernel)
  exact RotationCertificate.decode_ofRotation twoVarsRotation
    (incidenceVertices_declared twoVars) ▸ h

-- Variable 99 disappears. Its old dense vertex 1 becomes isolated in the prefix;
-- the constraint center changes from old dense name 2 to target dense name 1.
example : lastArgumentPrefixGraph noneBefore () [7] 99 = ⟨[0, 1, 2], [(0, 2)]⟩ := by
  decide +kernel

example : incidenceGraph (noneBefore ++ [Constraint.mk () [7]]) = ⟨[0, 1], [(0, 1)]⟩ :=
  by decide +kernel

example : RotationCertificate.ofRotation
    (deleteLastArgumentRotation noneBefore () [7] 99 twoVarsRotation) = ⟨[0, 1]⟩ :=
  rotCert_eq (by decide +kernel)

example : (deleteLastArgumentRotation noneBefore () [7] 99 twoVarsRotation).NumericalGenusZero :=
  numericalGenusZero_deleteLastArgumentRotation noneBefore () [7] 99 twoVarsRotation twoVarsGenus

example : verifyRotationCertificate (noneBefore ++ [Constraint.mk () [7]])
    (RotationCertificate.ofRotation
      (deleteLastArgumentRotation noneBefore () [7] 99 twoVarsRotation)) = true := by decide +kernel

example : verifyRotationCertificate (noneBefore ++ [Constraint.mk () [7]])
    (restrictPrefix 2 ⟨[0, 3, 2, 1]⟩) = true :=
  verifyRotationCertificate_restrictPrefix_lastArgument noneBefore () [7] 99 _ (by decide +kernel)

private abbrev repeated : CSP Unit ℕ := [⟨(), [7, 7]⟩]

private def repeatedRotation : RotationSystem (incidenceGraph repeated) where
  rotate := Equiv.swap ((⟨0, by decide⟩, false) : Dart (incidenceGraph repeated))
    (⟨1, by decide⟩, false) *
    Equiv.swap ((⟨0, by decide⟩, true) : Dart (incidenceGraph repeated)) (⟨1, by decide⟩, true)
  sameCycle_iff := by decide +kernel

example : RotationCertificate.ofRotation
    (deleteLastArgumentRotation noneBefore () [7] 7 repeatedRotation) = ⟨[0, 1]⟩ :=
  rotCert_eq (by decide +kernel)

example : verifyRotationCertificate (noneBefore ++ [Constraint.mk () [7]])
    (RotationCertificate.ofRotation
      (deleteLastArgumentRotation noneBefore () [7] 7 repeatedRotation)) = true := by decide +kernel

private abbrev nullaryBefore : CSP Unit ℕ := [⟨(), []⟩]
private abbrev unaryAfterNullary : CSP Unit ℕ := nullaryBefore ++ [Constraint.mk () [2 ^ 250]]

private def unaryRotation : RotationSystem (incidenceGraph unaryAfterNullary) where
  rotate := Equiv.refl _
  sameCycle_iff := by decide +kernel

-- The remaining variable disappears entirely, and both distinct nullary constraints stay.
-- These are two point components with conventional faces, with no supplied dart.
example : incidenceGraph (nullaryBefore ++ [Constraint.mk () []]) = ⟨[0, 1], []⟩ :=
  by decide +kernel

example : RotationCertificate.ofRotation
    (deleteLastArgumentRotation nullaryBefore () [] (2 ^ 250) unaryRotation) = ⟨[]⟩ :=
  rotCert_eq (by decide +kernel)

example : verifyRotationCertificate (nullaryBefore ++ [Constraint.mk () []])
    (RotationCertificate.ofRotation
      (deleteLastArgumentRotation nullaryBefore () [] (2 ^ 250) unaryRotation)) = true := by
  decide +kernel

example : verifyRotationCertificate (nullaryBefore ++ [Constraint.mk () []])
    (restrictPrefix 0 ⟨[0, 1]⟩) = true :=
  verifyRotationCertificate_restrictPrefix_lastArgument nullaryBefore () [] (2 ^ 250) _
    (by decide +kernel)

example : (deleteLastArgumentRotation nullaryBefore () [] (2 ^ 250)
    unaryRotation).NumericalGenusZero :=
  numericalGenusZero_deleteLastArgumentRotation nullaryBefore () [] (2 ^ 250) unaryRotation (by
    have h := (RotationCertificate.verifyEuler_eq_true_iff
      (RotationCertificate.verifyRotation_ofRotation unaryRotation
        (incidenceVertices_declared unaryAfterNullary))).mp (by decide +kernel)
    exact RotationCertificate.decode_ofRotation unaryRotation
      (incidenceVertices_declared unaryAfterNullary) ▸ h)

-- The source star has degree five, exceeding the obsolete orthogonal model's bound.
-- Its target keeps the literal four-argument clockwise order, with no reflection.
example : restrictPrefix 8 ⟨[0, 3, 2, 5, 4, 7, 6, 9, 8, 1]⟩ =
    ⟨[0, 3, 2, 5, 4, 7, 6, 1]⟩ :=
  rotCert_eq (by decide +kernel)

example : verifyRotationCertificate (noneBefore ++ [Constraint.mk () [7, 8, 9, 10]])
    (restrictPrefix 8 ⟨[0, 3, 2, 5, 4, 7, 6, 9, 8, 1]⟩) = true :=
  verifyRotationCertificate_restrictPrefix_lastArgument noneBefore () [7, 8, 9, 10] 11 _
    (by decide +kernel)

example : RotationCertificate.verifyGenusZero
    (incidenceGraph (noneBefore ++ [Constraint.mk () [7, 8, 9, 10]])) ⟨[0, 7, 2, 1, 4, 3, 6, 5]⟩ =
      true ∧
    verifyRotationCertificate (noneBefore ++ [Constraint.mk () [7, 8, 9, 10]])
      ⟨[0, 7, 2, 1, 4, 3, 6, 5]⟩ = false := by decide +kernel

-- Argument-position arithmetic needs no equality decision on the variable domain.
example {V : Type} (v : V) : argumentNextIndex [⟨(), [v, v, v]⟩] 0 2 = 0 := rfl

example {V : Type} (v : V) :
    argumentNextIndex [⟨(), [v, v, v]⟩] 0 2 <
      (Cslib.Logic.PL.CSP.occurrences ([⟨(), [v, v, v]⟩] : CSP Unit V)).length :=
  argumentNextIndex_lt_occurrences
    (F := [⟨(), [v, v, v]⟩]) ⟨(0 : Fin 1), (2 : Fin 3)⟩

end CslibFrontierTests.CSPLastArgument

end CslibFrontierTests.Merged.CSPLastArgument

namespace CslibFrontierTests.Merged.CSPOccurrence

namespace CslibFrontierTests.CSPOccurrence

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

-- Four relations: unrestricted, all false, all true, and empty (including at arity zero).
private def sem (r : Fin 4) (xs : List Bool) : Bool :=
  match r.val with
  | 0 => true
  | 1 => xs.all (! ·)
  | 2 => xs.all id
  | _ => false

private abbrev repeated : CSP (Fin 4) ℕ := [⟨0, [7, 7]⟩]
private abbrev identical : CSP (Fin 4) ℕ := [⟨0, [7]⟩, ⟨0, [7]⟩]
private abbrev conflict : CSP (Fin 4) ℕ := [⟨1, [7]⟩, ⟨2, [7]⟩]

-- A repeated variable gives parallel edge records with distinct occurrence identities.
example : repeated.occurrences = [⟨0, 0, 7⟩, ⟨0, 1, 7⟩] := by decide
example : CSP.incidenceGraph repeated = ⟨[0, 1], [(0, 1), (0, 1)]⟩ := by decide

private abbrev first : repeated.Occurrence := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
private abbrev second : repeated.Occurrence := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩

example : first ≠ second ∧ first.var = second.var := by decide
example : first.relation = 0 ∧ first.scope = [7, 7] := by decide

-- Computable `DecidableEq` across distinct `constraint` and `pos` fields and computable
-- `Fintype.card (Occurrence F)` across strict `module` opacity (including a nullary constraint).
example :
    let mixed : CSP (Fin 4) ℕ := [⟨0, [7, 7]⟩, ⟨0, []⟩, ⟨1, [8]⟩]
    let o₀ : mixed.Occurrence := { constraint := ⟨0, by decide⟩, pos := ⟨0, by decide⟩ }
    let o₁ : mixed.Occurrence := { constraint := ⟨0, by decide⟩, pos := ⟨1, by decide⟩ }
    let o₂ : mixed.Occurrence := { constraint := ⟨2, by decide⟩, pos := ⟨0, by decide⟩ }
    o₀ ≠ o₁ ∧ o₀ ≠ o₂ ∧ o₁ ≠ o₂ ∧ o₀.var = o₁.var ∧ o₀.var ≠ o₂.var ∧
      Fintype.card mixed.Occurrence = 3 := by
  decide
example : CSP.incidenceEdgeIndex first = 0 ∧ CSP.incidenceEdgeIndex second = 1 := by decide
example : (CSP.incidenceGraph repeated).edgeEndpoint (CSP.incidenceEdgeIndex second) true = 1 :=
  CSP.edgeEndpoint_incidenceEdgeIndex second true

-- Identical constraints retain different vertices, even with the same relation and scope.
example : CSP.incidenceGraph identical = ⟨[0, 1, 2], [(0, 1), (0, 2)]⟩ := by decide
example : identical.occurrences = [⟨0, 0, 7⟩, ⟨1, 0, 7⟩] := by decide
example : identical.EdgeInstance := by
  unfold CSP.EdgeInstance
  decide
example : ¬ repeated.EdgeInstance := by
  unfold CSP.EdgeInstance
  decide
example : ¬ CSP.EdgeInstance ([⟨0, [7]⟩] : CSP (Fin 4) ℕ) := by
  unfold CSP.EdgeInstance
  decide
example : ¬ CSP.EdgeInstance ([⟨0, [7]⟩, ⟨0, [7]⟩, ⟨0, [7]⟩] : CSP (Fin 4) ℕ) := by
  unfold CSP.EdgeInstance
  decide

-- Nullary constraints survive as isolated constraint vertices and still affect semantics.
example : CSP.incidenceGraph ([⟨0, []⟩] : CSP (Fin 4) ℕ) = ⟨[0], []⟩ := by decide
example : CSP.EdgeInstance ([⟨0, []⟩] : CSP (Fin 4) ℕ) := by
  unfold CSP.EdgeInstance
  decide
example : CSP.Satisfiable sem ([⟨0, []⟩] : CSP (Fin 4) ℕ) := ⟨fun _ => false, rfl⟩
example : ¬ CSP.Satisfiable sem ([⟨3, []⟩] : CSP (Fin 4) ℕ) := by
  rintro ⟨σ, hσ⟩
  cases hσ
example : ¬ ∃ l : CSP.OccurrenceLabeling ([⟨3, []⟩] : CSP (Fin 4) ℕ) Bool,
    CSP.ValidLabeling sem l ∧ CSP.ConsistentLabeling l := by
  rw [← CSP.satisfiable_iff_exists_labeling sem false]
  rintro ⟨σ, hσ⟩
  cases hσ

-- Empty instances have no occurrences; a global assignment uses the explicit outside value.
example : CSP.incidenceGraph ([] : CSP (Fin 4) ℕ) = ⟨[], []⟩ := by decide
example : CSP.EdgeInstance ([] : CSP (Fin 4) ℕ) := by
  unfold CSP.EdgeInstance
  decide
example : CSP.Satisfiable sem ([] : CSP (Fin 4) ℕ) := ⟨fun _ => false, rfl⟩
example : CSP.reconstruct (F := ([] : CSP (Fin 4) ℕ))
    (fun o => Fin.elim0 o.constraint) true 9 = true :=
  CSP.reconstruct_of_not_mem _ _ (by decide)

-- Huge binary source names do not generate a huge vertex interval.
example : CSP.incidenceGraph ([⟨0, [2 ^ 100, 3]⟩] : CSP (Fin 4) ℕ) =
    ⟨[0, 1, 2], [(0, 2), (1, 2)]⟩ := by decide

private def disagree : repeated.OccurrenceLabeling Bool := fun o => o.pos.val == 0

example : CSP.ValidLabeling sem disagree := by
  intro i
  fin_cases i
  rfl

example : ¬ CSP.ConsistentLabeling disagree := by
  intro h
  have hf := h first second rfl
  change true = false at hf
  cases hf

-- A model can exist even though a particular locally valid labeling is inconsistent.
example : repeated.Satisfiable sem := ⟨fun _ => false, rfl⟩
example : CSP.ConsistentLabeling (CSP.labelAssignment (F := repeated) fun _ => true) :=
  CSP.consistentLabeling_labelAssignment _
example : CSP.ValidLabeling sem (CSP.labelAssignment (F := repeated) fun _ => true) :=
  (CSP.validLabeling_labelAssignment_iff sem _).mpr rfl

-- A genuine edge instance has a valid local labeling, but no consistent valid labeling.
private def conflictLabels : conflict.OccurrenceLabeling Bool := fun o => o.constraint.val == 1

example : conflict.EdgeInstance := by
  unfold CSP.EdgeInstance
  decide
example : CSP.ValidLabeling sem conflictLabels := by
  intro i
  fin_cases i <;> rfl
private theorem conflict_inconsistent : ¬ CSP.ConsistentLabeling conflictLabels := by
  intro h
  have hf := h ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ rfl
  change false = true at hf
  cases hf
example (h : conflict.EdgeInstance) : ¬ h.Agrees conflictLabels :=
  fun ha => conflict_inconsistent ((h.agrees_iff_consistent _).mp ha)
example (h : identical.EdgeInstance) :
    h.Agrees (CSP.labelAssignment (F := identical) fun _ => false) :=
  (h.agrees_iff_consistent _).mpr (CSP.consistentLabeling_labelAssignment _)
example : ¬ conflict.Satisfiable sem := by
  rintro ⟨σ, hσ⟩
  cases h : σ 7 <;> simp [CSP.eval, Constraint.eval, sem, h] at hσ

-- The existential theorem uses the same arbitrary-domain CSP semantics and handles empty input.
example (F : CSP (Fin 4) ℕ) (h : F.EdgeInstance) :
    F.Satisfiable sem ↔ ∃ l : F.OccurrenceLabeling Bool, CSP.ValidLabeling sem l ∧ h.Agrees l :=
  h.satisfiable_iff_exists_agrees sem false

example (l : repeated.OccurrenceLabeling Bool) (hc : CSP.ConsistentLabeling l) :
    CSP.reconstruct l false 7 = l second := CSP.reconstruct_variable hc false second
example (l : repeated.OccurrenceLabeling Bool) : CSP.reconstruct l true 99 = true :=
  CSP.reconstruct_of_not_mem _ _ (by decide)

example : ComputableInPolyTime (CSP.incidenceGraph (Rel := Fin 4) (V := ℕ))
    (encCSP (encFinite (Fin 4)) encNat) encGraph :=
  CSP.computableInPolyTime_incidenceGraph _ _
example : ComputableInPolyTime (CSP.occurrences (Rel := Fin 4) (V := ℕ))
    (encCSP (encFinite (Fin 4)) encNat) (encList (CSP.encOccurrenceRecord encNat)) :=
  CSP.computableInPolyTime_occurrences _ _

-- Migrated `OccurrenceRecord` encoding preserves the exact right-nested tuple wire layout.
example {V : Type} (encV : V ↪ List Bool) (c p : ℕ) (v : V) :
    CSP.encOccurrenceRecord encV ⟨c, p, v⟩ =
      encProd encUnary (encProd encUnary encV) (c, (p, v)) :=
  rfl

example (c p v : ℕ) :
    CSP.encOccurrenceRecord encNat ⟨c, p, v⟩ =
      encProd encUnary (encProd encUnary encNat) (c, (p, v)) :=
  rfl

end CslibFrontierTests.CSPOccurrence

end CslibFrontierTests.Merged.CSPOccurrence

namespace CslibFrontierTests.Merged.CSPOccurrenceEnumeration

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Cslib.Complexity.CSP
  Turing.MultiTapeTM

-- Identical constraints and repeated arguments keep distinct records; nullaries add none.
example : (incidenceList ([⟨true, [7, 7]⟩, ⟨true, []⟩, ⟨true, [7, 7]⟩] : CSP Bool ℕ)).map
    Occurrence.record = [⟨0, 0, 7⟩, ⟨0, 1, 7⟩, ⟨2, 0, 7⟩, ⟨2, 1, 7⟩] := by decide

example : (incidenceList ([] : CSP Bool ℕ)).isEmpty = true := by decide

-- Native certificate composition needs no graph or augmenting-walk import.
example : ComputableInPolyTime (fun F : CSP Bool ℕ => F.occurrences.length)
    (encCSP encBool encNat) encUnary := by fun_prop

end CslibFrontierTests.Merged.CSPOccurrenceEnumeration

namespace CslibFrontierTests.Merged.CSPOneHotOrder

namespace CslibFrontierTests.CSPOneHotOrder

open Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.CSP Cslib.Complexity.Graph
open OneHot3

/-- A ternary clause with three separate original variable names. -/
def source : CSP Unit ℕ := [⟨(), [7, 9, 11]⟩]

/-- An actual reverse-ordered rotation at the constraint, with singleton variable fibers. -/
def reverseTable : RotationCertificate := ⟨[0, 5, 2, 1, 4, 3]⟩

example : orderedConstraints source reverseTable = [⟨(), [7, 11, 9]⟩] := by decide +kernel

example : (orderedCertificate source reverseTable).successor = [0, 3, 2, 5, 4, 1] := by
  decide +kernel

example : RotationCertificate.verifyGenusZero (incidenceGraph source) reverseTable = true := by
  decide +kernel

example : verifyRotationCertificate source reverseTable = false := by decide +kernel

example : verifyRotationCertificate (orderedConstraints source reverseTable)
    (orderedCertificate source reverseTable) = true := by decide +kernel

-- The general acceptance proof consumes only the source width and source numerical check.
example : verifyRotationCertificate (orderedConstraints source reverseTable)
    (orderedCertificate source reverseTable) = true := by
  apply verifyRotationCertificate_orderedCertificate
  · simp [source, Cslib.Logic.PL.CSP.WellFormed, arity]
  · decide +kernel

-- A short raw table uses its fixed fallback; evaluation still retains the original assignment.
example : (orderedConstraints [⟨(), []⟩, ⟨(), [7, 7, 7]⟩] ⟨[]⟩).eval sem
    (fun v => v == 7) = false := by decide +kernel

-- Unbounded binary lookup data do not become iteration counts in either native certificate.
example : dartReindex reverseTable (dartReindex reverseTable (2 ^ 250 + 17)) =
    2 ^ 250 + 17 := dartReindex_involutive reverseTable _

end CslibFrontierTests.CSPOneHotOrder

end CslibFrontierTests.Merged.CSPOneHotOrder

namespace CslibFrontierTests.Merged.CSPPrimalRotation

open Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.CSP
open Graph.RotationCertificate

namespace CSPPrimalRotationTests

private abbrev unary : CSP Unit ℕ := [⟨(), [2 ^ 100]⟩]
private abbrev unaryOccurrence : unary.Occurrence := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
private theorem unary_unique (o : unary.Occurrence) : o = unaryOccurrence := by
  rcases o with ⟨i, j⟩
  fin_cases i
  fin_cases j
  rfl
private noncomputable def unaryRotation : Graph.RotationSystem (incidenceGraph unary) :=
  decode _ ⟨[0, 1]⟩ (by decide)
private theorem unary_order : RespectsArgumentOrder unaryRotation :=
  (verifyArgumentOrder_eq_true_iff (by decide)).mp (by decide)

-- Sparse binary names never create unused graph vertices or ranges up to their magnitude.
example : polygonGraph unary = ⟨[0], [(0, 0)]⟩ := by decide
example : (polygonRotation unaryRotation).faceNext (polygonDart unaryOccurrence false) =
    polygonDart unaryOccurrence false := by
  rw [faceNext_polygonDart_false]
  exact congrArg (fun o => polygonDart o false) (unary_unique _)
example : (polygonRotation unaryRotation).faceNext (polygonDart unaryOccurrence true) =
    polygonDart unaryOccurrence true := by
  rw [faceNext_polygonDart_true]
  congr 1
  exact unary_unique _
example : (Quotient.mk _ (polygonDart unaryOccurrence false) :
    (polygonRotation unaryRotation).Face) ≠ Quotient.mk _ (polygonDart unaryOccurrence true) :=
  polygon_edge_faces_distinct unaryRotation unaryOccurrence
example : (polygonRotation unaryRotation).NumericalGenusZero :=
  (numericalGenusZero_polygon_iff unaryRotation unary_order).mpr
    ((verifyEuler_eq_true_iff (by decide)).mp (by decide))

-- The construction depends on actual scopes, regardless of a malformed declared arity.
example : ¬ CSP.WellFormed (fun _ : Unit => 2) unary := by decide

private abbrev repeated : CSP Unit ℕ := [⟨(), [7, 7, 7]⟩]
private noncomputable def repeatedRotation : Graph.RotationSystem (incidenceGraph repeated) :=
  decode _ ⟨[4, 3, 0, 5, 2, 1]⟩ (by decide)
private theorem repeated_order : RespectsArgumentOrder repeatedRotation :=
  (verifyArgumentOrder_eq_true_iff (by decide)).mp (by decide)

-- Three parallel incidence positions become three different listed loops.
example : (incidenceGraph repeated).edges = [(0, 1), (0, 1), (0, 1)] := by decide
example : polygonGraph repeated = ⟨[0], [(0, 0), (0, 0), (0, 0)]⟩ := by decide
example : polygonDart (F := repeated) ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ false ≠
    polygonDart (F := repeated) ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩ false := by decide
example : (polygonRotation repeatedRotation).NumericalGenusZero :=
  (numericalGenusZero_polygon_iff repeatedRotation repeated_order).mpr
    ((verifyEuler_eq_true_iff (by decide)).mp (by decide))

private abbrev identical : CSP Unit ℕ := [⟨(), [7]⟩, ⟨(), [7]⟩]
private noncomputable def identicalRotation : Graph.RotationSystem (incidenceGraph identical) :=
  decode _ ⟨[2, 1, 0, 3]⟩ (by decide)
private theorem identical_order : RespectsArgumentOrder identicalRotation :=
  (verifyArgumentOrder_eq_true_iff (by decide)).mp (by decide)

-- Identical records have distinct indexed black faces.
example : (Quotient.mk _ (polygonDart (F := identical) ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ false) :
    (polygonRotation identicalRotation).Face) ≠
      Quotient.mk _ (polygonDart (F := identical) ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ false) := by
  intro h
  have he := congrArg (polygonFaceEquiv identicalRotation identical_order (by decide)) h
  rw [polygonFaceEquiv_black, polygonFaceEquiv_black] at he
  exact (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj he)

private abbrev disconnected : CSP Unit ℕ := [⟨(), [7]⟩, ⟨(), [2 ^ 100]⟩]
private noncomputable def disconnectedRotation :
    Graph.RotationSystem (incidenceGraph disconnected) :=
  decode _ ⟨[0, 1, 2, 3]⟩ (by decide)
private theorem disconnected_order : RespectsArgumentOrder disconnectedRotation :=
  (verifyArgumentOrder_eq_true_iff (by decide)).mp (by decide)

example : polygonGraph disconnected = ⟨[0, 1], [(0, 0), (1, 1)]⟩ := by decide
example : (polygonRotation disconnectedRotation).NumericalGenusZero :=
  (numericalGenusZero_polygon_iff disconnectedRotation disconnected_order).mpr
    ((verifyEuler_eq_true_iff (by decide)).mp (by decide))
example : ¬ SameComponent (polygonGraph disconnected) 0 1 := by
  rw [← componentBool_eq_true_iff (by decide)]
  decide

-- The two unary face walks admit a connected witness on exactly the two variables.
example : ∃ (G : Graph) (D : Graph.PolygonalDrawing G) (hD : D.IsEmbedding),
    G.vertices = [0, 1] ∧ G.induced.Connected ∧
      Nonempty (PositiveConstraint disconnected ↪ hD.rotation.Face) := by
  have h := (admitsScopeFaceDrawing_iff_ordered_incidence disconnected).mpr
    ⟨disconnectedRotation, (verifyEuler_eq_true_iff (by decide)).mp (by decide), disconnected_order⟩
  rcases (admitsScopeFaceDrawing_iff_connected_or_noVars disconnected).mp h with
    hzero | ⟨G, D, hD, hV, hconn, _, ⟨walks⟩⟩
  · exact ((by decide : disconnected.numVars ≠ 0) hzero).elim
  · exact ⟨G, D, hD, hV, hconn, ⟨walks.faceEmbedding⟩⟩

-- The two scopes have distinct regions and marked sides even with an unused declared variable.
example : ∃ (G : Graph) (D : G.ContinuousDrawing) (_ : D.IsEmbedding),
    G.induced.Connected ∧
      Nonempty (↥({0, 7, 2 ^ 100} : Finset ℕ) ≃ G.vertices.toFinset) ∧
      ∃ (cuts : D.DiskCuts) (walks : ContinuousScopeFaceWalks disconnected cuts)
        (regions : walks.ComplementFaces) (mark : Fin G.edges.length → unitInterval),
        (regions.faces ⟨⟨0, by decide⟩, by decide⟩).val ≠
          (regions.faces ⟨⟨1, by decide⟩, by decide⟩).val ∧
        Nonempty (walks.MarkedBoundarySides regions mark) := by
  have hpoly := (admitsScopeFaceDrawing_iff_ordered_incidence disconnected).mpr
    ⟨disconnectedRotation, (verifyEuler_eq_true_iff (by decide)).mp (by decide), disconnected_order⟩
  have h := (admitsContinuousScopeFaceDrawing_iff disconnected).mpr hpoly
  have cover : ∀ v ∈ disconnected.vars, v ∈ ({0, 7, 2 ^ 100} : Finset ℕ) := by decide
  obtain ⟨w⟩ := (admitsContinuousScopeFaceDrawing_iff_declared disconnected cover).mp h
  have hE : w.graph.edges ≠ [] := by
    intro hnil
    let o : disconnected.Occurrence := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
    simpa only [hnil, List.length_nil, Nat.not_lt_zero] using (w.walks.darts o).1.isLt
  obtain ⟨mark, _, sides⟩ := w.markedSides hE
  refine ⟨w.graph, w.drawing, w.embedding, w.connected (by decide), ⟨w.names⟩,
    w.cuts, w.walks, w.regions, mark, ?_, sides⟩
  intro he
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Subtype.val (w.regions.faces.injective
    (Subtype.ext he)))

private abbrev emptyBody : CSP Unit ℕ := []
private noncomputable def emptyRotation : Graph.RotationSystem (incidenceGraph emptyBody) :=
  decode _ ⟨[]⟩ (by decide)
private theorem empty_order : RespectsArgumentOrder emptyRotation :=
  (verifyArgumentOrder_eq_true_iff (by decide)).mp (by decide)

example : polygonGraph emptyBody = ⟨[], []⟩ := by decide

private abbrev nullaryBody : CSP Unit ℕ := [⟨(), []⟩]

-- The native characterization permits the empty drawing and still evaluates the nullary row.
example : ∃ w : DeclaredContinuousScopeFaceDrawing nullaryBody ∅,
    w.graph.vertices = [] ∧ w.graph.edges = [] ∧
    nullaryBody ∈ OrderedPolygonalCSPSAT (fun _ => 0) (fun _ _ => true) ∧
    nullaryBody ∉ OrderedPolygonalCSPSAT (fun _ => 0) (fun _ _ => false) := by
  have hp : AdmitsScopeFaceDrawing nullaryBody :=
    (admitsScopeFaceDrawing_iff_connected_or_noVars _).mpr (.inl (by decide))
  have hv : nullaryBody.vars.toFinset = ∅ := by simp [CSP.vars]
  have hcover : ∀ v ∈ nullaryBody.vars, v ∈ (∅ : Finset ℕ) := by simp [CSP.vars]
  obtain ⟨w⟩ := (admitsContinuousScopeFaceDrawing_iff_declared nullaryBody hcover).mp
    ((admitsContinuousScopeFaceDrawing_iff nullaryBody).mpr hp)
  have hvertices : w.graph.vertices = [] :=
    (List.toFinset_eq_empty_iff _).mp (Finset.card_eq_zero.mp
      (by simpa using (Fintype.card_congr w.names).symm))
  refine ⟨w, hvertices, ?_, ?_, ?_⟩
  · by_contra he
    let d : w.graph.Dart := (⟨0, List.length_pos_iff.mpr he⟩, false)
    have hd := Graph.RotationSystem.vertex_mem w.endpoints_declared d
    simp only [hvertices, List.not_mem_nil] at hd
  · apply (OrderedPolygonalCSPSAT.mem_iff_continuousScopeFaceDrawing _ _ _).mpr
    exact ⟨hv.symm ▸ ⟨w⟩, by decide, fun _ => false, by decide⟩
  · intro h
    obtain ⟨_, _, σ, hσ⟩ := (OrderedPolygonalCSPSAT.mem_iff_continuousScopeFaceDrawing _ _ _).mp h
    simp [CSP.eval, Constraint.eval] at hσ

-- A singleton declaration also works when even its only variable has no occurrences.
example : ∃ w : DeclaredContinuousScopeFaceDrawing emptyBody {7}, w.graph.induced.Connected := by
  have h : AdmitsScopeFaceDrawing emptyBody :=
    (admitsScopeFaceDrawing_iff_connected_or_noVars _).mpr (.inl (by decide))
  have cover : ∀ v ∈ emptyBody.vars, v ∈ ({7} : Finset ℕ) := by simp [CSP.vars]
  obtain ⟨w⟩ := (admitsContinuousScopeFaceDrawing_iff_declared emptyBody cover).mp
    ((admitsContinuousScopeFaceDrawing_iff emptyBody).mpr h)
  exact ⟨w, w.connected (by decide)⟩

example : (polygonRotation emptyRotation).NumericalGenusZero :=
  (numericalGenusZero_polygon_iff emptyRotation empty_order).mpr
    ((verifyEuler_eq_true_iff (by decide)).mp (by decide))

-- A nullary constraint has no face. The repeated arguments still have their own face darts.
private abbrev mixed : CSP Unit ℕ := [⟨(), [7, 7, 7]⟩, ⟨(), []⟩]
private noncomputable def mixedRotation : Graph.RotationSystem (incidenceGraph mixed) :=
  decode _ ⟨[4, 3, 0, 5, 2, 1]⟩ (by decide)
private theorem mixed_order : RespectsArgumentOrder mixedRotation :=
  (verifyArgumentOrder_eq_true_iff (by decide)).mp (by decide)

example : ∃ (D : Graph.PolygonalDrawing (polygonGraph mixed)) (hD : D.IsEmbedding),
    ∀ o : mixed.Occurrence, hD.rotation.faceNext (polygonDart o false) =
      polygonDart (argumentPermutation mixed o) false :=
  (exists_polygonal_scope_faces_iff mixed).mpr
    ⟨mixedRotation, (verifyEuler_eq_true_iff (by decide)).mp (by decide), mixed_order⟩

private theorem mixed_continuous : AdmitsContinuousScopeFaceDrawing mixed :=
  (admitsContinuousScopeFaceDrawing_iff mixed).mpr
    ((admitsScopeFaceDrawing_iff_ordered_incidence mixed).mpr
      ⟨mixedRotation, (verifyEuler_eq_true_iff (by decide)).mp (by decide), mixed_order⟩)

-- The opposite turn convention retains the three indexed positions of the ternary scope.
example : ∃ (G : Graph) (D : G.ContinuousDrawing) (_ : D.IsEmbedding)
    (cuts : D.DiskCuts) (darts : mixed.Occurrence ↪ G.Dart),
    ∀ o, cuts.IsCounterclockwiseTurn (darts (argumentPermutation mixed o)).reverse
      (darts o).reverse := by
  obtain ⟨G, D, hD, _, cuts, darts, _, turns⟩ :=
    (admitsContinuousScopeFaceDrawing_iff_reverse_turns mixed).mp mixed_continuous
  exact ⟨G, D, hD, cuts, darts, turns⟩

-- Three repeated positions share a vertex. The declaration also includes unused variable 8.
example : ∃ (G : Graph) (D : G.ContinuousDrawing) (_ : D.IsEmbedding),
    G.induced.Connected ∧ G.vertices.toFinset.card = 2 ∧
    ∃ (cuts : D.DiskCuts) (walks : ContinuousScopeFaceWalks mixed cuts),
      Nonempty walks.ComplementFaces ∧ ∀ o p, (walks.darts o).vertex = (walks.darts p).vertex := by
  have cover : ∀ v ∈ mixed.vars, v ∈ ({7, 8} : Finset ℕ) := by simp [CSP.vars]
  obtain ⟨w⟩ := (admitsContinuousScopeFaceDrawing_iff_declared mixed cover).mp mixed_continuous
  refine ⟨w.graph, w.drawing, w.embedding, w.connected (by decide), ?_, w.cuts, w.walks,
    ⟨w.regions⟩, fun o p => (w.walks.vertex_eq_iff o p).mpr ?_⟩
  · simpa using (Fintype.card_congr w.names).symm
  · have ho := o.var_mem
    have hp := p.var_mem
    simp [CSP.vars] at ho hp
    exact ho.trans hp.symm

private abbrev toroidal : CSP Unit ℕ := [⟨(), [0, 1, 2]⟩, ⟨(), [0, 1, 2]⟩]
private abbrev toroidalCertificate : Graph.RotationCertificate :=
  ⟨[6, 3, 8, 5, 10, 1, 0, 9, 2, 11, 4, 7]⟩
private noncomputable def toroidalRotation : Graph.RotationSystem (incidenceGraph toroidal) :=
  decode _ toroidalCertificate (by decide)
private theorem toroidal_order : RespectsArgumentOrder toroidalRotation :=
  (verifyArgumentOrder_eq_true_iff (by decide)).mp (by decide)

-- The theorem preserves a non-spherical rotation; it does not manufacture planarity.
example : ¬ toroidalRotation.NumericalGenusZero := by
  unfold toroidalRotation
  rw [← verifyEuler_eq_true_iff (by decide)]
  decide
example : ¬ (polygonRotation toroidalRotation).NumericalGenusZero := by
  rw [numericalGenusZero_polygon_iff toroidalRotation toroidal_order,
    toroidalRotation, ← verifyEuler_eq_true_iff (by decide)]
  decide

private abbrev facialBody : CSP Bool ℕ := [⟨true, [0, 1]⟩, ⟨false, []⟩]
private abbrev auxiliaryGraph : Graph := ⟨[4, 9, 17, 23], [(4, 9), (17, 23)]⟩

private def auxiliaryRotation : Graph.RotationSystem auxiliaryGraph where
  rotate := Equiv.refl _
  sameCycle_iff := by decide +kernel

private def auxiliaryWalks : ScopeFaceWalks facialBody auxiliaryRotation where
  darts := ⟨fun o => (0, decide (o.pos.val = 1)), by decide +kernel⟩
  vertex_eq_iff := by decide +kernel
  successor := by decide +kernel

-- The binary scope walks both sides of one bridge. The auxiliary edge and the
-- nullary scope have no designated darts. Variable labels differ from the graph labels.
example : facialBody ∈ OrderedPolygonalCSPSAT (fun b => if b then 2 else 0) (fun _ _ => true) := by
  have hG : ∀ v ∈ auxiliaryGraph.incidenceVertices, v ∈ auxiliaryGraph.vertices := by decide
  have hverify := verifyRotation_ofRotation auxiliaryRotation hG
  have hz : auxiliaryRotation.NumericalGenusZero :=
    decode_ofRotation auxiliaryRotation hG ▸
      (verifyEuler_eq_true_iff hverify).mp (by decide)
  obtain ⟨D, hD, hR⟩ := auxiliaryRotation.exists_polygonalDrawing hG hz
  have he : hD.rotation = auxiliaryRotation :=
    Graph.RotationSystem.ext_rotate (Equiv.ext (hD.realizes_rotation.rotate_eq hR))
  exact (OrderedPolygonalCSPSAT.mem_iff_scopeFaceDrawing _ _ _).mpr
    ⟨⟨auxiliaryGraph, D, hD, hG, ⟨he.symm ▸ auxiliaryWalks⟩⟩,
      by decide, fun _ => false, by decide⟩

end CSPPrimalRotationTests

end CslibFrontierTests.Merged.CSPPrimalRotation

namespace CslibFrontierTests.Merged.CSPRotationCertificate

open Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.CSP

namespace CSPRotationCertificateTests

private def ternary : CSP Unit ℕ := [⟨(), [0, 1, 2]⟩]

example : verifyRotationCertificate ternary ⟨[0, 3, 2, 5, 4, 1]⟩ = true := by decide
-- The mirror still has numerical genus zero but reverses the original ternary order.
example : Graph.RotationCertificate.verifyGenusZero (incidenceGraph ternary)
    ⟨[0, 5, 2, 1, 4, 3]⟩ = true := by decide
example : verifyArgumentOrder ternary ⟨[0, 5, 2, 1, 4, 3]⟩ = false := by decide
example : verifyRotationCertificate ternary ⟨[0, 5, 2, 1, 4, 3]⟩ = false := by decide

-- The three arguments of one variable remain three parallel incidence edges.
example : verifyRotationCertificate ([⟨(), [7, 7, 7]⟩] : CSP Unit ℕ)
    ⟨[4, 3, 0, 5, 2, 1]⟩ = true := by decide
example : argumentPositions ([⟨(), [7, 7, 7]⟩] : CSP Unit ℕ) =
    [(0, 0), (0, 1), (0, 2)] := by decide

-- The nullary constraint is isolated, while the repeated ternary scope has three ports.
private def repeatedWithNullary : CSP Unit ℕ := [⟨(), []⟩, ⟨(), [7, 7, 7]⟩]

example : ∃ (D : Graph.ContinuousDrawing (incidenceGraph repeatedWithNullary))
    (_ : D.IsEmbedding) (cuts : D.DiskCuts), RespectsArgumentOrderAtCuts cuts := by
  apply (exists_bounded_rotationCertificate_iff_exists_ordered_diskCuts repeatedWithNullary).mp
  exact ⟨⟨[4, 3, 0, 5, 2, 1]⟩, by decide, by decide⟩

-- Identical constraint records remain distinct constraint vertices.
example : verifyRotationCertificate ([⟨(), [7]⟩, ⟨(), [7]⟩] : CSP Unit ℕ)
    ⟨[2, 1, 0, 3]⟩ = true := by decide

-- Nullaries have no ports; the order verifier does not test satisfiability.
example : verifyRotationCertificate ([⟨(), []⟩] : CSP Unit ℕ) ⟨[]⟩ = true := by decide
example : verifyRotationCertificate ([⟨false, []⟩] : CSP Bool ℕ) ⟨[]⟩ = true := by decide
example : verifyArgumentOrder ([⟨(), []⟩, ⟨(), [2 ^ 100]⟩] : CSP Unit ℕ)
    ⟨[0, 1]⟩ = true := by decide
example : verifyRotationCertificate ([⟨(), []⟩, ⟨(), [2 ^ 100]⟩] : CSP Unit ℕ)
    ⟨[0, 1]⟩ = true := by decide

-- Malformed successor tables are rejected before any mathematical decoder is available.
example : verifyRotationCertificate ternary ⟨[0, 3, 2, 5, 4]⟩ = false := by decide
example : verifyRotationCertificate ternary ⟨[0, 3, 2, 5, 4, 2 ^ 100]⟩ = false := by decide

end CSPRotationCertificateTests

end CslibFrontierTests.Merged.CSPRotationCertificate

namespace CslibFrontierTests.Merged.CSPRotationRelabel

namespace CslibFrontierTests.CSPRotationRelabel

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open Cslib.Complexity.CSP

-- The renamed statement still applies directly to the original literal occurrence mapper.
example {Rel V W : Type} (F : CSP Rel V) (f : V → W) :
    (F.relabel f).occurrences = F.occurrences.map (fun r => ⟨r.constraint, r.pos, f r.var⟩) :=
  CSP.occurrences_relabel F f

private def rename (n : ℕ) : ℕ := if n = 7 then 11 else 10
private def F : CSP Unit ℕ := [⟨(), [2, 7, 2]⟩, ⟨(), []⟩]
private def φ : CNF ℕ := [[(2, true), (7, false), (2, false)], []]

private theorem usedInjection : Set.InjOn rename {v | v ∈ F.vars} := by
  intro x hx y hy
  simp only [Set.mem_ofPred_eq, F, CSP.vars, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp [rename]

example : incidenceGraph (F.relabel rename) = incidenceGraph F :=
  incidenceGraph_relabel_of_injOn _ _ usedInjection

example : verifyRotationCertificate (F.relabel rename) ⟨[4, 3, 2, 5, 0, 1]⟩ = true := by
  rw [verifyRotationCertificate_relabel_of_injOn F rename usedInjection]
  decide +kernel

example : (φ.relabel rename).distinctVars = φ.distinctVars.map rename :=
  CNF.distinctVars_relabel_of_injOn _ _ usedInjection

example : φ.compact.distinctVars = φ.distinctVars.map φ.vars.idxOf :=
  CNF.distinctVars_compact _

end CslibFrontierTests.CSPRotationRelabel

end CslibFrontierTests.Merged.CSPRotationRelabel

namespace CslibFrontierTests.Merged.CSPRotationSystem

open Cslib.Complexity Cslib.Logic.PL
open Cslib.Complexity.CSP

private abbrev star : CSP Unit ℕ := [⟨(), [10, 20, 30]⟩]

private def starRotate : Equiv.Perm (Graph.Dart (incidenceGraph star)) where
  toFun d := (if d.2 then finRotate _ d.1 else d.1, d.2)
  invFun d := (if d.2 then (finRotate _).symm d.1 else d.1, d.2)
  left_inv := by
    rintro ⟨i, b⟩
    cases b
    · rfl
    · exact Prod.ext ((finRotate _).symm_apply_apply i) rfl
  right_inv := by
    rintro ⟨i, b⟩
    cases b
    · rfl
    · exact Prod.ext ((finRotate _).apply_symm_apply i) rfl

private def starRotation : Graph.RotationSystem (incidenceGraph star) where
  rotate := starRotate
  sameCycle_iff := by decide

example : RespectsArgumentOrder starRotation := by
  unfold RespectsArgumentOrder
  decide

-- Mirroring the rotation reverses the three argument ports, which is a different order.
example : ¬ RespectsArgumentOrder starRotation.mirror := by
  unfold RespectsArgumentOrder
  decide

example : argumentSuccessor (F := star) ⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩ =
    ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ := by decide

private abbrev repeated : CSP Unit ℕ := [⟨(), [7, 7, 9]⟩]

example : CSP.Occurrence.var (F := repeated) ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ =
    (argumentSuccessor (F := repeated) ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩).var := by decide

example : incidenceDart (F := repeated) ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ true ≠
    incidenceDart (F := repeated) ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩ true := by decide

example (r : Graph.RotationSystem (incidenceGraph ([⟨(), []⟩] : CSP Unit ℕ))) :
    RespectsArgumentOrder r := by
  rintro ⟨i, j⟩
  have hi : i.val = 0 := by
    have h := i.isLt
    change i.val < 1 at h
    omega
  have he : i = ⟨0, by decide⟩ := Fin.ext hi
  cases he
  exact j.elim0

end CslibFrontierTests.Merged.CSPRotationSystem
