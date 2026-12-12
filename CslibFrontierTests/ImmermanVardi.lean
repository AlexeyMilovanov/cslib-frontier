/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.ImmermanVardi
import CslibFrontier.Computability.Complexity.ImmermanVardi.Tableau.Acceptance
import CslibFrontier.Logics.FirstOrder.Encoding.PolyTime
import CslibFrontier.Tactic.FOOperator

/-! # Immerman–Vardi native queries, positive tableaux, and uniform LFP synthesis -/

namespace CslibFrontierTests.ImmermanVardi

open FirstOrder Language Turing Turing.MultiTapeTM
open Cslib.Logic Cslib.Logic.FO Cslib.Complexity Cslib.Complexity.ImmermanVardi.Tableau

section Queries

variable {L : Language} [L.IsRelational] (v : Vocabulary L)

-- Empty query and universal query (requiring shape + `2 ≤ n` guard via `fun_prop`).
example : ∃ φ : LFP.Formula (Ordered.language L) [] Empty,
    ∀ M : Ordered.Structure L, ¬ φ.Realize (M := M) ScopedEnv.empty Empty.elim := by
  have hP : Ordered.Query.encodedLanguage (∅ : Ordered.Query L) v ∈ P encStructure :=
    ⟨fun _ => false, ComputableInPolyTime.const false,
      fun a => by simp [Ordered.Query.encodedLanguage]⟩
  obtain ⟨φ, hφ⟩ := Ordered.LFPDefinable.of_encodedLanguage_mem_P v hP
  exact ⟨φ, fun M h => (hφ M).mpr h⟩

example : ∃ φ : LFP.Formula (Ordered.language L) [] Empty,
    ∀ M : Ordered.Structure L, φ.Realize (M := M) ScopedEnv.empty Empty.elim := by
  have hP : Ordered.Query.encodedLanguage (Set.univ : Ordered.Query L) v ∈ P encStructure := by
    refine ⟨fun a => v.checkShape a && decide (2 ≤ a.card), by fun_prop, ?_⟩
    intro a; simp [Ordered.Query.encodedLanguage, Vocabulary.checkShape_eq_true_iff]
  obtain ⟨φ, hφ⟩ := Ordered.LFPDefinable.of_encodedLanguage_mem_P v hP
  exact ⟨φ, fun M => (hφ M).mp (Set.mem_univ M)⟩

end Queries

private def vocabulary : Vocabulary Language.empty where
  count := 0
  symbol := Equiv.equivOfIsEmpty _ _

private def input : EncodedStructure := ⟨2, []⟩
private theorem wellFormed : vocabulary.WellFormed input := by decide +kernel
private instance : Fact (2 ≤ 8) := ⟨by decide⟩
private instance : vocabulary.powerLanguage.Structure (Fin 8) := vocabulary.powerStructure input 8

-- Endmarker / data-bit / padding classification on input positions `0..7`.
example : (vocabulary.inputSymbol none).Realize ![(0 : Fin 8)] ∧
    (vocabulary.inputSymbol (some true)).Realize ![(1 : Fin 8)] ∧
    (vocabulary.inputSymbol (some false)).Realize ![(5 : Fin 8)] ∧
    (vocabulary.inputSymbol none).Realize ![(6 : Fin 8)] ∧
    (vocabulary.inputSymbol none).Realize ![(7 : Fin 8)] ∧
    ¬ (vocabulary.inputSymbol none).Realize ![(5 : Fin 8)] ∧
    ¬ (vocabulary.inputSymbol (some true)).Realize ![(0 : Fin 8)] ∧
    ¬ (vocabulary.inputSymbol (some false)).Realize ![(6 : Fin 8)] := by
  repeat rw [vocabulary.realize_inputSymbol wellFormed (by decide)]
  decide

/-! ### Positive tableaux and uniform LFP synthesis -/

local instance {M : Type} : Language.empty.Structure M := Language.emptyStructure

private def answer (b : Bool) : MultiTapeTM 0 Bool Unit :=
  ofTr () fun _ _ _ => ⟨0, Fin.elim0, some b, none⟩

private theorem answer_one (b : Bool) (input : List Bool) :
    ((answer b).runFrom ((answer b).initCfg input) 1).Halted ∧
      ((answer b).runFrom ((answer b).initCfg input) 1).output = [b] := by
  rw [runFrom_one, step_of_state (q := ()) rfl]
  simp [answer, tr_ofTr, Cfg.Halted, Action.apply_state, Action.apply_output]

example (b : Bool) :
    (traceRow (m := 0) (State := Unit) (traceStep (B := 8) (answer b) []).lfp
      1 (.out (.one true)) 0 ↔ b = true) ∧
    ¬ traceRow (m := 0) (State := Unit) (traceStep (B := 8) (answer b) []).lfp
      0 (.state none) 0 := by
  refine ⟨?_, ?_⟩
  · rw [traceRow_lfp (answer b) [] (by decide) (by decide)]
    change OutView.ofList ((answer b).runFrom ((answer b).initCfg []) 1).output = .one true ↔ _
    rw [(answer_one b []).2]; simp [OutView.ofList]
  · rw [traceRow_lfp (answer b) [] (by decide) (by decide)]
    simp [row, Tag.feature, Feature.Holds, runFrom]

-- Signed zero boundary: `+0` and `-0` are the same cell, not an `elsewhere` witness.
example : ¬ elsewhere (B := 3) (State := Unit)
    (fun q b => q = Tag.head (m := 1) 0 false ∧ b = 0) 0 true 0 := by
  simp [elsewhere]

private def emptyInputFormula : Option Bool →
    (Ordered.language Language.empty).Formula (Fin 1)
  | none => ⊤
  | some _ => ⊥

private abbrev LargeSize := {n : ℕ // 8 ≤ n}
local instance (i : LargeSize) : Fact (2 ≤ i.val) := ⟨by have := i.property; omega⟩

example (b : Bool) :
    ∃ φ : LFP.Formula (Ordered.language Language.empty) [] Empty,
      ∀ i : LargeSize, φ.Realize (M := Fin i.val) ScopedEnv.empty
        (fun e => nomatch e) ↔ b = true := by
  obtain ⟨φ, hφ⟩ := exists_acceptance_sentence (size := fun i : LargeSize => i.val)
    (answer b) (fun _ => []) emptyInputFormula
    (by intro i s a; cases s <;> simp [emptyInputFormula, inputAt])
    (by intro i; have := i.property; simp only [List.length_nil]; omega)
    (by intro i; exact (by decide : Fintype.card (Tag 0 Unit) ≤ 8).trans i.property)
  refine ⟨φ, fun i => (hφ i).trans ?_⟩
  have hrun := runFrom_eq_of_halt (answer b) ((answer b).initCfg [])
    (show 1 ≤ i.val - 1 by have := i.property; omega) (answer_one b []).1
  rw [hrun, (answer_one b []).2]
  simp only [List.cons.injEq, and_true]
  exact ⟨And.right, fun hb => ⟨(answer_one b []).1, hb⟩⟩

-- `fo_definable` tactic test on finite transition-table choices.
example : Operator.PolarityDefinable (L := Language.empty) LFP.policy
    (Γ := []) (fun r => nomatch r) true (fun i : LargeSize => Fin i.val)
    (fun _ => LFP.interpretation) (fun _ => ScopedEnv.empty)
    (fun _ (v : Bool → _) => ∃ q : Fin 3, q = 1 ∧ v false = v true) := by
  fo_definable

end CslibFrontierTests.ImmermanVardi
