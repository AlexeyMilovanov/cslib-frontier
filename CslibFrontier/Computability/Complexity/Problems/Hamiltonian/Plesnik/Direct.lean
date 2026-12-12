/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Base
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Occurrences

/-!
# Consistency constraints for the host stations

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikDirect.lean.
-/

public section

namespace Cslib.Complexity.Plesnik.Base

variable {m n r : ℕ}
open SlotGraph Layout

/-- The coupling that forces the two signs of a variable to have opposite selections. -/
@[expose] def variableLink (x : Fin n) : Coupling (Branch m r n) :=
  ((.variable x true, false), (.variable x false, false))

/-- The coupling that forces opposite selections at the two spare branches. -/
@[expose] def spareLink : Coupling (Branch m r n) := ((.spare true, false), (.spare false, false))

theorem occurrences_all (F : Formula n) (o : Occurrence F) : o ∈ occurrences F := by
  exact List.mem_flatMap.mpr ⟨o.1, List.mem_finRange o.1,
    List.mem_map.mpr ⟨o.2, List.mem_finRange o.2, rfl⟩⟩

/-- Each occurrence has the same selection as its signed variable branch. -/
@[expose] def LiteralConsistency (F : Formula n) (p : Branch F.length r n → Bool) : Prop :=
  ∀ o : Occurrence F, p (.literal o.1 o.2) = p (.variable (target F o).1 (target F o).2)

/-- Each variable's two signed branches and the two spare branches have opposite selections. -/
@[expose] def VarConsistency (p : Branch m r n → Bool) : Prop :=
  (∀ x, p (.variable x true) ≠ p (.variable x false)) ∧ p (.spare true) ≠ p (.spare false)

theorem variable_link_iff (p : Branch m r n → Bool) (x : Fin n) :
    agrees p (variableLink x) ↔ p (.variable x true) ≠ p (.variable x false) := by
  dsimp [agrees, selected, variableLink]
  cases p (.variable x true) <;> cases p (.variable x false) <;> decide

theorem spare_link_iff (p : Branch m r n → Bool) :
    agrees p spareLink ↔ p (.spare true) ≠ p (.spare false) := by
  dsimp [agrees, selected, spareLink]
  cases p (.spare true) <;> cases p (.spare false) <;> decide

theorem formula_modes (F : Formula n) (r : Nat) :
    (∃ p : Branch F.length r n → Bool, ClausesHold p ∧ LiteralConsistency F p ∧ VarConsistency p) ↔
      ∃ v, satisfies v F := by
  constructor
  · rintro ⟨p, nonzero, links, opposite, _⟩
    refine ⟨fun x => p (.variable x true),?_⟩
    intro C mem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp mem
    let k : Fin F.length := ⟨j, hj⟩
    obtain ⟨i, yes⟩ := nonzero k
    let l := F[j] i
    have lit : p (.variable l.1 l.2) = true := (links (k, i)).symm.trans yes
    have diff := opposite l.1
    refine ⟨i,?_⟩
    change p (.variable l.1 true) = l.2
    cases s : l.2 <;> cases a : p (.variable l.1 true) <;> cases b : p (.variable l.1 false) <;>
      simp_all
  · rintro ⟨v, yes⟩
    let p : Branch F.length r n → Bool
      | .literal j i => v (F[j.val] i).1 == (F[j.val] i).2
      | .relay _ => false
      | .variable x s => v x == s
      | .spare s => s
    refine ⟨p,?_, fun _ => rfl, fun x => ?_, by change true ≠ false; decide⟩
    · intro j
      obtain ⟨i, h⟩ := yes F[j.val] (List.getElem_mem _)
      exact ⟨i, beq_iff_eq.mpr h⟩
    · change (v x == true) ≠ (v x == false)
      cases v x <;> decide

end Cslib.Complexity.Plesnik.Base
