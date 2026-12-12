/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.PCP.WrappedDeBruijnCNF
import CslibFrontier.Computability.Complexity.Problems.CircuitSAT
import CslibFrontier.Computability.PCP.WrappedDeBruijnSwitchSchedule

/-!
# SAT clauses on the selected wrapped de Bruijn graph

Apply the SAT circuit port assignment, route it on the selected padded clock, and impose the
gate equations and true-output constraint as successor-supported CNF clauses.

## Main results

* `Cslib.PCP.exists_wrappedDeBruijnCNF_of_SAT`: every CNF has an equisatisfiable clause list
  on the verifier's selected graph, with a clause bound linear in the label budget times
  the layer request. This is the semantic placement step for #8457.
-/

public section

namespace Cslib.PCP

open Cslib.Complexity Cslib.Logic.PL

/-- Place the circuit of a formula on the verifier's selected wrapped de Bruijn clock.
The labels use `⌈log₂ labels⌉` bits, and the request allows the full square routing segment
and the final gate layer. The resulting clauses are equisatisfiable with the original CNF.
This existential placement provides a clause bound in the circuit label budget and the
layer request. -/
theorem exists_wrappedDeBruijnCNF_of_SAT (φ : CNF ℕ) :
    let labels := 5 * (φ.vars.length + (3 * (φ.vars.length + φ.length) + 3))
    let w := Nat.clog 2 labels
    let layers := (w + 2) ^ 2 + 2
    ∃ clauses : List (WrappedDeBruijnClause (w + 1) (wrappedDeBruijnClockOrder layers)),
      clauses.length ≤ 128 * labels * layers + 8 ∧
        ((wrappedDeBruijnCNFOfClauses clauses).Satisfiable ↔ φ ∈ SAT) := by
  intro labels w layers
  have hrequest : 2 ≤ layers := by
    dsimp only [layers]
    omega
  obtain ⟨_, _, g, _, _, horder, hlo, hhi, _⟩ := wrappedDeBruijnClockTail_spec layers
  rw [horder, max_eq_left hrequest] at hlo hhi
  have hroute : (w + 2) ^ 2 + 1 ≤ wrappedDeBruijnClockOrder layers := Nat.le_of_succ_le_succ hlo
  obtain ⟨gate, supply, output, hports⟩ := Cslib.Complexity.SAT.exists_wordGatePorts φ
  obtain ⟨clauses, hlength, hcolor⟩ := exists_wrappedDeBruijnCNF_gatePorts gate supply output hroute
  have hlabels : 1 ≤ labels := by
    dsimp only [labels]
    omega
  have hcard := (wrappedDeBruijnGatePlacement_size labels (wrappedDeBruijnClockOrder layers)).2
  rw [max_eq_left hlabels] at hcard
  have hbound : clauses.length ≤ 128 * labels * layers + 8 := calc
    clauses.length ≤ _ := hlength
    _ ≤ (8 * labels * (2 * layers) + 1) * 8 :=
      Nat.mul_le_mul_right 8 (Nat.add_le_add_right
        (hcard.trans (Nat.mul_le_mul_left (8 * labels) hhi.le)) 1)
    _ = 128 * labels * layers + 8 := by ring
  refine ⟨clauses, hbound, ?_⟩
  rw [← hports]
  constructor
  · rintro ⟨color, htrue⟩
    let val g := color (wrappedDeBruijnGateWord w g, Fin.last _)
    obtain ⟨heqs, hout⟩ := (hcolor val).mp ⟨color, fun _ => rfl, htrue⟩
    exact ⟨val, hout, heqs⟩
  · rintro ⟨val, hout, heqs⟩
    obtain ⟨color, _, htrue⟩ := (hcolor val).mpr ⟨heqs, hout⟩
    exact ⟨color, htrue⟩

end Cslib.PCP
