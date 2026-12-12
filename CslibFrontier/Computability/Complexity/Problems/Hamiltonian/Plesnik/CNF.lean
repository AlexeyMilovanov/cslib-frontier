/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Undirected
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Graph
import CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT
import CslibFrontier.Logics.Propositional.CNF.Compact

/-!
# Width-three CNF inputs to the routed Hamiltonian construction

Pad the nonempty short clauses using the existing exact-three reduction.
Variables are numbered by their first position among the occurrences, so the construction
depends on how many literals are present and is independent of the magnitude of a binary
variable name. A malformed formula maps to the output for a fixed inconsistent formula.
-/

public section

namespace Cslib.Complexity.Plesnik

open Cslib.Logic.PL

private theorem compact_width (φ : CNF ℕ) (h : ∀ c ∈ φ, c.length = 3) :
    ∀ c ∈ φ.compact, c.length = 3 := by
  intro c hc
  have hmem := List.mem_map_of_mem (f := List.length) hc
  rw [CNF.map_length_compact] at hmem
  obtain ⟨d, hd, heq⟩ := List.mem_map.mp hmem
  exact heq.symm.trans (h d hd)

private def indexedLiteral (φ : CNF ℕ) (c : Logic.PL.Clause ℕ) (hc : c ∈ φ.compact)
    (i : Fin c.length) : Literal φ.vars.length :=
  let l := c[i.val]
  (⟨l.1, CNF.mem_vars_compact_lt φ (CNF.mem_vars.mpr ⟨c, hc, l.2, List.getElem_mem i.isLt⟩)⟩,
    l.2)

private def indexedFormula (φ : CNF ℕ) (h : ∀ c ∈ φ, c.length = 3) :
    Formula φ.vars.length :=
  φ.compact.attach.map fun c i =>
    indexedLiteral φ c.val c.property (Fin.cast (compact_width φ h c.val c.property).symm i)

private theorem indexedFormula_sat_iff (φ : CNF ℕ) (h : ∀ c ∈ φ, c.length = 3) :
    (∃ x, satisfies x (indexedFormula φ h)) ↔ φ.Satisfiable := by
  rw [← CNF.satisfiable_compact]
  constructor
  · rintro ⟨x, hx⟩
    let σ (v : ℕ) : Bool := if hv : v < φ.vars.length then x ⟨v, hv⟩ else false
    refine ⟨σ, (CNF.eval_eq_true_iff _ _).mpr ?_⟩
    intro c hc
    obtain ⟨i, hi⟩ := hx _ (List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩)
    let j := Fin.cast (compact_width φ h c hc).symm i
    let l := indexedLiteral φ c hc j
    have hσ : σ c[j.val].1 = x l.1 := dite_eq_left l.1.isLt
    exact (Logic.PL.Clause.eval_eq_true_iff _ _).mpr
      ⟨c[j.val], List.getElem_mem j.isLt, hσ.trans hi⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨fun i => σ i.val, ?_⟩
    intro t ht
    obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp ht
    obtain ⟨l, hl, hs⟩ := (Logic.PL.Clause.eval_eq_true_iff _ _).mp
      ((CNF.eval_eq_true_iff _ _).mp hσ c hc)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
    refine ⟨Fin.cast (compact_width φ h c hc) ⟨i, hi⟩, ?_⟩
    simpa only [indexedLiteral, Fin.val_cast] using hs

private def reject : Formula 1 := [fun _ => (0, true), fun _ => (0, false)]

private theorem reject_unsat : ¬∃ x, satisfies x reject := by
  rintro ⟨x, hx⟩
  obtain ⟨_, ht⟩ := hx (fun _ => (0, true)) (by simp [reject])
  obtain ⟨_, hf⟩ := hx (fun _ => (0, false)) (by simp [reject])
  have h : true = false := ht.symm.trans hf
  cases h

/-- The routed directed Hamiltonian-cycle instance of a width-three CNF formula. -/
def reduce (φ : CNF ℕ) : Graph :=
  let pad := toExactThreeSAT φ
  if h : ∀ c ∈ pad, c.length = 3 then
    Layout.directedGraph (indexedFormula pad h)
  else Layout.directedGraph reject

/-- The CNF reduction always emits a routed fixed-width graph, including on rejection. -/
theorem reduce_eq_directedGraph (φ : CNF ℕ) : ∃ (n : Nat) (F : Formula n),
    reduce φ = Layout.directedGraph F := by
  unfold reduce
  dsimp only
  split_ifs <;> exact ⟨_, _, rfl⟩

/-- The directed routing preserves the answer of the native width-three SAT language. -/
theorem reduce_mem_iff (φ : CNF ℕ) : reduce φ ∈ DirHamCycle ↔ φ ∈ ThreeSAT := by
  rw [← mem_ExactThreeSAT_toExactThreeSAT_iff]
  unfold reduce
  dsimp only
  split_ifs with h
  · rw [Layout.directedGraph_mem_iff, indexedFormula_sat_iff]
    exact ⟨fun hs => ⟨h, hs⟩, fun hs => hs.2⟩
  · rw [Layout.directedGraph_mem_iff]
    exact iff_of_false reject_unsat (fun hs => h hs.1)

/-- The same CNF reduces to the undirected Hamiltonian-cycle language via the vertex split. -/
theorem split_reduce_mem_iff (φ : CNF ℕ) : (reduce φ).split ∈ HamCycle ↔ φ ∈ ThreeSAT :=
  (Graph.split_mem_HamCycle_iff _).trans (reduce_mem_iff φ)

/-- The explicit directed output has quadratically many vertices in the source clause count.
This includes the fixed rejection case. -/
theorem reduce_vertices_le (φ : CNF ℕ) :
    (reduce φ).vertices.length ≤ 1044 * φ.length ^ 2 + 546 * φ.length + 5028 := by
  unfold reduce
  dsimp only
  split_ifs with h
  · have hvars := CNF.length_vars_le_mul_length (fun c hc => (h c hc).le)
    have hn : (toExactThreeSAT φ).length = φ.length := by simp [toExactThreeSAT]
    have hm : (indexedFormula (toExactThreeSAT φ) h).length = φ.length := by
      simp [indexedFormula, hn]
    have hb := Layout.directedGraph_vertices_le (indexedFormula (toExactThreeSAT φ) h)
    rw [hm] at hb
    rw [hn] at hvars
    omega
  · have hb := Layout.directedGraph_vertices_le reject
    change _ ≤ 5028 at hb
    omega

/-- Arc counts remain linear in the directed output's vertex count. -/
theorem reduce_arcs_le (φ : CNF ℕ) :
    (reduce φ).edges.length ≤ 2 * (reduce φ).vertices.length := by
  unfold reduce
  dsimp only
  split_ifs <;> exact Layout.directedGraph_edges_le _

/-- The undirected graph also has a quadratic vertex and edge bound. -/
theorem split_reduce_size_le (φ : CNF ℕ) :
    (reduce φ).split.vertices.length + (reduce φ).split.edges.length ≤
      7 * (1044 * φ.length ^ 2 + 546 * φ.length + 5028) := by
  have hvertices := reduce_vertices_le φ
  have harcs := reduce_arcs_le φ
  rw [Graph.length_split_fst, Graph.length_split_snd]
  omega

private example : (reduce [[(1000, true), (1000, true)]]).split ∈ HamCycle := by
  apply (split_reduce_mem_iff _).2
  exact ⟨by decide, fun _ => true, by decide⟩

private example : reduce [[]] ∉ DirHamCycle := by
  rw [reduce_mem_iff]
  rintro ⟨_, σ, hσ⟩
  simp [CNF.eval, Clause.eval] at hσ

end Cslib.Complexity.Plesnik
