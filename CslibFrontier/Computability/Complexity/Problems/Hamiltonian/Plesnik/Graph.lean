/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Size
import Mathlib.Tactic.Ring

/-!
# Hamiltonicity and size of the Plesník construction

The numbered graph from Luka Uljaj's formalization of Plesník's construction is exported
as a listed graph. The undirected version uses the existing three-vertex split.
See [Plesnik1979, §2, Figures 2, 4 and 5] and [Uljaj2026RollingDie].

The theorems here establish the Hamiltonian-cycle equivalences and size estimates.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

variable {k n : ℕ} {A : Type}

open SlotGraph

private def listed (g : SlotGraph (Fin k)) : Graph where
  vertices := (List.finRange k).map Fin.val
  edges := (arcs g).map fun ((u, _), v) => (u.val, v.val)

private theorem mem_listed_arc {g : SlotGraph (Fin k)} {u v : Fin k} :
    (u.val, v.val) ∈ (listed g).edges ↔ g.adj u v := by
  constructor
  · intro h
    obtain ⟨⟨⟨a, b⟩, c⟩, he, e⟩ := List.mem_map.mp h
    have eu : a = u := Fin.ext (congrArg Prod.fst e)
    have ev : c = v := Fin.ext (congrArg Prod.snd e)
    subst a
    subst c
    exact ⟨b, (mem_arcs _ _ _ _).mp he⟩
  · rintro ⟨b, hb⟩
    exact List.mem_map.mpr ⟨((u, b), v), (mem_arcs _ _ _ _).mpr hb, rfl⟩

private theorem mem_listed_vertex {g : SlotGraph (Fin k)} {v : Nat} :
    v ∈ (listed g).vertices ↔ v < k := by
  constructor
  · rintro h
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
    exact a.isLt
  · intro hv
    exact List.mem_map.mpr ⟨⟨v, hv⟩, List.mem_finRange _, rfl⟩

private theorem tourSteps_iff_isChain {D : A → A → Prop} {r u : A} {xs : List A} :
    Tour.TourSteps D r u xs ↔ (u :: (xs ++ [r])).IsChain D := by
  induction xs generalizing u with
  | nil =>
    simp only [List.nil_append, List.isChain_cons_cons,
      List.isChain_singleton, and_true]
    exact ⟨fun h => by cases h with | close he => exact he, Tour.TourSteps.close⟩
  | cons a as ih =>
    simp only [List.cons_append, List.isChain_cons_cons]
    exact ⟨fun h => by cases h with | hop he hs => exact ⟨he, ih.mp hs⟩,
      fun ⟨he, hs⟩ => Tour.TourSteps.hop he (ih.mpr hs)⟩

private theorem listed_mem_iff (g : SlotGraph (Fin k)) :
    listed g ∈ DirHamCycle ↔ Tour.HamiltonianCycle g.adj g.root := by
  constructor
  · rintro ⟨q, hnd, hcov, -, hcycle⟩
    obtain ⟨rest, hrotate, hnodup, hmem⟩ :=
      Graph.exists_rotated_cons ((hcov _).mpr (mem_listed_vertex.mpr g.root.isLt))
    rw [hrotate, Cycle.chain_coe_cons] at hcycle
    let decode (v : Nat) : Fin k := ⟨v % k, Nat.mod_lt _ (Nat.zero_lt_of_lt g.root.isLt)⟩
    have roundTrip (v : Fin k) : decode v.val = v :=
      Fin.ext (Nat.mod_eq_of_lt v.isLt)
    have hdecode {u v : Nat} (he : (u, v) ∈ (listed g).edges) :
        g.adj (decode u) (decode v) := by
      obtain ⟨⟨⟨a, b⟩, c⟩, ha, e⟩ := List.mem_map.mp he
      obtain ⟨eu, ev⟩ := Prod.mk.inj e
      rw [← eu, ← ev, roundTrip, roundTrip]
      exact ⟨b, (mem_arcs _ _ _ _).mp ha⟩
    refine ⟨rest.map decode, tourSteps_iff_isChain.mpr ?_, ?_, fun v => ?_⟩
    · have hc := List.isChain_map_of_isChain decode (fun _ _ => hdecode) hcycle
      simpa only [List.map_append, List.map_cons, List.map_nil, roundTrip] using hc
    · apply List.Nodup.of_map Fin.val
      have hmap : (rest.map decode).map Fin.val = rest := by
        rw [List.map_map]
        conv_rhs => rw [← List.map_id rest]
        apply List.map_congr_left
        intro v hv
        apply Nat.mod_eq_of_lt
        exact mem_listed_vertex.mp ((hcov _).mp ((hmem _).mp (List.mem_cons_of_mem _ hv)))
      rw [List.map_cons, hmap, hnodup]
      exact hnd
    · have hv := (hmem v.val).mpr ((hcov _).mpr (mem_listed_vertex.mpr v.isLt))
      have hh := List.mem_map.mpr ⟨v.val, hv, roundTrip v⟩
      simpa only [List.map_cons, roundTrip] using hh
  · rintro ⟨rest, hsteps, hnd, hcov⟩
    refine ⟨(g.root :: rest).map Fin.val, hnd.map (f := Fin.val) (fun {_ _} h => Fin.ext h),
      fun v => ?_, by simp, ?_⟩
    · rw [mem_listed_vertex]
      constructor
      · intro h
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
        exact a.isLt
      · intro hv
        exact List.mem_map.mpr ⟨⟨v, hv⟩, hcov _, rfl⟩
    · rw [List.map_cons, Cycle.chain_coe_cons]
      have hm := List.isChain_map_of_isChain (S := fun u v => (u, v) ∈ (listed g).edges) Fin.val
        (fun _ _ => mem_listed_arc.mpr) (tourSteps_iff_isChain.mp hsteps)
      simpa only [List.map_append, List.map_cons, List.map_nil] using hm

/-- The directed graph of the routed construction, with ordinal vertex labels. -/
def directedGraph (F : Formula n) : Graph := listed (numberedGraph F)

/-- The routed graph lists all of its ordinal labels in order. -/
theorem directedGraph_vertices (F : Formula n) :
    (directedGraph F).vertices = (List.finRange (numbering F).size).map Fin.val := by
  simp only [directedGraph, listed]

/-- The routed graph lists the enabled numbered slots in order, retaining parallel arcs. -/
theorem directedGraph_edges (F : Formula n) :
    (directedGraph F).edges = (arcs (numberedGraph F)).map fun ((u, _), v) => (u.val, v.val) := by
  simp only [directedGraph, listed]

/-- The routed graph has a directed Hamiltonian cycle exactly for satisfiable formulas. -/
theorem directedGraph_mem_iff (F : Formula n) :
    directedGraph F ∈ DirHamCycle ↔ ∃ v, satisfies v F :=
  (listed_mem_iff _).trans (numbered_hamiltonian F)

/-- A quadratic bound on the directed output's vertex count, linear in the number of variables
when the number of clauses is fixed. -/
theorem directedGraph_vertices_le (F : Formula n) :
    (directedGraph F).vertices.length ≤ 1044 * F.length ^ 2 + 366 * F.length + 60 * n + 60 := by
  calc
    _ ≤ vertexBound n F.length := by
      simpa [directedGraph, listed] using numbered_vertex_bound F
    _ = _ := by unfold vertexBound; ring

/-- The edge list has length at most twice the vertex list length. -/
theorem directedGraph_edges_le (F : Formula n) :
    (directedGraph F).edges.length ≤ 2 * (directedGraph F).vertices.length := by
  simpa [directedGraph, listed] using arc_bound (numberedGraph F)

end Cslib.Complexity.Plesnik.Layout
