/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Formula
import CslibFrontier.Foundations.Data.List.Perm

/-!
# Clause occurrences in source and target order

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikRouting.lean.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

variable {n : ℕ}

/-- A clause index and a literal position within that clause. -/
abbrev Occurrence (F : Formula n) := Fin F.length × Fin 3
/-- All literal occurrences in clause order, then in position order. -/
@[expose] def occurrences (F : Formula n) : List (Occurrence F) :=
  (List.finRange F.length).flatMap fun j => (List.finRange 3).map fun k => (j, k)

/-- The variable and sign at the specified literal occurrence. -/
@[expose] def target (F : Formula n) (o : Occurrence F) : Fin n × Bool := F[o.1.val] o.2

/-- The signed variable keys in variable order, with the positive key first for each variable. -/
@[expose]
def buckets (n : Nat) : List (Fin n × Bool) := (List.finRange n).flatMap fun i => [(i, true), (i,
  false)]

/-- List occurrences by signed variable key, preserving their order within each group. -/
@[expose]
def grouped (F : Formula n) := (buckets n).flatMap fun key => (occurrences F).filter (fun o =>
  decide (target F o = key))

private theorem bucket_nodup (n : Nat) : (buckets n).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => by simp,?_⟩
  apply (List.nodup_finRange n).imp
  intro i j diff u hu v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp [diff]

private theorem bucket_all (key : Fin n × Bool) : key ∈ buckets n := by
  obtain ⟨i, b⟩ := key
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by cases b <;> simp⟩

theorem grouped_perm (F : Formula n) : (grouped F).Perm (occurrences F) :=
  List.flatMap_filter_key_perm (target F) (bucket_nodup _) (fun _ _ => bucket_all _)

end Cslib.Complexity.Plesnik.Layout
