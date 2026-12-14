/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagRealizes
public import CslibFrontier.Computability.Circuit.Boolean.SortingTrace

/-!
# Depth-zero traced sorting circuits in circuit DAGs

At depth zero the forward sorter outputs the record with an empty list of controls.
The reverse sorter skips that empty prefix. Both wirings have exactly the code of the
identity, even when the record width is zero.

## Main results

* `Dag.realizes_mergeTrace_zero` and `Dag.realizes_sortTrace_zero` handle forward traces.
* `Dag.realizes_unmerge_zero` and `Dag.realizes_unsort_zero` handle reverse traces.
-/

public section

namespace Cslib.Circuits.Boolean

open BitonicSort (arity mergeTraceSize)

namespace Dag

variable {W S F : Type*} [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] {D : Dag W S F}
  {i : ℕ}

private theorem code_wiring_of_val {n m r : ℕ} (g : Fin m → Fin n) (hg : ∀ j, (g j).val = j.val)
    (hm : m = r) : (Circuit.wiring signature g).code = ([], List.range r) := by
  subst hm
  rw [Circuit.code_wiring_eq_map (g := id) hg, List.map_id]

private theorem val_addCases_elim0 {n : ℕ} (j : Fin (0 + n)) :
    (Fin.addCases (motive := fun _ => Fin n) Fin.elim0 id j).val = j.val := by
  refine Fin.addCases (fun j => j.elim0) (fun j => ?_) j
  rw [Fin.addCases_right]
  simp

/-- A depth-zero traced merge has the code of the identity on one record. -/
theorem realizes_mergeTrace_zero {k r : ℕ} (key : Fin k → Fin r) (ascending : Bool)
    (H : D.Realizes i (Circuit.id signature r)) :
    D.Realizes i (bitonicMergeTraceCircuit key 0 ascending) := by
  refine ⟨by simpa [arity] using H.inputs, H.code.trans ?_⟩
  rw [Circuit.code_wiring_id, bitonicMergeTraceCircuit]
  exact (code_wiring_of_val _ (fun j => val_addCases_elim0 j) (by simp [arity])).symm

/-- A depth-zero traced sort has the code of the identity on one record. -/
theorem realizes_sortTrace_zero {k r : ℕ} (key : Fin k → Fin r) (ascending : Bool)
    (H : D.Realizes i (Circuit.id signature r)) :
    D.Realizes i (bitonicSortTraceCircuit key 0 ascending) :=
  realizes_mergeTrace_zero key ascending H

/-- A depth-zero reverse merge has the code of the identity on one record. -/
theorem realizes_unmerge_zero (r : ℕ) (H : D.Realizes i (Circuit.id signature r)) :
    D.Realizes i (bitonicUnmergeCircuit r 0) := by
  refine ⟨by simpa [arity, mergeTraceSize] using H.inputs, H.code.trans ?_⟩
  rw [Circuit.code_wiring_id, bitonicUnmergeCircuit]
  exact (code_wiring_of_val _ (fun j => by simp) (by simp [arity])).symm

/-- A depth-zero reverse sort has the code of the identity on one record. -/
theorem realizes_unsort_zero (r : ℕ) (H : D.Realizes i (Circuit.id signature r)) :
    D.Realizes i (bitonicUnsortCircuit r 0) :=
  realizes_unmerge_zero r H

end Dag

end Cslib.Circuits.Boolean
