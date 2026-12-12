/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.Lean.Prescan
public meta import CslibFrontier.Algorithms.Lean.Prescan

/-!
# Ordered scan boundary witnesses

List concatenation makes reversed multiplication observable. The range example also checks
the incoming prefix and preservation on both sides of an uneven selected range.
The staged-job examples exercise a prefix transfer, scheduled execution, and an empty range.
-/

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.Scheduling.Precedence

set_option linter.privateModule false
set_option linter.hashCommand false

private instance : Monoid (List Nat) where
  one := []
  mul := (· ++ ·)
  one_mul := List.nil_append
  mul_one := List.append_nil
  mul_assoc := List.append_assoc

#guard (prescan (#v[] : Vector (List Nat) 0)).toArray == #[]
#guard (prescan #v[[7]]).toArray == #[[]]
#guard (prescan #v[[1], [2], [3], [4], [5]]).toArray ==
  #[[], [1], [1, 2], [1, 2, 3], [1, 2, 3, 4]]
#guard (prescanRange #v[[1], [2], [3], [4], [5]] 1 3 [9]
  #v[[10], [20], [30], [40], [50]] (by decide)).toArray ==
  #[[10], [9], [9, 2], [9, 2, 3], [50]]
#guard (prescanRange #v[[1], [2], [3]] 3 0 [9]
  #v[[10], [20], [30]] (by decide)).toArray == #[[10], [20], [30]]

-- The seed and three reads start together even though their stage ranks differ.
#guard
  let valid : 1 + 3 ≤ 5 := by decide
  let jobs := prescanRangeJobs 1 3 valid
  let indices := List.finRange jobs.length
  let schedule (j : Fin jobs.length) := #[0, 2, 1, 0, 1, 1, 2, 0, 2, 0, 3][j.val]?.getD 0
  let respectsReads := indices.all fun a => indices.all fun b =>
    letI : Decidable (prescanRangeReads (valid := valid) a b) := by
      unfold prescanRangeReads
      infer_instance
    !decide (prescanRangeReads (valid := valid) a b) || schedule a < schedule b
  let crossesStage := indices.any fun a => indices.any fun b =>
    jobs[a.val].stage < jobs[b.val].stage && schedule b ≤ schedule a
  let store := prescanRangeRun #v[[1], [2], [3], [4], [5]] 1 3 (by decide) [9] schedule 4
  respectsReads && crossesStage && (List.range 5).map (fun i => store (.output i)) ==
    [none, some [9], some [9, 2], some [9, 2, 3], none] && store (.total 1 3) == some [2, 3, 4]

#guard (prescanRangeJobs (n := 5) 5 0 (by decide)).isEmpty

-- The public specification applies without unfolding the implementation.
example (xs out : Vector (List Nat) 5) :
    (prescanRange xs 1 3 [9] out (by decide))[0] = out[0] := by
  simp [getElem_prescanRange]

-- An empty range strictly inside another range is still disjoint from it.
example (xs ys out : Vector (List Nat) 5) :
    prescanRange xs 2 0 [9] (prescanRange ys 0 5 [] out (by decide)) (by decide) =
      prescanRange ys 0 5 [] (prescanRange xs 2 0 [9] out (by decide)) (by decide) :=
  prescanRange_comm xs ys 2 0 0 5 [9] [] out (by decide) (by decide) (by simp)

-- Execute the unit jobs, including concurrent jobs and idle slots, on noncommutative inputs.
#guard
  let jobs := prescanRangeJobs (n := 5) 1 3 (by decide)
  let schedule (j : Fin jobs.length) := 2 * jobs[j.val].stage
  let store := prescanRangeRun #v[[1], [2], [3], [4], [5]] 1 3 (by decide) [9] schedule 13
  (List.range 5).map (fun i => store (.output i)) ==
    [none, some [9], some [9, 2], some [9, 2, 3], none] &&
    store (.total 1 3) == some [2, 3, 4]

#guard
  let store := prescanRangeRun #v[[1]] 1 0 (by decide) [9] (fun _ => 0) 1
  (store (.prefix 1)).isNone && (store (.output 0)).isNone

-- The earlier producer is unique and finishes before its reader in any feasible schedule.
example {n start count p : ℕ} (valid : start + count ≤ n)
    (schedule : Fin (prescanRangeJobs start count valid).length → ℕ)
    (hf : IsFeasible p (prescanRangeReads (valid := valid)) (fun _ => 1) schedule)
    (reader : Fin (prescanRangeJobs start count valid).length) (cell : PrescanCell)
    (hc : cell ∈ (prescanRangeJobs start count valid)[reader.val].op.dependencies) :
    ∃! writer : Fin (prescanRangeJobs start count valid).length,
      (prescanRangeJobs start count valid)[writer.val].op.target = cell ∧
        schedule writer + 1 ≤ schedule reader := by
  let jobs := prescanRangeJobs start count valid
  obtain ⟨hn, hready⟩ := prescanRangeJobs_dataflow start count valid
  obtain ⟨writer, hw, _⟩ := hready reader cell hc
  have hreads : prescanRangeReads (valid := valid) writer reader := by
    unfold prescanRangeReads
    rwa [hw]
  refine ⟨writer, ⟨hw, hf.prec_le writer reader hreads⟩, ?_⟩
  intro other ho
  let targets := jobs.map (fun j => j.op.target)
  have hi (j : Fin jobs.length) : j.val < targets.length := by simp [targets]
  have he : targets[other.val]'(hi other) = targets[writer.val]'(hi writer) := by
    simpa [targets] using ho.1.trans hw.symm
  exact Fin.ext (hn.getElem_inj.mp he)

-- The Brent witness runs this evaluator and recovers the serial scan at every output index.
example {n : ℕ} (xs out : Vector (List Nat) n) (start count : ℕ)
    (valid : start + count ≤ n) (init : List Nat) (p : ℕ) (hp : 0 < p) :
    ∃ schedule,
      IsFeasible p (prescanRangeReads (valid := valid)) (fun _ => 1) schedule ∧
      p * makespan (fun _ => 1) schedule ≤
        4 * count - 1 + (p - 1) * (2 * Nat.clog 2 count + 3) ∧
      (0 < count → prescanRangeRun xs start count valid init schedule
        (makespan (fun _ => 1) schedule) (.total start count) =
          some (xs.toArray.extract start (start + count)).prod) ∧
      ∀ i : Fin n,
        (prescanRangeRun xs start count valid init schedule (makespan (fun _ => 1) schedule)
          (.output i.val)).getD out[i.val] =
            (prescanRange xs start count init out valid)[i.val] := by
  obtain ⟨schedule, hf, hbound⟩ := exists_prescanRangeJobs_schedule start count valid p hp
  exact ⟨schedule, hf, hbound, prescanRangeRun_total xs start count valid init hf,
    prescanRangeRun_getD xs out start count valid init hf⟩
