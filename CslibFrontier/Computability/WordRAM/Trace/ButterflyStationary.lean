/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyNeighbors

/-!
# Chronological rows alongside a physical sorting schedule

The first field of each row stays at its original address during every comparator.
At the exit, a bucket can inspect the chronological and sorted rows and both
predecessor fields. All four observations belong to the same guessed history.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Stationary

open Layers Neighbors

variable {h low width n side : ℕ} {R : Type*} [CommSemiring R]

/-- Preserve a chronological prefix while applying the given schedule to the suffix. -/
def schedule (side : ℕ) (p : Schedule h low width n) : Schedule h low (side + width) n where
  mask := p.mask
  offset := p.offset
  update t l o v u := Fin.append (v ∘ Fin.castAdd width)
    (p.update t l o (v ∘ Fin.natAdd side) (u ∘ Fin.natAdd side))

/-- Every chronological field stays at its original position. The suffix follows
the given physical partner schedule exactly. -/
theorem rows_append (p : Schedule h low width n) (s : Lane h → Offset low → BitString side)
    (x : Lane h → Offset low → BitString width) (t : Fin (n + 1)) (l : Lane h) (o : Offset low) :
    rows (schedule side p) (fun k i => Fin.append (s k i) (x k i)) t l o =
      Fin.append (s l o) (rows p x t l o) := by
  induction t using Fin.induction generalizing l o with
  | zero => rfl
  | succ t ih =>
    rw [rows_succ, rows_succ, ih, ih]
    simp [schedule, source, Function.comp_def]

/-- Split the physical exit and the carry from the preceding bucket into their
chronological and routed fields, charging the two checks in the same bucket. -/
def finish (chron : Weight h low side R) (sorted : Weight h low width R) :
    Weight h low (side + width) R := fun l v e =>
  chron l (fun o => v o ∘ Fin.castAdd width) (e.map fun u => u ∘ Fin.castAdd width) *
    sorted l (fun o => v o ∘ Fin.natAdd side) (e.map fun u => u ∘ Fin.natAdd side)

open Classical in
/-- The stationary checks use the actual chronological row before every bucket.
The routed suffix still has the full contraction of the original schedule. -/
theorem contraction (p : Schedule h low width n) (hh : 0 < h)
    (s : Lane h → Offset low → BitString side) (x : Lane h → Offset low → BitString width)
    (chron : Weight h low side R) (sorted : Weight h low width R) :
    (Butterfly.network (Neighbors.mask (schedule side p)) (fun _ _ => true)
      (Neighbors.factor (schedule side p) (fun l o => Fin.append (s l o) (x l o))
        (finish chron sorted))).contraction =
      (∏ l, chron l (s l) (if 0 < l.val then some (s (previous l) (last low)) else none)) *
        (Butterfly.network (Neighbors.mask p) (fun _ _ => true)
          (Neighbors.factor p x sorted)).contraction := by
  rw [Neighbors.contraction _ hh, Neighbors.contraction _ hh, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro l _
  by_cases hl : 0 < l.val <;> simp [hl, finish, rows_append, Function.comp_def]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Stationary
