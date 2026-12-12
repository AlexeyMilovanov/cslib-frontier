/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Invert a permutation stored in a forward table

For each position in the forward table, read its image and write the position
there in a separate inverse table. This is the reverse route used to gather
numbered arcs in the private graph bank.
-/

public section

namespace Cslib.WordRAM.PermutationInverse


private abbrev cursor : Fin 7 := 0
private abbrev count : Fin 7 := 1
private abbrev source : Fin 7 := 2
private abbrev target : Fin 7 := 3
private abbrev one : Fin 7 := 4
private abbrev ptr : Fin 7 := 5
private abbrev arc : Fin 7 := 6

private def visit : Code .exact 7 :=
  ram_exact[ptr ← source + cursor; arc ← *ptr; ptr ← target + arc; *ptr ← cursor;
    cursor ← cursor + one]

/-- The fixed native inverse scatter of a numbered permutation. -/
def code : Code .exact 7 :=
  .loop (.lt cursor count) visit

/-- Only public forward and inverse table addresses and the common length are required. -/
@[expose] def initial (size forward back : ℕ) (mem : ℕ → ℕ) : Data 7 :=
  ⟨![0, size, forward, back, 1, 0, 0], mem⟩

/-- Invert the actual forward route in linear time, preserving all addresses outside the
new inverse interval. The same code works at every physical shrinking level. -/
theorem exec {w size forward back : ℕ} (perm : Equiv.Perm (Fin size)) (mem : ℕ → ℕ)
    (input : ∀ i : Fin size, mem (forward + i.val) = (perm i).val)
    (disjoint : forward + size ≤ back) (room : Fits w (back + size)) :
    ∃ y, ExecWithin w code (initial size forward back mem) y (7 * size + 2) ∧
      (∀ i : Fin size, y.mem (back + i.val) = (perm.symm i).val) ∧
      ∀ a, a < back ∨ back + size ≤ a → y.mem a = mem a := by
  let Stable (z : Data 7) : Prop :=
    z.regs count = size ∧ z.regs source = forward ∧ z.regs target = back ∧ z.regs one = 1
  let I (j : ℕ) (z : Data 7) : Prop :=
    Stable z ∧
      (∀ i : Fin size, i.val < j →
        z.mem (back + (perm i).val) = i.val) ∧
      ∀ a, a < back ∨ back + size ≤ a → z.mem a = mem a
  let x := initial size forward back mem
  have initialized : I (x.regs cursor) x :=
    ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩
  have advance (z : Data 7) (inv : I (z.regs cursor) z) (go : z.regs cursor < size) :
      ∃ y, ExecWithin w visit z y 5 ∧ I (z.regs cursor + 1) y ∧
        y.regs cursor = z.regs cursor + 1 := by
    obtain ⟨⟨atCount, atSource, atTarget, atOne⟩, done, frame⟩ := inv
    let i : Fin size := ⟨z.regs cursor, go⟩
    let d := perm i
    have current : z.regs cursor = i.val := rfl
    have below : forward + i.val < back := (Nat.add_lt_add_left i.isLt _).trans_le disjoint
    have read : z.mem (forward + i.val) = d.val := (frame _ (.inl below)).trans (input i)
    have srcFit := room.of_le (show forward + i.val ≤ back + size by omega)
    have dstFit := room.of_le (show back + d.val ≤ back + size by have := d.isLt; omega)
    have nextFit := room.of_le (show i.val + 1 ≤ back + size by have := i.isLt; omega)
    obtain ⟨y, run, nextCursor, nextMem⟩ : ∃ y, ExecWithin w visit z y 5 ∧
        y.regs cursor = i.val + 1 ∧
        y.mem = Function.update z.mem (back + d.val) i.val := by
      apply WP.exists_execWithin
      wram_exec [visit, current, atSource, atTarget, atOne, read, srcFit, dstFit, nextFit]
      exact ⟨rfl, rfl⟩
    let protectedRegs (k : Fin 7) : Prop := 1 ≤ k.val ∧ k.val ≤ 4
    have unchanged (k : Fin 7) (hk : protectedRegs k) : y.regs k = z.regs k :=
      run.regs_eq (Code.preserves_of_preservesAllPred (P := protectedRegs) (by decide) k hk)
    have keep : Stable y :=
      ⟨(unchanged count (by decide)).trans atCount, (unchanged source (by decide)).trans atSource,
        (unchanged target (by decide)).trans atTarget, (unchanged one (by decide)).trans atOne⟩
    refine ⟨y, run, ⟨keep, ?_, ?_⟩, nextCursor⟩
    · intro j hj
      rw [current] at hj
      rw [nextMem]
      by_cases same : j = i
      · subst j
        exact Function.update_self ..
      · have distinct : (perm j).val ≠ d.val := fun eq => same (perm.injective (Fin.ext eq))
        rw [Function.update_of_ne (fun eq => distinct (Nat.add_left_cancel eq))]
        apply done j
        have indexNe : j.val ≠ i.val := fun eq => same (Fin.ext eq)
        omega
    · intro a outside
      rw [nextMem, Function.update_of_ne (show a ≠ back + d.val by have := d.isLt; omega)]
      exact frame a outside
  obtain ⟨y, run, ⟨_, result, frame⟩, _⟩ :=
    ExecWithin.loop_count (x := x) (index := cursor) (limit := count) I
      (fun _ inv => inv.1.1) advance (Nat.zero_le _) initialized
  refine ⟨y, ?_, ?_, frame⟩
  · simpa only [code, show x.regs cursor = 0 from rfl, Nat.sub_zero, Nat.mul_comm size] using run
  · intro i
    simpa only [perm.apply_symm_apply] using result (perm.symm i) (perm.symm i).isLt

end Cslib.WordRAM.PermutationInverse
