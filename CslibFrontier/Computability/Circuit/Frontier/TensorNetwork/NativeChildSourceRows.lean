/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Install real half-edge pointers in the sparse child gather rows

A site's half-port order is the order of the contiguous oriented source bank.
Only the first column of the corresponding three-word copy rows is updated.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeChildSourceRows

open WordRAM

private abbrev cursor : Fin 8 := 0
private abbrev stop : Fin 8 := 1
private abbrev source : Fin 8 := 2
private abbrev row : Fin 8 := 3
private abbrev one : Fin 8 := 4
private abbrev three : Fin 8 := 5
private abbrev pointer : Fin 8 := 6
private abbrev value : Fin 8 := 7

private def visit : Code .exact 8 :=
  ram_exact[pointer ← source + cursor; value ← *pointer; *row ← value;
    row ← row + three; cursor ← cursor + one]

/-- The native row pointer writer. -/
def code : Code .exact 8 := .loop (.lt cursor stop) visit

/-- Start from the absolute base of one site's oriented sources and the actual rows. -/
@[expose] def initial (raw rows count : ℕ) (mem : ℕ → ℕ) : Data 8 :=
  ⟨![0, count, raw, rows, 1, 3, 0, 0], mem⟩

/-- Read exactly the site's oriented pointer cells. All other columns and the source
bank survive the fixed linear pass. -/
theorem exec {w raw rows count : ℕ} (mem : ℕ → ℕ)
    (sourceBefore : raw + count ≤ rows) (room : Fits w (rows + 3 * count)) :
    ∃ y, ExecWithin w code (initial raw rows count mem) y (7 * count + 2) ∧
      (∀ i : Fin count, y.mem (rows + 3 * i.val) = mem (raw + i.val)) ∧
      ∀ a, (∀ i : Fin count, a ≠ rows + 3 * i.val) → y.mem a = mem a := by
  let Fixed (z : Data 8) : Prop :=
    z.regs stop = count ∧ z.regs source = raw ∧ z.regs one = 1 ∧ z.regs three = 3
  let I (j : ℕ) (z : Data 8) : Prop :=
    j ≤ count ∧ z.regs cursor = j ∧ z.regs row = rows + 3 * j ∧ Fixed z ∧
      (∀ i : Fin count, i.val < j → z.mem (rows + 3 * i.val) = mem (raw + i.val)) ∧
      ∀ a, (∀ i : Fin count, a ≠ rows + 3 * i.val) → z.mem a = mem a
  have start : I 0 (initial raw rows count mem) :=
    ⟨Nat.zero_le _, rfl, by simp [initial, row], ⟨rfl, rfl, rfl, rfl⟩,
      fun i h => (Nat.not_lt_zero i.val h).elim, fun _ _ => rfl⟩
  have advance : ∀ j x, I j x → (Cond.lt cursor stop).Holds x →
      ∃ j' y, ExecWithin w visit x y 5 ∧ I j' y ∧ count - j' < count - j := by
    intro j x inv go
    obtain ⟨_, atIndex, atRow, ⟨atCount, atSource, atOne, atThree⟩, earlier, frame⟩ := inv
    change x.regs cursor < x.regs stop at go
    rw [atIndex, atCount] at go
    let i : Fin count := ⟨j, go⟩
    have input : x.mem (raw + j) = mem (raw + j) := frame _ (fun k eq => by omega)
    have readFit := room.of_le (show raw + j ≤ rows + 3 * count by omega)
    have rowFit := room.of_le (show rows + 3 * j + 3 ≤ rows + 3 * count by omega)
    have indexFit := room.of_le (show j + 1 ≤ rows + 3 * count by omega)
    obtain ⟨y, run, index, address, output⟩ : ∃ y, ExecWithin w visit x y 5 ∧
        y.regs cursor = j + 1 ∧ y.regs row = rows + 3 * j + 3 ∧
        y.mem = Function.update x.mem (rows + 3 * j) (mem (raw + j)) := by
      apply WP.exists_execWithin
      wram_exec [visit, atIndex, atRow, atSource, atOne, atThree, input,
        readFit, rowFit, indexFit]
      exact ⟨rfl, rfl, rfl⟩
    let protectedRegister (q : Fin 8) := q.val = 1 ∨ q.val = 2 ∨ q.val = 4 ∨ q.val = 5
    have keep (q : Fin 8) (hq : protectedRegister q) : y.regs q = x.regs q :=
      run.regs_eq (Code.preserves_of_preservesAllPred (P := protectedRegister) (by decide) q hq)
    have fixed : Fixed y :=
      ⟨(keep stop (by decide)).trans atCount, (keep source (by decide)).trans atSource,
        (keep one (by decide)).trans atOne, (keep three (by decide)).trans atThree⟩
    refine ⟨j + 1, y, run, ⟨go, index, address.trans (by omega), fixed, ?_, ?_⟩, ?_⟩
    · intro k hk
      rw [output]
      by_cases same : k = i
      · subst k
        exact Function.update_self ..
      · have distinct : k.val ≠ j := fun eq => same (Fin.ext eq)
        rw [Function.update_of_ne (by omega)]
        exact earlier k (by omega)
    · intro a outside
      rw [output, Function.update_of_ne (outside i)]
      exact frame a outside
    · omega
  obtain ⟨j, y, run, done, exited⟩ :=
    ExecWithin.loop_invariant_state I (fun j => count - j) advance start
  obtain ⟨bound, atCursor, _, ⟨atCount, _, _, _⟩, read, frame⟩ := done
  have final : j = count := by
    change ¬y.regs cursor < y.regs stop at exited
    rw [atCursor, atCount] at exited
    omega
  exact ⟨y, by simpa only [code, Nat.sub_zero, Nat.mul_comm count] using run,
    fun i => read i (final.symm ▸ i.isLt), frame⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeChildSourceRows
