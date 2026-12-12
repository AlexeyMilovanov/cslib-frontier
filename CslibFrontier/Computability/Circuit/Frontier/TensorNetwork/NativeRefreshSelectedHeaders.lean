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
# Write one selected shape header per region

The two-word row retains the exact physical copy count and adds the fixed
selector width. The admissible payload itself is copied by a separate pass.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeSelectedHeaders

open Cslib.WordRAM

private abbrev cursor : Fin 8 := 0
private abbrev count : Fin 8 := 1
private abbrev source : Fin 8 := 2
private abbrev target : Fin 8 := 3
private abbrev headerWidth : Fin 8 := 4
private abbrev one : Fin 8 := 5
private abbrev addr : Fin 8 := 6
private abbrev copies : Fin 8 := 7

private def visit : Code .exact 8 := ram_exact[
  addr ← source + cursor; copies ← *addr;
  addr ← cursor + cursor; addr ← target + addr; *addr ← copies;
  addr ← addr + one; *addr ← headerWidth; cursor ← cursor + one]

/-- Emit the two-word header at every region in ordinary numerical order. -/
def code : Code .exact 8 := .loop (.lt cursor count) visit

/-- Public bases, region count and selector width of the fixed refresh table family. -/
@[expose] def initial (src dst blocks s : ℕ) (mem : ℕ → ℕ) : Data 8 :=
  ⟨![0, blocks, src, dst, s, 1, 0, 0], mem⟩

/-- The copy count comes from the actual shape tape. Earlier metadata and all
cells outside the new header block are preserved. -/
theorem exec {w : ℕ} (src dst blocks s : ℕ) (mem : ℕ → ℕ)
    (before : src + blocks ≤ dst) (room : Fits w (dst + 2 * blocks)) :
    ∃ y, ExecWithin w code (initial src dst blocks s mem) y (10 * blocks + 2) ∧
      (∀ i : Fin blocks, y.mem (dst + 2 * i.val) = mem (src + i.val) ∧
        y.mem (dst + 2 * i.val + 1) = s) ∧
      ∀ a, a < dst ∨ dst + 2 * blocks ≤ a → y.mem a = mem a := by
  let x := initial src dst blocks s mem
  let cfg (z : Data 8) := ∀ k : Fin 8, 1 ≤ k.val ∧ k.val ≤ 5 → z.regs k = x.regs k
  let I (j : ℕ) (z : Data 8) := cfg z ∧
    (∀ i : Fin blocks, i.val < j → z.mem (dst + 2 * i.val) = mem (src + i.val) ∧
      z.mem (dst + 2 * i.val + 1) = s) ∧
    ∀ a, a < dst ∨ dst + 2 * blocks ≤ a → z.mem a = mem a
  have opened : I (x.regs cursor) x :=
    ⟨fun _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ _ => rfl⟩
  have advance (z : Data 8) (valid : I (z.regs cursor) z) (go : z.regs cursor < blocks) :
      ∃ y, ExecWithin w visit z y 8 ∧ I (z.regs cursor + 1) y ∧
        y.regs cursor = z.regs cursor + 1 := by
    obtain ⟨stable, prior, frame⟩ := valid
    have arg (k : Fin 8) (hk : 1 ≤ k.val ∧ k.val ≤ 5 := by decide) := stable k hk
    let i : Fin blocks := ⟨z.regs cursor, go⟩
    have atRow : z.regs cursor = i.val := rfl
    have atSrc : z.regs source = src := arg source
    have atDst : z.regs target = dst := arg target
    have atS : z.regs headerWidth = s := arg headerWidth
    have atOne : z.regs one = 1 := arg one
    have indexLt := i.isLt
    have read : z.mem (src + i.val) = mem (src + i.val) := frame _ (.inl (by omega))
    have fitSrc : Fits w (src + i.val) := room.of_le (by omega)
    have fitDouble : Fits w (i.val + i.val) := room.of_le (by omega)
    have fitDst : Fits w (dst + (i.val + i.val)) := room.of_le (by omega)
    have fitNext : Fits w (dst + (i.val + i.val) + 1) := room.of_le (by omega)
    have fitInc : Fits w (i.val + 1) := room.of_le (by omega)
    let written := Function.update (Function.update z.mem (dst + 2 * i.val) (mem (src + i.val)))
      (dst + 2 * i.val + 1) s
    obtain ⟨y, run, next, bytes⟩ : ∃ y, ExecWithin w visit z y 8 ∧
        y.regs cursor = i.val + 1 ∧ y.mem = written := by
      apply WP.exists_execWithin
      wram_exec [visit, atRow, atSrc, atDst, atS, atOne, read, fitSrc, fitDouble, fitDst,
        fitNext, fitInc]
      exact ⟨rfl, by simp only [written, Nat.two_mul]; rfl⟩
    have unchanged (a : ℕ) (h0 : a ≠ dst + 2 * i.val) (h1 : a ≠ dst + 2 * i.val + 1) :
        y.mem a = z.mem a := by
      simp only [bytes, written, Function.update_of_ne h0, Function.update_of_ne h1]
    refine ⟨y, run, ⟨?_, ?_, ?_⟩, next⟩
    · intro k hk
      exact (run.regs_eq (Code.preserves_of_preservesAllPred
        (P := fun k => 1 ≤ k.val ∧ k.val ≤ 5) (by decide) k hk)).trans (stable k hk)
    · intro j hj
      rw [atRow] at hj
      by_cases eq : j = i
      · subst j
        simp [bytes, written]
      · have ne : j.val ≠ i.val := fun same => eq (Fin.ext same)
        obtain ⟨h0, h1⟩ := prior j (by rw [atRow]; omega)
        exact ⟨(unchanged _ (by omega) (by omega)).trans h0,
          (unchanged _ (by omega) (by omega)).trans h1⟩
    · intro a out
      exact (unchanged _ (by omega) (by omega)).trans (frame _ out)
  obtain ⟨y, run, ⟨_, rows, frame⟩, _⟩ :=
    ExecWithin.loop_count (x := x) (index := cursor) (limit := count) I
      (fun _ inv => inv.1 count (by decide)) advance (Nat.zero_le _) opened
  refine ⟨y, ?_, fun i => rows i i.isLt, frame⟩
  change ExecWithin w (.loop (.lt cursor count) visit) x y _
  simpa only [show x.regs cursor = 0 from rfl, show x.regs count = blocks from rfl,
    Nat.sub_zero, Nat.mul_comm blocks] using run

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeSelectedHeaders
