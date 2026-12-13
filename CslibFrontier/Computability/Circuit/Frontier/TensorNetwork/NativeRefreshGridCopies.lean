/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WireEnergyGrid
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Physical copy-count pass for the wire grid

Divide each computed region maximum by the public grid denominator and add one.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeGridCopies

open WordRAM

private abbrev cursor : Fin 8 := 0
private abbrev stop : Fin 8 := 1
private abbrev source : Fin 8 := 2
private abbrev output : Fin 8 := 3
private abbrev denominator : Fin 8 := 4
private abbrev one : Fin 8 := 5
private abbrev ptr : Fin 8 := 6
private abbrev value : Fin 8 := 7

private def visit : Code .exact 8 := ram_exact[
  ptr ← source + cursor; value ← *ptr;
  value ← value / denominator; value ← value + one;
  ptr ← output + cursor; *ptr ← value; cursor ← cursor + one]

/-- Fixed arithmetic over the dense region maxima tape. -/
def code : Code .exact 8 := .loop (.lt cursor stop) visit

/-- Public parameters and the two memory bases of the grid copy-count pass. -/
@[expose] def initial (src dst count B s : ℕ) (mem : ℕ → ℕ) : Data 8 :=
  ⟨![0, count, src, dst, s * B, 1, 0, 0], mem⟩

/-- The grid division and add-one produce exact copies and preserve every other cell. -/
theorem exec {w : ℕ} (src dst count B s : ℕ) (mem : ℕ → ℕ)
    (before : src + count ≤ dst) (room : Fits w (dst + count)) (den : s * B ≠ 0)
    (values : ∀ i < count, Fits w (WireEnergyGrid.copies (mem (src + i)) B s)) :
    ∃ y, ExecWithin w code (initial src dst count B s mem) y (9 * count + 2) ∧
      (∀ i < count, y.mem (dst + i) = WireEnergyGrid.copies (mem (src + i)) B s) ∧
      ∀ a, a < dst ∨ dst + count ≤ a → y.mem a = mem a := by
  let x := initial src dst count B s mem
  let C (z : Data 8) := ∀ k : Fin 8, 1 ≤ k.val ∧ k.val ≤ 5 → z.regs k = x.regs k
  let I (z : Data 8) := C z ∧ z.regs cursor ≤ count ∧
    (∀ i < z.regs cursor, z.mem (dst + i) = WireEnergyGrid.copies (mem (src + i)) B s) ∧
    ∀ a, a < dst ∨ dst + count ≤ a → z.mem a = mem a
  have start : I x := ⟨fun _ _ => rfl, Nat.zero_le _, fun _ h => (Nat.not_lt_zero _ h).elim,
    fun _ _ => rfl⟩
  have advance (z : Data 8) (ok : I z) (go : (Cond.lt cursor stop).Holds z) :
      ∃ y, ExecWithin w visit z y 7 ∧ I y ∧ count - y.regs cursor < count - z.regs cursor := by
    obtain ⟨stable, _, rows, frame⟩ := ok
    have arg (k : Fin 8) (hk : 1 ≤ k.val ∧ k.val ≤ 5 := by decide) := stable k hk
    have stop_eq : z.regs stop = count := arg stop
    change z.regs cursor < z.regs stop at go
    rw [stop_eq] at go
    let i := z.regs cursor
    have atSrc : z.regs source = src := arg source
    have atDst : z.regs output = dst := arg output
    have atDen : z.regs denominator = s * B := arg denominator
    have atOne : z.regs one = 1 := arg one
    have read : z.mem (src + i) = mem (src + i) := frame _ (.inl (by omega))
    have fitSrc := room.of_le (by omega : src + i ≤ dst + count)
    have fitDst := room.of_le (by omega : dst + i ≤ dst + count)
    have fitNext := room.of_le (by omega : i + 1 ≤ dst + count)
    have fitCopy : Fits w (mem (src + i) / (s * B) + 1) := values i go
    have fitQuot := fitCopy.of_le (Nat.le_add_right ..)
    let written := Function.update z.mem (dst + i) (WireEnergyGrid.copies (mem (src + i)) B s)
    obtain ⟨y, run, yRow, yMem⟩ : ∃ y, ExecWithin w visit z y 7 ∧
        y.regs cursor = i + 1 ∧ y.mem = written := by
      apply WP.exists_execWithin
      wram_exec [visit, show z.regs cursor = i from rfl, atSrc, atDst, atDen, atOne,
        read, den, fitSrc, fitDst, fitQuot, fitCopy, fitNext]
      exact ⟨rfl, rfl⟩
    have untouched (a : ℕ) (ha : a ≠ dst + i) : y.mem a = z.mem a := by
      simp only [yMem, written, Function.update_of_ne ha]
    refine ⟨y, run, ⟨?_, yRow ▸ go, ?_, ?_⟩, ?_⟩
    · intro k hk
      exact (run.regs_eq (Code.preserves_of_preservesAllPred
        (P := fun k => 1 ≤ k.val ∧ k.val ≤ 5) (by decide) k hk)).trans (stable k hk)
    · intro j hj
      rw [yRow] at hj
      by_cases h : j = i
      · subst j
        simp [yMem, written]
      · exact (untouched _ (by omega)).trans (rows j (by omega))
    · intro a ha
      exact (untouched _ (by omega)).trans (frame a ha)
    · rw [yRow]
      omega
  obtain ⟨y, run, ⟨stable, limit, entries, frame⟩, done⟩ :=
    ExecWithin.loop_invariant I (fun z => count - z.regs cursor) advance start
  have stop_eq : y.regs stop = count := stable stop (by decide)
  change ¬y.regs cursor < y.regs stop at done
  rw [stop_eq] at done
  have last : y.regs cursor = count := by omega
  refine ⟨y, ?_, fun i hi => entries i (last.symm ▸ hi), frame⟩
  change ExecWithin w (.loop (.lt cursor stop) visit) x y _
  simpa only [show x.regs cursor = 0 from rfl, Nat.sub_zero, Nat.mul_comm count] using run

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeGridCopies
