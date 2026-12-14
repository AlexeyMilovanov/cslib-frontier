/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ScratchInput.BitFrame
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.UpdateSimp

/-!
# Fixed-program bit-frame writer reading a table from memory

`BitFrame.program` unrolls one sequence of instructions per output bit, so its code size grows
linearly with the frame length. This module provides a single constant-size program
`BitFrame.Loop.code : Code .exact 10`, fixed before the input size `n`, that reads a two-word
descriptor `(tag, arg)` per bit from memory:

* `tag = 0`: write the literal bit `arg` (`0` or `1`);
* `tag = a + 1`: load `*a`, shift right by `arg`, and write the low bit `(*a >>> arg) % 2`.

Its effect on memory is identical to `BitFrame.exec`.
-/

public section

namespace Cslib.WordRAM.BitFrame

namespace Loop

/-- Destination cursor (advances by `1` per bit). -/
abbrev base : Fin 10 := 0
/-- Source table pointer (advances by `2` per bit). -/
abbrev ptr : Fin 10 := 1
/-- Remaining entries to write. -/
abbrev remaining : Fin 10 := 2
/-- Constant zero. -/
private abbrev zero : Fin 10 := 3
/-- Constant one. -/
private abbrev one : Fin 10 := 4
/-- Constant two. -/
private abbrev two : Fin 10 := 5
/-- Entry tag: `0` for a literal, `addr + 1` for a bit read from `addr`. -/
private abbrev tag : Fin 10 := 6
/-- Entry argument: literal bit (`0`/`1`) or bit index. -/
private abbrev arg : Fin 10 := 7
/-- Computed output bit. -/
private abbrev val : Fin 10 := 8
/-- Decoded source address `tag - 1`. -/
private abbrev addr : Fin 10 := 9

/-- First word of the table encoding of a `BitFrame.Source` entry. -/
@[expose] def entryTag : Source → ℕ
  | .literal _ => 0
  | .bit a _ => a + 1

/-- Second word of the table encoding of a `BitFrame.Source` entry. -/
@[expose] def entryArg : Source → ℕ
  | .literal b => b.toNat
  | .bit _ i => i

/-- Memory holds the two-word descriptor table for `pins` starting at `table`. -/
@[expose] def Table (mem : ℕ → ℕ) (table : ℕ) (pins : List Source) : Prop :=
  ∀ i (hi : i < pins.length),
    mem (table + 2 * i) = entryTag pins[i] ∧ mem (table + 2 * i + 1) = entryArg pins[i]

/-- One iteration of the fixed bit-frame loop. -/
private def body : Code .exact 10 := ram_exact[
  tag ← *ptr; ptr ← ptr + one; arg ← *ptr; ptr ← ptr + one;
  if zero < tag then [
    addr ← tag - one; val ← *addr; val ← val >>> arg; val ← val % two
  ] else [
    val ← arg
  ];
  *base ← val; base ← base + one; remaining ← remaining - one
]

/-- Single constant-size exact-basis bit-frame writer, fixed before `n`. -/
def code : Code .exact 10 :=
  .seq ram_exact[zero ← #0; one ← #1; two ← #2] (.loop (.lt zero remaining) body)

/-- The loop program has constant size independent of the frame length. -/
theorem code_size : code.size = 20 := by
  unfold code body
  rfl

private theorem exec_body {w : ℕ} (pin : Source) (x : Data 10)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hrem : 0 < x.regs remaining)
    (hptr : Fits w (x.regs ptr + 2)) (hbase : Fits w (x.regs base + 1))
    (hfitRem : Fits w (x.regs remaining))
    (htag : x.mem (x.regs ptr) = entryTag pin)
    (harg : x.mem (x.regs ptr + 1) = entryArg pin)
    (hread : ∀ a i, Source.bit a i = pin → a < x.regs base ∧ Fits w (x.mem a)) :
    ∃ y, ExecWithin w body x y 15 ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
      y.regs base = x.regs base + 1 ∧ y.regs ptr = x.regs ptr + 2 ∧
      y.regs remaining = x.regs remaining - 1 ∧
      y.mem = Function.update x.mem (x.regs base) (pin.value x.mem).toNat := by
  cases pin with
  | literal b =>
    wram_exec [body, h0, h1, h2, htag, harg, entryTag, entryArg]
    wram_simp [h0, h1, h2, Source.value]
  | bit a i =>
    obtain ⟨ha, hv⟩ := hread a i rfl
    have hs : Fits w (x.mem a >>> i) := hv.of_le (Nat.shiftRight_le _ _)
    wram_exec [body, h0, h1, h2, htag, harg, entryTag, entryArg, hs]
    wram_simp [h0, h1, h2, Source.value, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]

private theorem exec_loop {w : ℕ} (pins : List Source) (x : Data 10)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hrem : x.regs remaining = pins.length)
    (hbase : Fits w (x.regs base + pins.length))
    (hsep : x.regs ptr + 2 * pins.length ≤ x.regs base)
    (htable : Table x.mem (x.regs ptr) pins)
    (hread : ∀ a i, Source.bit a i ∈ pins →
      a < x.regs base ∧ Fits w (x.mem a)) :
    ∃ y, ExecWithin w (.loop (.lt zero remaining) body) x y (17 * pins.length + 2) ∧
      y.mem = ScratchInput.installPrefix x.mem
        ((pins.map (Bool.toNat ∘ Source.value x.mem)).getD · 0) (x.regs base) pins.length := by
  induction pins generalizing x with
  | nil =>
    refine ⟨x, ExecWithin.loop_exit ?_, (ScratchInput.installPrefix_zero _ _ _).symm⟩
    simp [Cond.holds_lt, h0, hrem]
  | cons pin pins ih =>
    simp only [List.length_cons] at hrem hsep hbase ⊢
    have hgo : (Cond.lt zero remaining).Holds x := by simp [Cond.holds_lt, h0, hrem]
    obtain ⟨htag, harg⟩ := htable 0 (Nat.zero_lt_succ _)
    obtain ⟨y, hy, hy0, hy1, hy2, hyBase, hyPtr, hyRem, hyMem⟩ :=
      exec_body (w := w) pin x h0 h1 h2 (by omega) (by fits) (by fits) (by fits)
        htag harg fun a i heq => hread a i (heq ▸ List.mem_cons_self ..)
    have hyTable : Table y.mem (y.regs ptr) pins := by
      intro i hi
      rw [hyPtr, hyMem, show x.regs ptr + 2 + 2 * i = x.regs ptr + 2 * (i + 1) by omega]
      update_simp
      exact htable (i + 1) (by simpa)
    have hyRead : ∀ a i, Source.bit a i ∈ pins → a < y.regs base ∧ Fits w (y.mem a) := by
      intro a i hmem
      have h := hread a i (List.mem_cons_of_mem _ hmem)
      rw [hyBase, hyMem, Function.update_of_ne h.1.ne]
      exact ⟨h.1.trans (Nat.lt_succ_self _), h.2⟩
    obtain ⟨z, hz, hzMem⟩ := ih y hy0 hy1 hy2 (by omega) (by fits) (by omega) hyTable hyRead
    refine ⟨z, (ExecWithin.loop_iter hgo hy hz).mono (by omega), ?_⟩
    rw [hyMem, hyBase] at hzMem
    exact hzMem.trans (installPrefix_cons x.mem (x.regs base) pin pins fun a i h =>
      (hread a i (List.mem_cons_of_mem _ h)).1.ne)

/-- **Fixed-program bit-frame execution.** Starting with `x.regs base = dst`,
`x.regs ptr = table`, `x.regs remaining = pins.length`, and the two-word descriptor table stored
at `table` below `dst`, the fixed 20-instruction program `BitFrame.Loop.code` installs the exact
same prefix as `BitFrame.exec`, with every descriptor-table word and written bit fitting `w`
bits. -/
theorem exec {w : ℕ} (pins : List Source) (x : Data 10)
    (hrem : x.regs remaining = pins.length)
    (hfit2 : Fits w 2)
    (hbase : Fits w (x.regs base + pins.length))
    (hsep : x.regs ptr + 2 * pins.length ≤ x.regs base)
    (htable : Table x.mem (x.regs ptr) pins)
    (hread : ∀ a i, Source.bit a i ∈ pins →
      a < x.regs base ∧ Fits w (x.mem a))
    (hshift : ∀ a i, Source.bit a i ∈ pins → Fits w i) :
    ∃ y, ExecWithin w code x y (17 * pins.length + 5) ∧
      y.mem = ScratchInput.installPrefix x.mem
        ((pins.map (Bool.toNat ∘ Source.value x.mem)).getD · 0) (x.regs base) pins.length ∧
      (∀ k < 2 * pins.length, Fits w (y.mem (x.regs ptr + k))) ∧
      (∀ j < pins.length, Fits w (y.mem (x.regs base + j))) := by
  wram_exec [code, hfit2]
  wram_call (exec_loop (w := w) pins) with y hy
  · wram_simp at hy
    refine ⟨by omega, hy, fun k hk => ?_, fun j hj => ?_⟩
    · rw [hy, ScratchInput.installPrefix_outside (Or.inl (by omega))]
      rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
      · obtain ⟨htag, -⟩ := htable q (by omega)
        have hmem : pins[q]'(by omega) ∈ pins := List.getElem_mem _
        rw [htag]
        cases hp : pins[q] with
        | literal _ => exact fits_zero w
        | bit a i =>
          have ha := (hread a i (hp ▸ hmem)).1
          dsimp only [entryTag]
          fits
      · obtain ⟨-, harg⟩ := htable q (by omega)
        have hmem : pins[q]'(by omega) ∈ pins := List.getElem_mem _
        rw [show x.regs ptr + (2 * q + 1) = x.regs ptr + 2 * q + 1 by omega, harg]
        cases hp : pins[q] with
        | literal b => exact hfit2.of_le ((Bool.toNat_le b).trans (by decide))
        | bit a i => exact hshift a i (hp ▸ hmem)
    · rw [hy, ScratchInput.installPrefix_read hj, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa using hj), Option.getD_some]
      simp only [List.getElem_map, Function.comp_apply]
      exact hfit2.of_le ((Bool.toNat_le _).trans (by decide))
  · exact hread

end Loop

end Cslib.WordRAM.BitFrame

end
