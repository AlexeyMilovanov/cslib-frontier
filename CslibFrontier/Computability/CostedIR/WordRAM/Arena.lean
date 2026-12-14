/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.PrefixFrame
public import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Append-only bump arena for `CostedIR` on the word RAM

Provides three `O(1)` structured Word-RAM arena building blocks used by
`CslibFrontier/Computability/CostedIR/WordRAM/Repr.lean` (and follow-up persistent map and
expression compilation tracked under #2205), framed by the shared frontier-monotone predicate
`Cslib.WordRAM.PrefixFrame` (`CslibFrontier.Computability.WordRAM.PrefixFrame`):

* `prefixFrame_writeWords`: writing `k` consecutive words at frontier `hp` produces a
  `Cslib.WordRAM.PrefixFrame hp hp (hp + k)` preserving all blocks below `hp`.
* `allocWords`: bump-allocates and initializes a `k`-word record at frontier `hp` directly on top
  of `Cslib.WordRAM.storeRecord`, advancing `hp` by `k` in exactly `2 * k + 3` instructions
  without zero-filling first (unlike `Cslib.WordRAM.alloc`) and supporting heterogeneous record
  widths without a stack counter (unlike `Cslib.WordRAM.WordStack.push`), while permitting `dst`
  to alias any field register.
* `readField`: loads the word at `*(ptr + offset)` for any static `offset : ℕ` in `3` exact
  instructions by loading `offset` into `cursor` and delegating to `Cslib.WordRAM.readAt`.
* `readNullableField`: loads `*(ptr + offset)` when `ptr ≠ 0` and writes `0` when `ptr = 0`, in
  at most `5` instructions for any static `offset : ℕ` (used for `O(1)` list lengths and cached
  map height/size).

## Main definitions

- `allocWords`: bump-allocate and store `k ≥ 1` fields at frontier `hp` (`2 * k + 3` instructions).
- `readField`: load a static field offset `*(ptr + offset)` via `Cslib.WordRAM.readAt` (`3`
  instructions).
- `readNullableField`: read a static field offset of a nullable pointer, returning `0` on null
  (`≤ 5` instructions).

## Main results

- `prefixFrame_writeWords`, `fits_writeWords`: writing `k` fitting words at frontier `hp`
  establishes `Cslib.WordRAM.PrefixFrame hp hp (hp + k)` and preserves word-boundedness.
- `allocWords_exec`, `allocWords_preserves`, `allocWords_not_readsWidth`, `allocWords_isRandFree`:
  exact `2 * k + 3`-instruction execution, prefix frame, block realization, and register frame for
  `allocWords`.
- `readField_exec`, `readField_preserves`, `readField_not_readsWidth`, `readField_isRandFree`:
  exact `3`-instruction execution and register frame for `readField`.
- `readNullableField_execWithin`, `readNullableField_preserves`,
  `readNullableField_not_readsWidth`, `readNullableField_isRandFree`: `≤ 5`-instruction execution
  and register frame for `readNullableField`.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib.WordRAM

/-! ## 1. Prefix-Frame Extension for `writeWords` -/

/-- Writing `k` words at frontier `hp` establishes `PrefixFrame hp hp (hp + k)`. -/
theorem prefixFrame_writeWords (hp : ℕ) (mem : ℕ → ℕ) {k : ℕ} (words : Fin k → ℕ) :
    PrefixFrame hp hp (hp + k) mem (writeWords mem hp words) :=
  PrefixFrame.of_modifies_ge le_rfl (Nat.le_add_right hp k)
    (fun _ ha => (Block.mem_footprint.1 ha).1)
    (modifies_writeWords mem hp words)

/-- Writing `k` `w`-bit words at `hp` preserves word-boundedness across all memory addresses. -/
theorem fits_writeWords {w hp k : ℕ} {mem : ℕ → ℕ} {words : Fin k → ℕ}
    (hmem : ∀ a, Fits w (mem a)) (hw : ∀ i, Fits w (words i)) (a : ℕ) :
    Fits w (writeWords mem hp words a) := by
  by_cases ha : hp ≤ a ∧ a < hp + k
  · have hidx : a = hp + (⟨a - hp, by omega⟩ : Fin k).val := by
      dsimp only
      omega
    rw [hidx, writeWords_add_fin]
    exact hw _
  · rw [writeWords_of_not_owns (by simp [Block.Owns]; omega)]
    exact hmem a

/-! ## 2. Bump-Allocating `k`-Word Records (`allocWords`) -/

section Routines

variable {r : ℕ}

private theorem storeCursor_isRandFree {k : ℕ} [inst : NeZero k] (cursor one : Fin r)
    (fields : Fin k → Fin r) : (storeCursor cursor one fields).IsRandFree :=
  match k, inst, fields with
  | 0, h, _ => absurd rfl h.out
  | 1, _, _ => trivial
  | k + 2, _, fields =>
    ⟨trivial, trivial, storeCursor_isRandFree cursor one (k := k + 1) (fun i => fields i.succ)⟩

private theorem storeRecord_isRandFree {k : ℕ} [NeZero k] (addr cursor one : Fin r)
    (fields : Fin k → Fin r) : (storeRecord addr cursor one fields).IsRandFree :=
  ⟨trivial, storeCursor_isRandFree cursor one fields⟩

/-- Bump-allocate and initialize a `k`-word record (`k ≥ 1`) at frontier `hp`, storing `fields`
via `Cslib.WordRAM.storeRecord`, writing the allocated pointer into `dst`, and advancing `hp` by
`k` (`2 * k + 3` exact instructions). Because `storeRecord` runs before `dst ← hp`, `dst` may
alias any field register. -/
@[expose] def allocWords {k : ℕ} [NeZero k] (hp dst cursor one : Fin r) (fields : Fin k → Fin r) :
    Code .standard r :=
  ram[ ⟪storeRecord hp cursor one fields⟫; dst ← hp; cursor ← cursor + one; hp ← cursor ]

/-- `allocWords` preserves every register outside `{hp, dst, cursor}`. -/
theorem allocWords_preserves {k : ℕ} [NeZero k] (hp dst cursor one : Fin r)
    (fields : Fin k → Fin r) {j : Fin r} (hj_hp : j ≠ hp) (hj_dst : j ≠ dst)
    (hj_cur : j ≠ cursor) : (allocWords hp dst cursor one fields).Preserves j := by
  refine ⟨storeRecord_preserves hp cursor one fields hj_cur, ?_, ?_, ?_⟩
  · simp [Code.Preserves, Op.dest, hj_dst.symm]
  · simp [Code.Preserves, Op.dest, Op.bin, hj_cur.symm]
  · simp [Code.Preserves, Op.dest, hj_hp.symm]

/-- `allocWords` never reads the physical word width `w`. -/
theorem allocWords_not_readsWidth {k : ℕ} [NeZero k] (hp dst cursor one : Fin r)
    (fields : Fin k → Fin r) : ¬(allocWords hp dst cursor one fields).ReadsWidth := by
  simp [allocWords, Code.ReadsWidth, Op.ReadsWidth, Op.bin, storeRecord_not_readsWidth]

/-- `allocWords` is deterministic (`rand`-free). -/
theorem allocWords_isRandFree {k : ℕ} [NeZero k] (hp dst cursor one : Fin r)
    (fields : Fin k → Fin r) : (allocWords hp dst cursor one fields).IsRandFree :=
  ⟨storeRecord_isRandFree hp cursor one fields, trivial, trivial, trivial⟩

/-- Execute `allocWords` in `2 * k + 3` exact instructions, allocating `Block.mk (x.regs hp) k`
with `x.regs ∘ fields`, advancing `hp` to `x.regs hp + k`, establishing `PrefixFrame`, and
preserving every register outside `{hp, dst, cursor}`. -/
theorem allocWords_exec {k w : ℕ} [NeZero k] (hp dst cursor one : Fin r) (fields : Fin k → Fin r)
    (x : Data r) (hone_ne : one ≠ cursor) (hfields_ne : ∀ i, fields i ≠ cursor)
    (hdst_cur : dst ≠ cursor) (hdst_one : dst ≠ one) (hdst_hp : dst ≠ hp) (hhp_cur : hp ≠ cursor)
    (hone : x.regs one = 1) (hfit : Fits w (x.regs hp + k)) :
    ∃ y, Exec w (allocWords hp dst cursor one fields) x y (2 * k + 3) ∧
      y.regs dst = x.regs hp ∧
      y.regs hp = x.regs hp + k ∧
      y.mem = writeWords x.mem (x.regs hp) (fun i => x.regs (fields i)) ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      (Block.mk (y.regs dst) k).Realizes y.mem (fun i => x.regs (fields i)) ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  obtain ⟨y₁, hy₁, hy₁mem, -, hy₁cur, hy₁regs⟩ := storeRecord_exec (w := w) hp cursor one fields x
    hone_ne hfields_ne hone (by fits)
  set y₂ := y₁.set dst (y₁.regs hp)
  have hy₂cur : y₂.regs cursor = x.regs hp + (k - 1) := by
    wram_simp [y₂, hy₁cur]
  have hy₂one : y₂.regs one = 1 := by
    wram_simp [y₂, hy₁regs one hone_ne, hone]
  set y₃ := y₂.set cursor (BinOp.add.eval (y₂.regs cursor) (y₂.regs one))
  set y₄ := y₃.set hp (y₃.regs cursor)
  have he : Exec w (allocWords hp dst cursor one fields) x y₄ (2 * k + 3) := by
    have hstep := hy₁.seq ((Exec.copy (d := dst) (s := hp)).seq
      ((Exec.bin (w := w) (f := .add) (d := cursor) (i := cursor) (j := one)
        (show Fits w (y₂.regs cursor + y₂.regs one) by fits)).seq
        (Exec.copy (d := hp) (s := cursor))))
    simpa only [allocWords, y₄, y₃, y₂, show 2 * k + (1 + (1 + 1)) = 2 * k + 3 by omega] using hstep
  have hy₄dst : y₄.regs dst = x.regs hp := by
    wram_simp [y₄, y₃, y₂, hy₁regs hp hhp_cur]
  have hy₄hp : y₄.regs hp = x.regs hp + k := by
    wram_simp [y₄, y₃, hy₂cur, hy₂one]
    omega
  refine ⟨y₄, he, hy₄dst, hy₄hp, hy₁mem,
    hy₄hp ▸ hy₁mem ▸ prefixFrame_writeWords (x.regs hp) x.mem _,
    hy₄dst ▸ hy₁mem ▸ Block.realizes_writeWords x.mem (x.regs hp) _,
    fun j hj_hp hj_dst hj_cur => by wram_simp [y₄, y₃, y₂, hy₁regs j hj_cur]⟩

/-! ## 3. Static-Offset Field Reads (`readField`, `readNullableField`) -/

/-- Load the word at `*(ptr + offset)` in `3` exact instructions by loading `offset` into `cursor`
and invoking `Cslib.WordRAM.readAt`. `dst` may alias `ptr` or `cursor`. -/
@[expose] def readField (dst ptr cursor : Fin r) (offset : ℕ) : Code .standard r :=
  ram[ cursor ← #offset; ⟪readAt cursor dst ptr cursor⟫ ]

/-- `readField` preserves every register other than `dst` and `cursor`. -/
theorem readField_preserves (dst ptr cursor : Fin r) (offset : ℕ) {j : Fin r}
    (hj_dst : j ≠ dst) (hj_cur : j ≠ cursor) : (readField dst ptr cursor offset).Preserves j :=
  ⟨by simp [Code.Preserves, Op.dest, hj_cur.symm],
   by simp [Code.Preserves, Op.dest, Op.bin, hj_cur.symm],
   by simp [Code.Preserves, Op.dest, hj_dst.symm]⟩

/-- `readField` never reads the physical word width `w`. -/
theorem readField_not_readsWidth (dst ptr cursor : Fin r) (offset : ℕ) :
    ¬(readField dst ptr cursor offset).ReadsWidth := by
  simp [readField, readAt, Code.ReadsWidth, Op.ReadsWidth, Op.bin]

/-- `readField` is deterministic (`rand`-free). -/
theorem readField_isRandFree (dst ptr cursor : Fin r) (offset : ℕ) :
    (readField dst ptr cursor offset).IsRandFree :=
  ⟨trivial, trivial, trivial⟩

/-- Execute `readField` in `3` exact instructions, loading `x.mem (x.regs ptr + offset)` into `dst`
without modifying memory or any register other than `dst` and `cursor`. -/
theorem readField_exec {w : ℕ} (dst ptr cursor : Fin r) (offset : ℕ) (x : Data r)
    (hptr_cur : ptr ≠ cursor) (hfit : Fits w (x.regs ptr + offset)) :
    ∃ y, Exec w (readField dst ptr cursor offset) x y 3 ∧
      y.regs dst = x.mem (x.regs ptr + offset) ∧
      y.mem = x.mem ∧
      ∀ j, j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  set x₁ := x.set cursor offset
  have he1 : Exec (B := .standard) w (.op (.const cursor offset)) x x₁ 1 := Exec.const (by fits)
  have hx₁ptr : x₁.regs ptr = x.regs ptr := by wram_simp [x₁]
  have hx₁cur : x₁.regs cursor = offset := by wram_simp [x₁]
  have he2 := readAt_exec (w := w) (tmp := cursor) (dst := dst) (ptr := ptr) (idx := cursor)
    (x := x₁) (by fits)
  refine ⟨(x₁.set cursor (x₁.regs ptr + x₁.regs cursor)).set dst
      (x₁.mem (x₁.regs ptr + x₁.regs cursor)),
    he1.seq he2, by wram_simp [x₁, hx₁ptr, hx₁cur], rfl,
    fun j hj_dst hj_cur => by wram_simp [x₁]⟩

/-- Read field `offset` of a nullable heap pointer `ptr`: sets `dst ← 0` when `ptr = 0`, and
loads `*(ptr + offset)` via `readField` otherwise (at most `5` instructions for any `offset`).
`dst` may alias `ptr` or `cursor`. -/
@[expose] def readNullableField (dst ptr cursor zero : Fin r) (offset : ℕ) : Code .standard r :=
  ram[ if ptr = zero then [ dst ← #0 ] else [ ⟪readField dst ptr cursor offset⟫ ] ]

/-- `readNullableField` preserves every register other than `dst` and `cursor`. -/
theorem readNullableField_preserves (dst ptr cursor zero : Fin r) (offset : ℕ)
    {j : Fin r} (hj_dst : j ≠ dst) (hj_cur : j ≠ cursor) :
    (readNullableField dst ptr cursor zero offset).Preserves j :=
  ⟨by simp [Code.Preserves, Op.dest, hj_dst.symm],
    readField_preserves dst ptr cursor offset hj_dst hj_cur⟩

/-- `readNullableField` never reads the physical word width `w`. -/
theorem readNullableField_not_readsWidth (dst ptr cursor zero : Fin r) (offset : ℕ) :
    ¬(readNullableField dst ptr cursor zero offset).ReadsWidth := by
  simp [readNullableField, Code.ReadsWidth, Op.ReadsWidth, readField_not_readsWidth]

/-- `readNullableField` is deterministic (`rand`-free). -/
theorem readNullableField_isRandFree (dst ptr cursor zero : Fin r) (offset : ℕ) :
    (readNullableField dst ptr cursor zero offset).IsRandFree :=
  ⟨trivial, readField_isRandFree dst ptr cursor offset⟩

/-- Execute `readNullableField` within `5` instructions: returns `0` when `x.regs ptr = 0` and
`x.mem (x.regs ptr + offset)` otherwise, leaving memory and registers outside `{dst, cursor}`
unchanged. -/
theorem readNullableField_execWithin {w : ℕ} (dst ptr cursor zero : Fin r) (offset : ℕ)
    (x : Data r) (hptr_cur : ptr ≠ cursor) (hzero : x.regs zero = 0)
    (hfit : x.regs ptr ≠ 0 → Fits w (x.regs ptr + offset)) :
    ∃ y, ExecWithin w (readNullableField dst ptr cursor zero offset) x y 5 ∧
      y.regs dst = (if x.regs ptr = 0 then 0 else x.mem (x.regs ptr + offset)) ∧
      y.mem = x.mem ∧
      ∀ j, j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  by_cases hp : x.regs ptr = 0
  · refine ⟨x.set dst 0,
      ((Exec.branch_pos (by simp [Cond.Holds, hp, hzero])
        (Exec.const (fits_zero w))).within).mono (by omega),
      by simp only [Data.set_regs, Function.update_self, hp, ↓reduceIte], rfl,
      fun j hj_dst _ => by wram_simp⟩
  · obtain ⟨y, hy, hydst, hymem, hyregs⟩ :=
      readField_exec dst ptr cursor offset x hptr_cur (hfit hp)
    refine ⟨y, ?_, by simp only [hp, ↓reduceIte, hydst], hymem, hyregs⟩
    exact (Exec.branch_neg (by simp [Cond.Holds, hp, hzero]) hy).within

end Routines

end Cslib.Computability.CostedIR
