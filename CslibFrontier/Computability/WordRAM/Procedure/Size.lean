/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Procedure.Compile

/-!
# Static code size of recursive Word-RAM procedures

Each source call site contributes one block. Argument and continuation code each occur once in
the compiled controller, including when one call follows another in the same body. Its flat
instruction count is linear in source size for a fixed number of saved registers.

## Main definitions

* `Body.size` counts source control nodes and assembled instructions in native fragments.

## Main results

* `Body.size_compile_le` bounds the compiled fragment by `(2k + 9)s + 12` instructions for
  source size `s` and `k` saved registers.
* `Body.length_program_le` includes the final halt, with any physical register as output.
-/

public section

namespace Cslib.WordRAM.Procedure

variable {r k : ℕ}

/-- Static size before frame management, counting each call, return, tail call and branch once
and each embedded RAM fragment by its assembled size. -/
@[expose] def Body.size : Body r → ℕ
  | .ret | .tail => 1
  | .exec c next => c.size + next.size
  | .branch _ yes no => yes.size + no.size + 1
  | .call prepare resume => prepare.size + resume.size + 1

private theorem cursor_sizes (cursor one : Fin r) (k : ℕ) (f : Fin (k + 1) → Fin r) :
    (storeCursor cursor one f).size = 2 * k + 1 ∧
    (loadCursor cursor one f).size = 2 * k + 1 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := ih (fun i => f i.succ)
    simp only [storeCursor, loadCursor, Code.size, Program.Code.size] at h₁ h₂ ⊢
    lia

private theorem push_size (saved : Fin k ↪ Fin r) (label : ℕ) :
    (pushFrame saved label).size = 2 * k + 5 := by
  have h := (cursor_sizes cursorReg oneReg k (frameFields saved)).1
  change 1 + (1 + (1 + (appendCode (storeCursor cursorReg oneReg (frameFields saved))
    (.op (.bin .add topReg topReg oneReg))).size)) = _
  rw [Code.size_appendCode]
  change 1 + (1 + (1 + ((storeCursor cursorReg oneReg (frameFields saved)).size + 1))) = _
  lia

private theorem pop_size (saved : Fin k ↪ Fin r) : (popFrame saved).size = 2 * k + 4 := by
  have h := (cursor_sizes cursorReg oneReg k (frameFields saved)).2
  change 1 + (1 + (1 + (loadCursor cursorReg oneReg (frameFields saved)).size)) = _
  lia

private def tableSize (saved : Fin k ↪ Fin r) (table : List (Block r)) : ℕ :=
  (table.map (fun b => (b.emit saved).size + 3)).sum

private theorem size_layout (saved : Fin k ↪ Fin r) (body : Body r) (base : ℕ) :
    ((Body.layout base body).entry.emit saved).size +
      tableSize saved (Body.layout base body).returns ≤ (2 * k + 9) * body.size := by
  induction body generalizing base with
  | ret =>
    change (popFrame saved).size + 1 + 2 + 0 ≤ _ * 1
    rw [pop_size]; lia
  | tail => change 1 + 0 ≤ _ * 1; lia
  | exec code next ih =>
    specialize ih base
    change (code.rename userReg).size + _ + _ ≤ _ * (code.size + next.size)
    rw [Code.size_rename, Nat.mul_add]
    have h := Nat.le_mul_of_pos_left code.size (show 0 < 2 * k + 9 by lia)
    exact (Nat.add_assoc ..).le.trans (Nat.add_le_add h ih)
  | branch cond yes no ih₁ ih₂ =>
    specialize ih₁ base
    specialize ih₂ (base + (Body.layout base yes).returns.length)
    simp only [Body.layout, Block.emit, Code.size, Program.Code.size, tableSize,
      List.map_append, List.sum_append, Body.size, Nat.mul_add, Nat.mul_one] at *
    lia
  | call prep resume ih =>
    specialize ih (base + 1)
    change (pushFrame saved (base + 1)).size + ((prep.rename userReg).size + 1) +
      (((Body.layout (base + 1) resume).entry.emit saved).size + 3 +
        tableSize saved (Body.layout (base + 1) resume).returns) ≤
      (2 * k + 9) * (prep.size + resume.size + 1)
    rw [push_size, Code.size_rename, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have := Nat.le_mul_of_pos_left prep.size (show 0 < 2 * k + 9 by lia)
    lia

private theorem size_dispatchFrom (saved : Fin k ↪ Fin r) (start : ℕ) (table : List (Block r)) :
    (dispatchFrom saved start table).size = tableSize saved table := by
  induction table generalizing start with
  | nil => rfl
  | cons b bs ih =>
    change 1 + ((dispatchFrom saved (start + 1) bs).size + (b.emit saved).size + 2) =
      (b.emit saved).size + 3 + tableSize saved bs
    rw [ih]; lia

/-- Compiling a procedure of size `s` saving `k` registers costs at most `(2k + 9)s + 12`
flat instructions, including initialization. -/
theorem Body.size_compile_le (saved : Fin k ↪ Fin r) (stackBase : Fin r) (root : Body r) :
    (root.compile saved stackBase).size ≤ (2 * k + 9) * root.size + 12 := by
  have h := size_layout saved root 1
  change 6 + ((dispatchFrom saved 1 root.blocks).size + 3) ≤ _
  rw [size_dispatchFrom]
  change 6 + (((Body.layout 1 root).entry.emit saved).size + 3 +
    tableSize saved (Body.layout 1 root).returns + 3) ≤ _
  lia

/-- The complete flat program includes six initialization instructions and the final halt.
The bound depends only on source size and the number of saved registers. -/
theorem Body.length_program_le (saved : Fin k ↪ Fin r) (stackBase : Fin r) (out : Fin (r + 8))
    (root : Body r) :
    ((root.compile saved stackBase).program out).length ≤
      (2 * k + 9) * root.size + 13 := by
  rw [Code.program, List.length_append, Code.length_assemble]
  exact Nat.succ_le_succ (root.size_compile_le saved stackBase)

end Cslib.WordRAM.Procedure
