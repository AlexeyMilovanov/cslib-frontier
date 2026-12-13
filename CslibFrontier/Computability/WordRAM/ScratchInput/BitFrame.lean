/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ScratchInput
import CslibFrontier.Computability.WordRAM.CodeSize
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Write a bit frame from native counter words

A precompiled frame contains literal bits and individual low-endian bits of
caller words. Extraction uses a native shift and remainder modulo two, and
writes only inside the stated output interval.

`program_size_le` bounds the size of `program` for a list of `Source` values.
`exec` verifies the memory update and execution time.
-/

public section

namespace Cslib.WordRAM.BitFrame

/-- One literal bit or one indexed bit of an existing caller word. -/
inductive Source where
  /-- Literal encoded header or scalar bit. -/
  | literal (b : Bool)
  /-- Read and extract the named bit of a caller word. -/
  | bit (address index : ℕ)

/-- The bit specified by a frame source. -/
@[expose] def Source.value (mem : ℕ → ℕ) : Source → Bool
  | .literal b => b
  | .bit address index => (mem address).testBit index

/-- Installing the first bit preserves the remaining source values when they avoid its cell. -/
theorem installPrefix_cons (mem : ℕ → ℕ) (base : ℕ) (pin : Source) (pins : List Source)
    (hread : ∀ a i, Source.bit a i ∈ pins → a ≠ base) :
    let next := Function.update mem base (pin.value mem).toNat
    ScratchInput.installPrefix next ((pins.map (Bool.toNat ∘ Source.value next)).getD · 0)
        (base + 1) pins.length =
      ScratchInput.installPrefix mem
        (((pin :: pins).map (Bool.toNat ∘ Source.value mem)).getD · 0)
        base (pin :: pins).length := by
  intro next
  have words : pins.map (Bool.toNat ∘ Source.value next) =
      pins.map (Bool.toNat ∘ Source.value mem) := by
    apply List.map_congr_left
    intro p hp
    cases p with
    | literal b => rfl
    | bit a i => simp [Source.value, next, Function.update_of_ne (hread a i hp)]
  rw [words]
  simpa only [next, List.length_map, List.map_cons, List.length_cons, Function.comp_apply] using
    ScratchInput.installPrefix_cons mem base (pin.value mem).toNat
      (pins.map (Bool.toNat ∘ Source.value mem))

private def addr : Fin 4 := 0
private def value : Fin 4 := 1
private def divisor : Fin 4 := 2
private def cursor : Fin 4 := 3

private def write (dst : ℕ) : Source → Code .exact 4
  | .literal b => ram_exact[ cursor ← #dst; value ← #b.toNat; *cursor ← value ]
  | .bit word ix =>
    ram_exact[ addr ← #word; value ← *addr; divisor ← #ix; value ← value >>> divisor;
      divisor ← #2; value ← value % divisor; cursor ← #dst; *cursor ← value ]

private theorem exec_write {w dst : ℕ} (pin : Source) (x : Data 4) (hone : Fits w 1)
    (hdst : Fits w dst)
    (hread : ∀ a i, Source.bit a i = pin →
      Fits w 2 ∧ Fits w a ∧ Fits w i ∧ Fits w (x.mem a)) :
    ∃ y, ExecWithin w (write dst pin) x y 8 ∧
      y.mem = Function.update x.mem dst (pin.value x.mem).toNat := by
  cases pin with
  | literal b =>
    let y := ((x.set cursor dst).set value b.toNat).write dst b.toNat
    have hb : Fits w b.toNat := hone.of_le (Bool.toNat_le b)
    exact ⟨y, by wram_exec [write, y, hdst, hb], rfl⟩
  | bit a i =>
    obtain ⟨htwo, ha, hi, hv⟩ := hread a i rfl
    let shifted := x.mem a >>> i
    let bit := shifted % 2
    let loaded := ((x.set addr a).set value (x.mem a)).set divisor i
    let y := ((loaded.set value shifted).set divisor 2).set value bit
      |>.set cursor dst |>.write dst bit
    have hs : Fits w shifted := hv.of_le (Nat.shiftRight_le _ _)
    have hb : Fits w bit := htwo.of_le (Nat.mod_lt _ (by decide)).le
    refine ⟨y, ?_, ?_⟩
    · wram_exec [write, y, loaded, shifted, bit, ha, hi, hv, hs, hb, htwo, hdst]
    · change Function.update x.mem dst ((x.mem a >>> i) % 2) = _
      rw [Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit]
      rfl

/-- Native code for writing the frame at a fixed destination. -/
def program (base : ℕ) : List Source → Code .exact 4
  | [] => .op (.copy cursor cursor)
  | pin :: pins => (write base pin).seq (program (base + 1) pins)

/-- At most eight instructions per bit plus one trailing no-op. -/
theorem program_size_le (base : ℕ) (pins : List Source) :
    (program base pins).size ≤ 8 * pins.length + 1 := by
  induction pins generalizing base with
  | nil => simp [program]
  | cons pin pins ih =>
    have h := ih (base + 1)
    cases pin <;>
      simp only [program, write, Code.size_seq, Code.size_op, List.length_cons] <;> omega

/-- A fixed native frame writer reads only the named source words below `base`,
then installs exactly the specified bits in the contiguous destination interval. -/
theorem exec {w base : ℕ} (pins : List Source) (x : Data 4)
    (hdst : Fits w (base + pins.length))
    (hread : ∀ a i, Source.bit a i ∈ pins → a < base ∧ Fits w i ∧ Fits w (x.mem a)) :
    ∃ y, ExecWithin w (program base pins) x y (8 * pins.length + 1) ∧
      y.mem = ScratchInput.installPrefix x.mem
        ((pins.map (Bool.toNat ∘ Source.value x.mem)).getD · 0) base pins.length := by
  induction pins generalizing x base with
  | nil =>
    exact ⟨x, ExecWithin.copy_self, (ScratchInput.installPrefix_zero _ _ _).symm⟩
  | cons pin pins ih =>
    have hbase := hdst.of_le (Nat.le_add_right _ _)
    have hHead (a i : ℕ) (h : Source.bit a i = pin) :
        Fits w 2 ∧ Fits w a ∧ Fits w i ∧ Fits w (x.mem a) := by
      have hIn := hread a i (h ▸ List.mem_cons_self ..)
      exact ⟨hdst.of_le (by simp; omega), hbase.of_le hIn.1.le, hIn.2⟩
    have hone : Fits w 1 := hdst.of_le (by simp; omega)
    obtain ⟨y, hy, hyMem⟩ := exec_write pin x hone hbase hHead
    have hStep (a i : ℕ) (h : Source.bit a i ∈ pins) :
        a < base + 1 ∧ Fits w i ∧ Fits w (y.mem a) := by
      have h' := hread a i (List.mem_cons_of_mem _ h)
      rw [hyMem, Function.update_of_ne h'.1.ne]
      exact ⟨h'.1.trans (Nat.lt_succ_self _), h'.2⟩
    have hdst' : Fits w (base + 1 + pins.length) := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hdst
    obtain ⟨z, hz, hzMem⟩ := ih y hdst' hStep
    rw [hyMem] at hzMem
    refine ⟨z, (hy.seq hz).mono (by simp; omega), hzMem.trans ?_⟩
    exact installPrefix_cons x.mem base pin pins fun a i h =>
      (hread a i (List.mem_cons_of_mem _ h)).1.ne

end Cslib.WordRAM.BitFrame

end
