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

private def addr : Fin 4 := 0
private def value : Fin 4 := 1
private def divisor : Fin 4 := 2
private def cursor : Fin 4 := 3

private def write (dst : ℕ) : Source → Code .exact 4
  | .literal b => ram_exact[ cursor ← #dst; value ← #b.toNat; *cursor ← value ]
  | .bit word ix =>
    ram_exact[ addr ← #word; value ← *addr; divisor ← #ix; value ← value >>> divisor;
      divisor ← #2; value ← value % divisor; cursor ← #dst; *cursor ← value ]

private theorem bitWord_eq (n j : ℕ) : (n >>> j) % 2 = (n.testBit j).toNat := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  have hm := Nat.mod_lt (n / 2 ^ j) (by decide : 0 < 2)
  by_cases h : n / 2 ^ j % 2 = 1
  · simp [h]
  · have hzero : n / 2 ^ j % 2 = 0 := by omega
    simp [hzero]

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
      rw [bitWord_eq]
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
    have hWords : pins.map (Bool.toNat ∘ Source.value y.mem) =
        pins.map (Bool.toNat ∘ Source.value x.mem) := by
      apply List.map_congr_left
      intro p hp
      cases p with
      | literal b => rfl
      | bit a i =>
        simp only [Function.comp_apply, Source.value, hyMem,
          Function.update_of_ne (hread a i (List.mem_cons_of_mem _ hp)).1.ne]
    rw [hWords, hyMem] at hzMem
    refine ⟨z, (hy.seq hz).mono (by simp; omega), ?_⟩
    have hCons := ScratchInput.installPrefix_cons x.mem base (pin.value x.mem).toNat
      (pins.map (Bool.toNat ∘ Source.value x.mem))
    rw [List.length_map] at hCons
    exact hzMem.trans hCons

end Cslib.WordRAM.BitFrame

end
