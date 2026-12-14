/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Installing a framed input in a native scratch window

The source holds the word count followed by the input words. The installer
copies that frame into a separate window and zeros the rest of the reserved
space. Every load, store, and loop instruction is charged.
-/

public section

namespace Cslib.WordRAM.ScratchInput

/-- Register holding the start of the source frame, including its length word. -/
abbrev source : Fin 8 := 0

/-- Register holding the start of the window to initialize. -/
abbrev dest : Fin 8 := 1

/-- Register holding the number of cells reserved in the destination window. -/
abbrev size : Fin 8 := 2

/-- Offset of the next word to write. -/
abbrev idx : Fin 8 := 3
/-- Temporary address of the word read or written. -/
abbrev addr : Fin 8 := 4
/-- Temporary value of the next word to install. -/
abbrev value : Fin 8 := 5
/-- Increment for the current offset. -/
abbrev one : Fin 8 := 6
/-- Number of data words in the source frame. -/
abbrev len : Fin 8 := 7

/-- Copy a source word while it belongs to the input frame, and use zero thereafter. -/
private def readWord : Code .exact 8 := ram_exact[
  if len < idx then [value ← #0] else [addr ← source + idx; value ← *addr] ]

/-- The installer writes a cell before advancing to the next index. -/
private def body : Code .exact 8 := ram_exact[
  ⟪readWord⟫; addr ← dest + idx; *addr ← value; idx ← idx + one ]

/-- Copy and clear the scratch window using ordinary exact-basis instructions. -/
def program : Code .exact 8 := ram_exact[
  len ← *source; idx ← #0; one ← #1; while idx < size do [⟪body⟫] ]

/-- The memory after installing the first cells of the frame. -/
@[expose] def installPrefix (mem input : ℕ → ℕ) (base n : ℕ) : ℕ → ℕ :=
  fun a => if base ≤ a ∧ a < base + n then input (a - base) else mem a

/-- Installing an empty prefix leaves memory unchanged. -/
theorem installPrefix_zero (mem input : ℕ → ℕ) (base : ℕ) :
    installPrefix mem input base 0 = mem := by
  funext a
  simp [installPrefix]

/-- The installed prefix reads the new frame at its actual address. -/
theorem installPrefix_read {mem input : ℕ → ℕ} {base n j : ℕ} (hj : j < n) :
    installPrefix mem input base n (base + j) = input j := by
  simp [installPrefix, hj]

/-- No address outside the prefix changes. -/
theorem installPrefix_outside {mem input : ℕ → ℕ} {base n a : ℕ}
    (ha : a < base ∨ base + n ≤ a) :
    installPrefix mem input base n a = mem a := by
  unfold installPrefix
  exact ite_eq_right (by omega)

/-- Writing the next word extends the installed prefix by one cell. -/
theorem installPrefix_succ (mem input : ℕ → ℕ) (base n : ℕ) :
    Function.update (installPrefix mem input base n) (base + n) (input n) =
      installPrefix mem input base (n + 1) := by
  funext a
  by_cases ha : a = base + n
  · subst a
    simp [installPrefix]
  · have hs : (base ≤ a ∧ a < base + (n + 1)) ↔ (base ≤ a ∧ a < base + n) := by omega
    simp [Function.update_of_ne ha, installPrefix, hs]

/-- A fitting scratch window can be initialized from a separate framed source in
nine instructions per cell plus five. The source and all other caller memory are preserved,
and every installed scratch-window cell holds a `w`-bit word. -/
theorem exec {w : ℕ} (x : Data 8) (input : List ℕ)
    (hsrc : Fits w (x.regs source + input.length))
    (hdst : Fits w (x.regs dest + x.regs size))
    (hinput : ∀ v ∈ input, Fits w v)
    (hlen : input.length < x.regs size)
    (hsep : x.regs source + input.length < x.regs dest ∨
      x.regs dest + x.regs size ≤ x.regs source)
    (hframe : ∀ j ≤ input.length,
      x.mem (x.regs source + j) = (Data.init input : Data 8).mem j) :
    ∃ y, ExecWithin w program x y (9 * x.regs size + 5) ∧
      y.mem = installPrefix x.mem ((Data.init input : Data 8).mem) (x.regs dest) (x.regs size) ∧
      y.regs dest = x.regs dest ∧
      (∀ j < x.regs size, Fits w (y.mem (x.regs dest + j))) := by
  have h1 : Fits w 1 := hdst.of_le (by omega)
  have h0 : x.mem (x.regs source) = input.length := by
    simpa only [Nat.add_zero, Data.init_mem_zero] using hframe 0 (Nat.zero_le _)
  wram_exec [program, h0, h1]
  let P (j : ℕ) (y : Data 8) : Prop :=
    y.regs source = x.regs source ∧ y.regs dest = x.regs dest ∧ y.regs size = x.regs size ∧
    y.regs len = input.length ∧ y.regs one = 1 ∧
    y.mem = installPrefix x.mem ((Data.init input : Data 8).mem) (x.regs dest) j
  refine WP.of_spec
    (ExecWithin.loop_count (N := x.regs size) (T := 7) P (fun _ hy => hy.2.2.1) ?_ ?_ ?_) ?_
  · rintro y ⟨hs, hd, hsize, hused, ho, hm⟩ hi
    have hdstAddr : Fits w (x.regs dest + y.regs idx) :=
      hdst.of_le (Nat.add_le_add_left hi.le _)
    have hidx : Fits w (y.regs idx + 1) := hdst.of_le (by omega)
    by_cases h : input.length < y.regs idx
    · have hzero := Data.init_mem_of_length_lt (r := 8) h
      wram_exec [body, readWord, hs, hd, hused, ho, h, hdstAddr, hidx]
      dsimp only [P]
      wram_simp [hs, hd, hsize, hused, ho, hm, ← hzero, ← installPrefix_succ]
    · have hj := Nat.le_of_not_gt h
      have hsrcAddr : Fits w (x.regs source + y.regs idx) :=
        hsrc.of_le (Nat.add_le_add_left hj _)
      have hread : y.mem (x.regs source + y.regs idx) =
          (Data.init input : Data 8).mem (y.regs idx) := by
        rw [hm, installPrefix_outside, hframe _ hj]
        rcases hsep with h | h <;> omega
      wram_exec [body, readWord, hs, hd, hused, ho, h, hdstAddr, hidx, hsrcAddr, hread]
      dsimp only [P]
      wram_simp [hs, hd, hsize, hused, ho, hm, ← installPrefix_succ]
  · wram_simp [Nat.zero_le]
  · dsimp only [P]
    wram_simp [installPrefix_zero]
  · rintro y ⟨⟨_, hd, _, _, _, hm⟩, _⟩
    have hinit : (Data.init input : Data 8).Bounded w :=
      Data.Bounded.init ⟨by fits, hinput⟩
    refine ⟨by omega, hm, hd, fun j hj => ?_⟩
    rw [hm, installPrefix_read hj]
    exact hinit.2 j

/-- Set the source, destination, and destination size before installing the caller frame. -/
@[expose] def fromAddresses (start dst span : ℕ) : Code .exact 8 :=
  (ram_exact[ source ← #start; dest ← #dst; size ← #span ]).seq program

/-- The fitting fixed addresses take three setup instructions before the native installer,
and every word installed into the destination window fits in `w` bits. -/
theorem exec_fromAddresses {w start dst span : ℕ} (x : Data 8) (input : List ℕ)
    (hDst : Fits w (dst + span)) (hinput : ∀ v ∈ input, Fits w v)
    (hLen : input.length < span) (hSep : start + input.length < dst)
    (hin : ∀ j ≤ input.length, x.mem (start + j) = (Data.init input : Data 8).mem j) :
    ∃ y, ExecWithin w (fromAddresses start dst span) x y (9 * span + 8) ∧
      y.mem = installPrefix x.mem ((Data.init input : Data 8).mem) dst span ∧
      (∀ j < span, Fits w (y.mem (dst + j))) := by
  have hSrc : Fits w (start + input.length) := hDst.of_le (by omega)
  let a := ((x.set source start).set dest dst).set size span
  have hInit : ExecWithin (B := .exact) w
      (ram_exact[ source ← #start; dest ← #dst; size ← #span ]) x a 3 :=
    (ExecWithin.const (hSrc.of_le (Nat.le_add_right _ _))).seq
      ((ExecWithin.const (hDst.of_le (Nat.le_add_right _ _))).seq
        (ExecWithin.const (hDst.of_le (Nat.le_add_left _ _))))
  have hm : a.mem = x.mem := rfl
  have hs : a.regs source = start := by
    simp only [a, Data.set_regs, Function.update_self,
      Function.update_of_ne (by decide : source ≠ size),
      Function.update_of_ne (by decide : source ≠ dest)]
  have hd : a.regs dest = dst := by
    simp only [a, Data.set_regs, Function.update_self,
      Function.update_of_ne (by decide : dest ≠ size)]
  have hn : a.regs size = span := by simp [a]
  obtain ⟨y, hy, hm', -, hfit⟩ := exec a input
    (by simpa only [hs] using hSrc) (by simpa only [hd, hn] using hDst) hinput
    (by simpa only [hn] using hLen) (by simp only [hs, hd, hn]; exact Or.inl hSep)
    (by simpa only [hs, hm] using hin)
  refine ⟨y, (hInit.seq hy).mono ?_, by simpa only [hm, hd, hn] using hm',
    by simpa only [hd, hn] using hfit⟩
  rw [hn]
  omega

/-- Write the first cell of a contiguous word list before installing its tail. -/
theorem installPrefix_cons (m : ℕ → ℕ) (base val : ℕ) (words : List ℕ) :
    installPrefix (Function.update m base val) (words.getD · 0)
      (base + 1) words.length =
    installPrefix m ((val :: words).getD · 0) base (words.length + 1) := by
  funext j
  by_cases h : j = base
  · subst j
    simp [installPrefix, List.getD]
  · by_cases hr : base + 1 ≤ j ∧ j < base + 1 + words.length
    · have he : j - base = (j - (base + 1)) + 1 := by omega
      simp [installPrefix, hr, (by omega : base ≤ j ∧ j < base + (words.length + 1)),
        he]
    · rw [installPrefix_outside (by omega),
        installPrefix_outside (by omega), Function.update_of_ne h]

end Cslib.WordRAM.ScratchInput

end
