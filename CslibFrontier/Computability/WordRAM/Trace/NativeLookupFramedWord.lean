/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native reader for either level of the public ROM's binary word framing

Read a little-endian bit word from tagged memory cells. An inner field of a doubly
framed instruction uses tag spacing four and a data offset two. The last field uses
tag spacing two and a data offset one.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.CompactLookupCode.FramedWord

open Turing.MultiTapeTM

/-- The positioned frame has a live tag before every data bit and a terminal zero tag. -/
structure Image (spacing offset src : ℕ) (bits : List Bool) (mem : ℕ → ℕ) : Prop where
  /-- The exact marker and Boolean data word at each position. -/
  data : ∀ i : Fin bits.length,
    mem (src + spacing * i.val) = 1 ∧
      mem (src + spacing * i.val + offset) = bits[i.val].toNat
  /-- The terminating false marker. -/
  endTag : mem (src + spacing * bits.length) = 0

private theorem Image.head {spacing offset src : ℕ} {b : Bool} {tail : List Bool} {mem : ℕ → ℕ}
    (h : Image spacing offset src (b :: tail) mem) :
    mem src = 1 ∧ mem (src + offset) = b.toNat := by
  simpa only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] using h.data 0

private theorem Image.tail {spacing offset src : ℕ} {b : Bool} {tail : List Bool} {mem : ℕ → ℕ}
    (h : Image spacing offset src (b :: tail) mem) :
    Image spacing offset (src + spacing) tail mem :=
  ⟨fun i => by
    simpa only [Fin.val_succ, Nat.mul_add, Nat.mul_one, Nat.add_assoc,
      Nat.add_comm spacing (spacing * i.val), List.getElem_cons_succ] using h.data i.succ,
    by simpa only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_assoc,
      Nat.add_comm spacing (spacing * tail.length)] using h.endTag⟩

/-- Cursor at the next framing marker. -/
abbrev cursor : Fin 10 := 0
private abbrev stride : Fin 10 := 1
private abbrev offsetReg : Fin 10 := 2
private abbrev zero : Fin 10 := 3
private abbrev one : Fin 10 := 4
private abbrev position : Fin 10 := 5
private abbrev marker : Fin 10 := 6
private abbrev pointer : Fin 10 := 7
private abbrev scratch : Fin 10 := 8

/-- Register holding the decoded natural number in one word. -/
abbrev output : Fin 10 := 9

private def bin (op : BinOp) (d a b : Fin 10) : Code .exact 10 := .op (.exactBin op d a b)

private def step : Code .exact 10 :=
  .seq (bin .add pointer cursor offsetReg) <|
  .seq (.op (.load scratch pointer)) <|
  .seq (bin .shiftLeft scratch scratch position) <|
  .seq (bin .add output output scratch) <|
  .seq (bin .add position position one) <|
  .seq (bin .add cursor cursor stride) (.op (.load marker cursor))

private def scan : Code .exact 10 := .loop (.lt zero marker) step

/-- Read a frame until its zero marker, leaving the cursor at that marker. -/
def code : Code .exact 10 := .seq (.op (.load marker cursor)) scan

/-- Prepare the address of the first marker and the physical frame strides. -/
@[expose] def initial (src spacing offset : ℕ) (mem : ℕ → ℕ) : Data 10 :=
  ⟨![src, spacing, offset, 0, 1, 0, 0, 0, 0, 0], mem⟩

private def State (x : Data 10) (src spacing offset place acc : ℕ) : Prop :=
  x.regs cursor = src ∧ x.regs stride = spacing ∧ x.regs offsetReg = offset ∧
    x.regs zero = 0 ∧ x.regs one = 1 ∧ x.regs position = place ∧
      x.regs output = acc ∧ x.regs marker = x.mem src

private theorem ofBits_cons (b : Bool) (tail : List Bool) :
    ofBits (b :: tail) = b.toNat + 2 * ofBits tail := by
  cases b <;> simp [ofBits, Nat.bit, two_mul, Nat.add_comm]

private theorem consume (place acc : ℕ) (b : Bool) (tail : List Bool) :
    (acc + (b.toNat <<< place)) + (ofBits tail <<< (place + 1)) =
      acc + (ofBits (b :: tail) <<< place) := by
  rw [ofBits_cons, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_succ]
  ring

private theorem step_exec (W src spacing offset place acc : ℕ) (b : Bool) (tail : List Bool)
    (x : Data 10) (hState : State x src spacing offset place acc)
    (hImage : Image spacing offset src (b :: tail) x.mem) (hGap : offset < spacing)
    (hAddr : Fits W (src + spacing * (b :: tail).length))
    (hPlace : Fits W (place + (b :: tail).length))
    (hFits : Fits W (acc + (ofBits (b :: tail) <<< place))) :
    ∃ y, Exec W step x y 7 ∧
      State y (src + spacing) spacing offset (place + 1) (acc + (b.toNat <<< place)) ∧
      y.mem = x.mem := by
  obtain ⟨hCursor, hStride, hOffset, hZero, hOne, hPos, hAcc, hTag⟩ := hState
  obtain ⟨hHead, hData⟩ := hImage.head
  have hBound : src + spacing ≤ src + spacing * (b :: tail).length := by
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    omega
  have hNext : Fits W (src + spacing) := hAddr.of_le hBound
  have hPtr : Fits W (src + offset) := hNext.of_le (by omega)
  have hPosFit : Fits W (place + 1) := hPlace.of_le (by simp only [List.length_cons]; omega)
  have hVal : Fits W (acc + (b.toNat <<< place)) := hFits.of_le (by
    rw [← consume place acc b tail]
    exact Nat.le_add_right ..)
  have hShift : Fits W (b.toNat <<< place) := hVal.of_le (Nat.le_add_left ..)
  suffices h : WP.Exact W step x fun y n => n = 7 ∧
      State y (src + spacing) spacing offset (place + 1) (acc + (b.toNat <<< place)) ∧
      y.mem = x.mem by
    obtain ⟨y, _, hy, rfl, hyState, hyMem⟩ := h
    exact ⟨y, hy, hyState, hyMem⟩
  wram_exec [step, bin, hCursor, hStride, hOffset, hZero, hOne, hPos, hAcc, hData,
    hPtr, hShift, hVal, hPosFit, hNext]
  wram_simp [State, hCursor, hStride, hOffset, hZero, hOne, hPos, hAcc, hData]

private theorem scan_exec (W src spacing offset place acc : ℕ) (bits : List Bool) (x : Data 10)
    (hState : State x src spacing offset place acc)
    (hImage : Image spacing offset src bits x.mem) (hGap : offset < spacing)
    (hAddr : Fits W (src + spacing * bits.length)) (hPlace : Fits W (place + bits.length))
    (hFits : Fits W (acc + (ofBits bits <<< place))) :
    ∃ y, Exec W scan x y (9 * bits.length + 2) ∧ y.mem = x.mem ∧
      y.regs cursor = src + spacing * bits.length ∧
      y.regs output = acc + (ofBits bits <<< place) := by
  induction bits generalizing x src place acc with
  | nil =>
    obtain ⟨hCursor, _, _, hZero, _, _, hAcc, hTag⟩ := hState
    have hGuard : ¬ (Cond.lt zero marker).Holds x := by
      simpa [Cond.Holds, hZero, hTag] using hImage.endTag
    refine ⟨x, Exec.loop_exit hGuard, rfl, ?_, ?_⟩
    · simpa only [List.length_nil, Nat.mul_zero, Nat.add_zero] using hCursor
    · simpa only [ofBits, List.foldr_nil, Nat.zero_shiftLeft, Nat.add_zero] using hAcc
  | cons b tail ih =>
    have hGuard : (Cond.lt zero marker).Holds x := by
      obtain ⟨_, _, _, hZero, _, _, _, hTag⟩ := hState
      simp [Cond.Holds, hZero, hTag, hImage.head.1]
    obtain ⟨a, ha, haState, haMem⟩ := step_exec W src spacing offset place acc b tail x
      hState hImage hGap hAddr hPlace hFits
    have haFrame : Image spacing offset (src + spacing) tail a.mem := haMem ▸ hImage.tail
    have hAddr' : Fits W (src + spacing + spacing * tail.length) := by
      simpa only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_assoc,
        Nat.add_comm spacing (spacing * tail.length)] using hAddr
    have hPlace' : Fits W (place + 1 + tail.length) := by
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 tail.length] using hPlace
    have hFits' : Fits W ((acc + (b.toNat <<< place)) + (ofBits tail <<< (place + 1))) := by
      rwa [consume]
    obtain ⟨y, hy, hyMem, hyCursor, hyOutput⟩ :=
      ih (src + spacing) (place + 1) (acc + (b.toNat <<< place)) a
        haState haFrame hAddr' hPlace' hFits'
    refine ⟨y, ?_, hyMem.trans haMem, ?_, hyOutput.trans (consume place acc b tail)⟩
    · have hTicks : 9 * (b :: tail).length + 2 = 7 + (9 * tail.length + 2) + 2 := by
        simp only [List.length_cons]
        omega
      rw [hTicks]
      exact Exec.loop_iter hGuard ha hy
    · simpa only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_assoc,
        Nat.add_comm spacing (spacing * tail.length)] using hyCursor

/-- The fixed native framed-word reader returns the exact decoded bits and the location
of their terminator. All memory is preserved. -/
theorem code_exec (W src spacing offset : ℕ) (bits : List Bool) (mem : ℕ → ℕ)
    (hImage : Image spacing offset src bits mem) (hGap : offset < spacing)
    (hAddr : Fits W (src + spacing * bits.length)) (hFits : Fits W (ofBits bits)) :
    ∃ y, Exec W code (initial src spacing offset mem) y (9 * bits.length + 3) ∧
      y.mem = mem ∧ y.regs cursor = src + spacing * bits.length ∧ y.regs output = ofBits bits := by
  let x := initial src spacing offset mem
  let a := x.set marker (mem src)
  have hc : x.regs cursor = src := rfl
  have hxMem : x.mem = mem := rfl
  have hLoad : Exec (B := .exact) W (.op (.load marker cursor)) x a 1 := Exec.load
  have haState : State a src spacing offset 0 0 := by
    have hStride : x.regs stride = spacing := rfl
    have hOffset : x.regs offsetReg = offset := rfl
    have hZero : x.regs zero = 0 := rfl
    have hOne : x.regs one = 1 := rfl
    have hPos : x.regs position = 0 := rfl
    have hOut : x.regs output = 0 := rfl
    wram_simp [a, State, hc, hStride, hOffset, hZero, hOne, hPos, hOut, hxMem]
  have hMul : bits.length ≤ spacing * bits.length :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hLen : Fits W (0 + bits.length) := hAddr.of_le (by omega)
  obtain ⟨y, hy, hMem, hCursor, hOutput⟩ :=
    scan_exec W src spacing offset 0 0 bits a haState hImage hGap hAddr hLen
      (by simpa only [Nat.shiftLeft_zero, Nat.zero_add] using hFits)
  refine ⟨y, ?_, hMem, hCursor, ?_⟩
  · exact (show 1 + (9 * bits.length + 2) = 9 * bits.length + 3 by omega) ▸ (hLoad.seq hy)
  · simpa only [Nat.shiftLeft_zero, Nat.zero_add] using hOutput

end Cslib.WordRAM.RegisterTrace.Compiler.CompactLookupCode.FramedWord
