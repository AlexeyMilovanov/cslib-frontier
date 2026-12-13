/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.CopyExact
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Native retained payload scatter

Each retained slot row has a supply ordinal, cut offset and child width.
The corresponding ranked departure supplies the source pointer. A fixed scan
copies these child subdivisions directly to their disjoint supply slices.

## Main definitions

* `Arrays` describes the four input tables, while `Row` gives the fields used by the scan.
* `Stored` records the input reads. `Before` and `Range` separate all inputs from the output.

## Main results

* `exec` scatters every retained slice and preserves all memory outside the written cells.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativePreparedRetainedCopy

open WordRAM

/-- The existing scratch slots, ranked arcs, and two absolute pointer banks. -/
structure Arrays where
  /-- Start of the six-word slot records. -/
  slots : ℕ
  /-- Start of the departure indices in slot order. -/
  departures : ℕ
  /-- Base of the source pointer array, indexed by departure. -/
  child : ℕ
  /-- Base of the supply pointer array, with eight columns per motif. -/
  supply : ℕ

/-- Numerical contents read from the existing scratch and departure rows. -/
structure Row where
  /-- Motif index in the supply table. -/
  motif : ℕ
  /-- Column index within a motif. -/
  column : ℕ
  /-- Destination offset relative to the selected supply pointer. -/
  off : ℕ
  /-- Number of words copied. -/
  len : ℕ
  /-- Departure index for the source. -/
  arc : ℕ

/-- The actual raw child address stored for this numbered departure. -/
@[expose] def source (T : Arrays) (mem : ℕ → ℕ) (row : Row) : ℕ := mem (T.child + row.arc)

/-- The corresponding slice of the canonical physical supply. -/
@[expose] def destination (T : Arrays) (mem : ℕ → ℕ) (row : Row) : ℕ :=
  mem (T.supply + (row.motif * 8 + row.column)) + row.off

/-- Each addressed input table is entirely before the payload being written. -/
structure Before (T : Arrays) (count arcs motifs lo : ℕ) : Prop where
  /-- All slot records precede the destination band. -/
  slots : T.slots + 6 * count ≤ lo
  /-- All departure indices precede the destination band. -/
  departures : T.departures + count ≤ lo
  /-- All child pointers precede the destination band. -/
  child : T.child + arcs ≤ lo
  /-- All supply pointers precede the destination band. -/
  supply : T.supply + motifs * 8 ≤ lo

/-- The existing stored slot fields required by the copy loop. -/
structure Stored (T : Arrays) (mem : ℕ → ℕ) (i : ℕ) (row : Row) : Prop where
  /-- The second word names the motif. -/
  motif : mem (T.slots + i * 6 + 1) = row.motif
  /-- The third word names the supply column. -/
  column : mem (T.slots + i * 6 + 2) = row.column
  /-- The fifth word gives the destination offset. -/
  offset : mem (T.slots + i * 6 + 4) = row.off
  /-- The sixth word gives the copy length. -/
  length : mem (T.slots + i * 6 + 5) = row.len
  /-- The departure table gives the child pointer index. -/
  arc : mem (T.departures + i) = row.arc

/-- The real source and destination intervals, with bounds on the four table queries. -/
structure Range (T : Arrays) (mem : ℕ → ℕ) (arcs motifs lo hi : ℕ) (row : Row) : Prop where
  /-- The selected motif is present. -/
  motif : row.motif < motifs
  /-- The selected column is part of the motif. -/
  column : row.column < 8
  /-- The numbered departure has a child pointer. -/
  arc : row.arc < arcs
  /-- The input slice precedes the output band. -/
  sourceEnd : source T mem row + row.len ≤ lo
  /-- The output slice starts inside the band or at its right endpoint. -/
  destinationStart : lo ≤ destination T mem row
  /-- The entire slice fits inside the band. -/
  destinationEnd : destination T mem row + row.len ≤ hi

private abbrev bank (i : Fin 7) : Fin 19 := Fin.castAdd 12 i
private abbrev cursor : Fin 19 := 7
private abbrev limit : Fin 19 := 8
private abbrev slots : Fin 19 := 9
private abbrev departures : Fin 19 := 10
private abbrev child : Fin 19 := 11
private abbrev supply : Fin 19 := 12
private abbrev one : Fin 19 := 13
private abbrev two : Fin 19 := 14
private abbrev six : Fin 19 := 15
private abbrev eight : Fin 19 := 16
private abbrev addr : Fin 19 := 17
private abbrev tmp : Fin 19 := 18
private abbrev src : Fin 19 := bank ArrayCopy.src
private abbrev dst : Fin 19 := bank ArrayCopy.dst
private abbrev width : Fin 19 := bank ArrayCopy.len

private def query : Code .exact 19 := ram_exact[
  addr ← cursor * six; addr ← slots + addr; addr ← addr + one; tmp ← *addr;
  tmp ← tmp * eight; addr ← addr + one; dst ← *addr; tmp ← tmp + dst;
  tmp ← supply + tmp; dst ← *tmp; addr ← addr + two; tmp ← *addr;
  dst ← dst + tmp; addr ← addr + one; width ← *addr;
  addr ← departures + cursor; addr ← *addr; addr ← child + addr; src ← *addr]

private def advance : Code .exact 19 := ram_exact[cursor ← cursor + one]

private def visit : Code .exact 19 :=
  .seq query (.seq (ArrayCopy.exactProgram.rename bank) advance)

/-- Fixed code for the retained prefix of the existing ranked child slots. -/
def code : Code .exact 19 := .loop (.lt cursor limit) visit

/-- The program takes only the existing table bases and the public retained count. -/
@[expose] def initial (T : Arrays) (count : ℕ) (mem : ℕ → ℕ) : Data 19 :=
  ⟨Fin.append (fun _ : Fin 7 => 0)
    ![0, count, T.slots, T.departures, T.child, T.supply, 1, 2, 6, 8, 0, 0], mem⟩

private def Fixed (T : Arrays) (n : ℕ) (x : Data 19) : Prop :=
  x.regs limit = n ∧ x.regs slots = T.slots ∧ x.regs departures = T.departures ∧
  x.regs child = T.child ∧ x.regs supply = T.supply ∧ x.regs one = 1 ∧ x.regs two = 2 ∧
  x.regs six = 6 ∧ x.regs eight = 8

private theorem visit_exec {w n arcs motifs lo hi : ℕ} (T : Arrays) (x : Data 19) (row : Row)
    {mem : ℕ → ℕ} (loFrame : ∀ a < lo, x.mem a = mem a)
    (hiRow : x.regs cursor < n) (fixed : Fixed T n x)
    (stored : Stored T mem (x.regs cursor) row)
    (space : Range T mem arcs motifs lo hi row) (before : Before T n arcs motifs lo)
    (room : Fits w hi) :
    ∃ y, ExecWithin w visit x y (7 * row.len + 24) ∧ Fixed T n y ∧
      y.regs cursor = x.regs cursor + 1 ∧
      y.mem = ArrayCopy.copyPrefix x.mem (source T mem row) (destination T mem row) row.len := by
  obtain ⟨hslots, hdep, hchild, hsupply⟩ := before
  obtain ⟨hm, hc, ha, hsrc, hstart, hend⟩ := space
  unfold source at hsrc
  unfold destination at hstart hend
  obtain ⟨rLimit, rSlots, rDep, rChild, rSupply, rOne, rTwo, rSix, rEight⟩ := fixed
  obtain ⟨mAt, cAt, oAt, widthAt, arcAt⟩ := stored
  -- These are the only reads of the unchanged table prefix.
  rw [← loFrame _ (by omega)] at mAt cAt oAt widthAt arcAt
  have ptr := loFrame (T.child + row.arc) (by omega)
  have dstPtr := loFrame (T.supply + (row.motif * 8 + row.column)) (by omega)
  simp only [Nat.add_assoc] at mAt cAt oAt widthAt
  wram_exec [visit, query, rSlots, rDep, rChild, rSupply, rOne, rTwo, rSix, rEight,
    mAt, cAt, oAt, widthAt, arcAt, ptr, dstPtr, Nat.add_assoc]
  wram_call (ArrayCopy.exec_exact_with_registers (w := w)) renamed (Fin.castAdd_injective 7 12)
    [mAt, cAt, oAt, widthAt, arcAt, ptr, dstPtr, rSlots, rDep, rSupply, rChild, rOne, rTwo,
      rSix, rEight, Nat.add_assoc] with y ⟨⟨image, -, -, -⟩, frame⟩
  wram_simp at image ⊢
  wram_exec [advance, frame, rOne]
  refine ⟨?_, rfl, image⟩
  wram_simp [Fixed, frame, rLimit, rSlots, rDep, rChild, rSupply, rOne, rTwo, rSix, rEight]

/-- Scatter the exact contents of all retained child pieces into the canonical supply band. -/
theorem exec {w n arcs motifs lo hi U : ℕ} (T : Arrays) (mem : ℕ → ℕ)
    (rows : Fin n → Row) (before : Before T n arcs motifs lo)
    (stored : ∀ i, Stored T mem i.val (rows i))
    (space : ∀ i, Range T mem arcs motifs lo hi (rows i))
    (widthBound : ∀ i, (rows i).len ≤ U)
    (disjoint : Function.Injective fun b : (i : Fin n) × Fin (rows i).len =>
      destination T mem (rows b.fst) + b.snd.val)
    (room : Fits w hi) :
    ∃ y, ExecWithin w code (initial T n mem) y (n * (7 * U + 26) + 2) ∧
      (∀ (i : Fin n) (b : Fin (rows i).len), y.mem (destination T mem (rows i) + b.val) =
        mem (source T mem (rows i) + b.val)) ∧
      ∀ a, (∀ i, ¬(destination T mem (rows i) ≤ a ∧
        a < destination T mem (rows i) + (rows i).len)) → y.mem a = mem a := by
  let src i := source T mem (rows i)
  let dst i := destination T mem (rows i)
  let P (k : ℕ) (x : Data 19) := Fixed T n x ∧
    (∀ i : Fin n, i.val < k → ∀ b : Fin (rows i).len,
      x.mem (dst i + b.val) = mem (src i + b.val)) ∧
    ∀ a, (∀ i : Fin n, i.val < k → ¬(dst i ≤ a ∧ a < dst i + (rows i).len)) →
      x.mem a = mem a
  let x := initial T n mem
  have xCursor : x.regs cursor = 0 := rfl
  have start : P (x.regs cursor) x := by
    rw [xCursor]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩
  have step (z : Data 19) (state : P (z.regs cursor) z) (go : z.regs cursor < n) :
      ∃ y, ExecWithin w visit z y (7 * U + 24) ∧
        P (z.regs cursor + 1) y ∧ y.regs cursor = z.regs cursor + 1 := by
    obtain ⟨fixed, earlier, frame⟩ := state
    let i : Fin n := ⟨z.regs cursor, go⟩
    let row := rows i
    have loFrame (a : ℕ) (lt : a < lo) : z.mem a = mem a :=
      frame a fun k _ h => (Nat.not_le_of_lt lt) ((space k).destinationStart.trans h.1)
    obtain ⟨y, run, stable, next, copied⟩ :=
      visit_exec T z row loFrame go fixed (stored i) (space i) before room
    refine ⟨y, run.mono (by have := widthBound i; change row.len ≤ U at this; omega),
      ⟨stable, ?_, ?_⟩, next⟩
    · intro k hk b
      by_cases hit : k = i
      · subst k
        rw [copied, ArrayCopy.copyPrefix_read b.isLt]
        exact loFrame _ ((Nat.add_lt_add_left b.isLt _).trans_le (space i).sourceEnd)
      · have past : k.val < z.regs cursor := by
          have neq : k.val ≠ z.regs cursor := fun h => hit (Fin.ext h)
          omega
        rw [copied, ArrayCopy.copyPrefix_outside]
        · exact earlier k past b
        · intro h
          change dst i ≤ dst k + b.val ∧ dst k + b.val < dst i + row.len at h
          let c : Fin row.len := ⟨dst k + b.val - dst i, by omega⟩
          exact hit (congrArg Sigma.fst (disjoint (a₁ := ⟨k, b⟩) (a₂ := ⟨i, c⟩)
            (Nat.add_sub_of_le h.1).symm))
    · intro a untouched
      rw [copied, ArrayCopy.copyPrefix_outside (untouched i (Nat.lt_succ_self _))]
      exact frame a fun k hk => untouched k (hk.trans (Nat.lt_succ_self _))
  obtain ⟨y, run, ⟨_, read, frame⟩, _⟩ := ExecWithin.loop_count P
    (fun _ h => h.1.1) step (xCursor ▸ Nat.zero_le n) start
  refine ⟨y, ?_, fun i => read i i.isLt, fun a ha => frame a (fun i _ => ha i)⟩
  simpa only [code, xCursor, Nat.sub_zero] using run

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativePreparedRetainedCopy
