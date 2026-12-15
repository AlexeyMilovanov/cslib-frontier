/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorScalarKey
public import CslibFrontier.Computability.WordRAM.RadixFieldScan
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.FinCases

/-!
# Exact native scalar addresses from the coordinate rows

One fixed program scans the physical selectors and the actual coordinate words
per copy. It computes the high key from the selector and the row configuration, resolves
the actual base-map entry at the read-only table and writes the corresponding
dense counter address to a contiguous tape.

## Main definitions

* `NativeScalar.digitsCode` reads the digits of one scalar address.
* `NativeScalarRows.Layout` locates the input tables and destination tape.
* `NativeScalarRows.initialColumns` and `NativeScalarRows.initial` initialize the loop.

## Main results

* `NativeScalar.exec_numbered_digits` verifies the digit computation.
* `NativeScalarRows.exec_columns` and `NativeScalarRows.exec` verify the address tape.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout

open Cslib.WordRAM

/-- Apply a canonical call from an explicit initial state, once the bank view is identified. -/
private theorem callBank {r s w t : ℕ} {c : Code .exact r} {x : Data s} {a : Data r}
    {f : Fin r → Fin s} {P : Data r → Prop} {Q : Data s → ℕ → Prop} (hf : f.Injective)
    (h : ∃ y, ExecWithin w c a y t ∧ P y) (ha : x.comap f = a)
    (next : ∀ y, P y → Q (y.extend f x) t) : WP w (c.rename f) x Q := by
  rw [← ha] at h
  exact WP.of_spec_rename hf h next

namespace NativeScalar

private abbrev packBank : Fin 7 → Fin 13 := Fin.castAdd 6
private abbrev emitBank : Fin 6 → Fin 13 := Fin.natAdd 7

/-- Pack the selected coordinates, then resolve and emit their scalar address. -/
def digitsCode : Code .exact 13 :=
  .seq (RadixFieldScan.code.rename packBank) <|
    .seq (.op (.copy (emitBank 1) (packBank RadixFieldScan.value))) (code.rename emitBank)

/-- The numeric register image for a physical coordinate lookup. -/
@[expose] def numericDigitsCount (columns radix high base table counters destination : ℕ)
    (mem : ℕ → ℕ) : Data 13 :=
  ⟨fun i => Fin.addCases (RadixFieldScan.initial base columns radix high mem).regs
    (initial table 0 counters destination mem).regs i, mem⟩

/-- Resolve one literal row of radix digits into its numbered scalar counter address. -/
theorem exec_numbered_digits {w k selectors columns radix : ℕ} (high : Fin selectors)
    (digits : Fin columns → Fin radix) (entry : Fin k)
    (base table counters destination : ℕ) (mem : ℕ → ℕ)
    (hCoords : Fits w (base + columns))
    (hTable : Fits w (table + selectors * radix ^ columns)) (hCounters : Fits w (counters + k))
    (hRead : ∀ i : Fin columns, mem (base + i.val) = (digits i).val)
    (hLookup : mem (table + (finProdFinEquiv (high, finFunctionFinEquiv digits)).val) =
      entry.val) :
    ∃ y, ExecWithin w digitsCode
        (numericDigitsCount columns radix high.val base table counters destination mem) y
        (7 * columns + 7) ∧
      y.mem = Function.update mem destination (counters + entry.val) := by
  let key := finProdFinEquiv (high, finFunctionFinEquiv digits)
  have hBound : radix ^ columns * (high.val + 1) ≤ 2 ^ w := by
    apply (Nat.mul_le_mul_left _ high.isLt).trans
    rw [Nat.mul_comm]
    exact (show Fits w (selectors * radix ^ columns) by fits).le
  have hDigit (i : ℕ) (hi : i < columns) : mem (base + i) < radix := by
    rw [hRead ⟨i, hi⟩]
    exact (digits ⟨i, hi⟩).isLt
  refine WP.exists_execWithin (WP.seq ?_)
  refine callBank (Fin.castAdd_injective 7 6)
    (RadixFieldScan.exec base columns radix high.val mem hCoords hBound hDigit) ?_ ?_
  · ext j : 2
    · simp [numericDigitsCount, packBank]
    · rfl
  rintro p ⟨hpMem, hNumber⟩
  have hKey : p.regs RadixFieldScan.value = key.val := by
    rw [hNumber]
    have digitSum : BitString.packRadix radix columns (fun i => mem (base + i)) =
        (finFunctionFinEquiv digits).val := by
      simp only [BitString.packRadix, finFunctionFinEquiv_apply]
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => by rw [hRead]
    rw [digitSum]
    change _ = (finFunctionFinEquiv digits).val + radix ^ columns * high.val
    exact Nat.add_comm ..
  wram_exec [hKey]
  refine callBank (Fin.natAdd_injective 6 7)
    (exec_slot key entry table counters destination mem hTable hCounters hLookup) ?_ ?_
  · ext j : 2
    · fin_cases j <;> wram_simp [numericDigitsCount, initial, emitBank, packBank] <;> rfl
    · exact congrFun hpMem j
  · exact fun _ hm => ⟨by omega, hm⟩

end NativeScalar

namespace NativeScalarRows

/-- Physical addresses of a local scalar-address pass. -/
structure Layout where
  /-- The admitted selector tape. -/
  selectors : ℕ
  /-- The rectangle of physical coordinate words. -/
  rows : ℕ
  /-- The writable entry-to-counter address tape. -/
  entries : ℕ
  /-- The dense read-only key lookup table. -/
  table : ℕ
  /-- The first scalar counter. -/
  counters : ℕ

private abbrev sel : Fin 26 := 0
private abbrev row : Fin 26 := 1
private abbrev dst : Fin 26 := 2
private abbrev remaining : Fin 26 := 3
private abbrev table : Fin 26 := 4
private abbrev counters : Fin 26 := 5
private abbrev radix : Fin 26 := 6
private abbrev offsetReg : Fin 26 := 7
private abbrev zero : Fin 26 := 8
private abbrev one : Fin 26 := 9
private abbrev strideReg : Fin 26 := 10
private abbrev scaleReg : Fin 26 := 11
private abbrev high : Fin 26 := 12
private abbrev lookup (i : Fin 13) : Fin 26 := Fin.natAdd 13 i

private def header : Code .exact 26 := ram_exact[
  high ← *sel; high ← scaleReg * high; high ← high + offsetReg]

private def prepare : Code .exact 26 :=
  .seq (.op (.exactBin .add (lookup 0) row strideReg)) <|
  .seq (.op (.copy (lookup 1) strideReg)) <|
  .seq (.op (.copy (lookup 2) zero)) <|
  .seq (.op (.copy (lookup 3) one)) <|
  .seq (.op (.copy (lookup 4) radix)) <|
  .seq (.op (.copy (lookup 5) high)) <|
  .seq (.op (.copy (lookup 6) zero)) <|
  .seq (.op (.copy (lookup 7) table)) <|
  .seq (.op (.copy (lookup 8) zero)) <|
  .seq (.op (.copy (lookup 9) counters)) <|
  .seq (.op (.copy (lookup 10) dst)) <|
  .seq (.op (.copy (lookup 11) zero)) (.op (.copy (lookup 12) zero))

private def advance : Code .exact 26 := ram_exact[
  sel ← sel + one; row ← row + strideReg; dst ← dst + one; remaining ← remaining - one]

private def body : Code .exact 26 :=
  .seq (.seq header prepare) (.seq (NativeScalar.digitsCode.rename lookup) advance)

/-- Fixed native program for the whole admitted sequence of copies. -/
def code : Code .exact 26 := .loop (.lt zero remaining) body

/-- Initialize the actual pointers, radix, column stride and high-key parameters. -/
@[expose] def initialColumns (L : Layout) (count r columns scale offset : ℕ)
    (mem : ℕ → ℕ) : Data 26 :=
  ⟨Fin.append ![L.selectors, L.rows, L.entries, count, L.table, L.counters, r,
    offset, 0, 1, columns, scale, 0] (fun _ : Fin 13 => 0), mem⟩

/-- Initialize the fixed native row loop for the six-party table. -/
@[expose] def initial (L : Layout) (count r : ℕ) (v : Party) (mem : ℕ → ℕ) : Data 26 :=
  initialColumns L count r 9 6 (NativeScalar.partyOrder.symm v).val mem

variable {N : ℕ} {width : Fin N → Supply → ℕ} {target : Demand → ℕ}

/-- The fixed row pass reads each admitted selected key and emits its absolute scalar counter. -/
theorem exec_columns {w u k highCount r columns : ℕ} (L : Layout) (scale offset : ℕ)
    (selectors : Fin u → ℕ) (turns : Fin u → Fin highCount)
    (digits : Fin u → Fin columns → Fin r) (entries : Fin u → Fin k)
    (mem : ℕ → ℕ)
    (hCode : ∀ i, scale * selectors i + offset = (turns i).val)
    (hNumbers : L.selectors + u ≤ L.entries) (hRows : L.rows + u * columns ≤ L.entries)
    (hTable : L.table + highCount * r ^ columns ≤ L.entries)
    (hEntries : Fits w (L.entries + u)) (hCounters : Fits w (L.counters + k))
    (hSelectorRead : ∀ i : Fin u, mem (L.selectors + i.val) = selectors i)
    (hDigitRead : ∀ (i : Fin u) (j : Fin columns),
      mem (L.rows + i.val * columns + j.val) = (digits i j).val)
    (hTableRead : ∀ i, mem (L.table + (finProdFinEquiv
      (turns i, finFunctionFinEquiv (digits i))).val) = (entries i).val) :
    ∃ y, ExecWithin w code (initialColumns L u r columns scale offset mem) y
        ((7 * columns + 29) * u + 2) ∧
      (∀ i : Fin u, y.mem (L.entries + i.val) = L.counters + (entries i).val) ∧
      ∀ a, a < L.entries ∨ L.entries + u ≤ a → y.mem a = mem a := by
  let I (x : Data 26) := ∃ n ≤ u,
    x.regs sel = L.selectors + n ∧ x.regs row = L.rows + n * columns ∧ x.regs dst = L.entries + n ∧
    x.regs remaining = u - n ∧
    (∀ i : Fin u, i.val < n → x.mem (L.entries + i.val) = L.counters + (entries i).val) ∧
    ∀ a, a < L.entries ∨ L.entries + n ≤ a → x.mem a = mem a
  have hFirst : I (initialColumns L u r columns scale offset mem) :=
    ⟨0, Nat.zero_le _, rfl, by rw [Nat.zero_mul, Nat.add_zero]; rfl,
      rfl, rfl, by simp, fun _ _ => rfl⟩
  -- The lookup program is opaque. Its entire bank lies above the fixed layout registers.
  let start := initialColumns L u r columns scale offset mem
  have keep (v m) (j : Fin 26) (h : 4 ≤ j.val ∧ j.val < 12) :
      (Data.havoc body start v m).regs j = start.regs j := by
    apply Data.havoc_regs_of_preserves
    have outer : ∀ i : Fin 26, 4 ≤ i.val ∧ i.val < 12 →
        (header.seq prepare).Preserves i ∧ advance.Preserves i := by decide
    obtain ⟨pre, post⟩ := outer j h
    exact ⟨pre, Code.preserves_rename_of_offset _ lookup (offset := 13) (fun _ => rfl) _
      (Or.inl (by omega)), post⟩
  unfold code
  wram_loop_invariant I measure (fun x => x.regs remaining) cost (7 * columns + 27)
  · intro v m hx run
    obtain ⟨n, hnu, hs, hr, hd, hn, done, frame⟩ := hx
    set x := Data.havoc body start v m
    have hz : x.regs zero = 0 := keep v m zero (by decide)
    have ho : x.regs one = 1 := keep v m one (by decide)
    have hstride : x.regs strideReg = columns := keep v m strideReg (by decide)
    have hscale : x.regs scaleReg = scale := keep v m scaleReg (by decide)
    have hof : x.regs offsetReg = offset := keep v m offsetReg (by decide)
    have ht : x.regs table = L.table := keep v m table (by decide)
    have hc : x.regs counters = L.counters := keep v m counters (by decide)
    have hrad : x.regs radix = r := keep v m radix (by decide)
    have hxmem : x.mem = m := Data.havoc_mem ..
    have hlt : n < u := by omega
    let i : Fin u := ⟨n, hlt⟩
    have rowEnd : n * columns + columns ≤ u * columns := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hlt
    have hsel : m (L.selectors + n) = selectors i :=
      (frame _ (Or.inl (by omega))).trans (hSelectorRead i)
    have hrow (j : Fin columns) :
        m (L.rows + n * columns + j.val) = (digits i j).val :=
      (frame _ (Or.inl (by omega))).trans (hDigitRead i j)
    let key := finProdFinEquiv (turns i, finFunctionFinEquiv (digits i))
    have hkey : key.val < highCount * r ^ columns := key.isLt
    have hread : m (L.table + key.val) = (entries i).val :=
      (frame _ (Or.inl (by omega))).trans (hTableRead i)
    have hhigh : (turns i).val ≤ highCount * r ^ columns :=
      (turns i).isLt.le.trans (Nat.le_mul_of_pos_right _ (finFunctionFinEquiv (digits i)).pos)
    have highFits : Fits w (scale * selectors i + offset) := by
      rw [hCode]
      fits
    wram_exec * [body, header, prepare, hs, hr, hd, hxmem, hsel, hz, ho, hscale, hof, hstride,
      ht, hc, hrad, highFits]
    refine callBank (Fin.natAdd_injective 13 13)
      (NativeScalar.exec_numbered_digits (turns i) (digits i) (entries i) (L.rows + n * columns)
        L.table L.counters (L.entries + n) m (by fits) (by fits) hCounters hrow hread) ?_ ?_
    · ext j : 2
      · fin_cases j <;>
          wram_simp [NativeScalar.numericDigitsCount, RadixFieldScan.initial, NativeScalar.initial,
            hCode, lookup] <;> rfl
      · exact congrFun hxmem j
    intro y hy
    wram_exec * [advance, ho, hstride, hs, hr, hd, hn]
    refine ⟨⟨n + 1, hlt, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals wram_simp [Nat.succ_mul, Nat.add_assoc, Nat.sub_sub, hy, hn]
    · intro j hj
      by_cases h : j.val = n
      · obtain rfl : j = i := Fin.ext h
        rw [Function.update_self]
      · update_simp
        exact done j (by omega)
    · intro a ha
      update_simp
      exact frame a (by omega)
    · omega
  · intro v m ⟨n, hnu, _, _, _, hn, done, frame⟩ stop
    set x := Data.havoc body start v m
    have hz : x.regs zero = 0 := keep v m zero (by decide)
    have eq : n = u := by omega
    subst n
    refine ⟨?_, fun i => done i i.isLt, frame⟩
    rw [show (initialColumns L u r columns scale offset mem).regs remaining = u from rfl]
    rw [Nat.add_assoc, Nat.mul_comm u]

/-- A complete pass over the admitted rows writes exactly the checked scalar addresses,
including the empty sequence. All read-only data live below the output tape. -/
theorem exec {w u k : ℕ} (L : Layout) (S : NativeScalar.Shape width target)
    (number : EntryIndex width target → Fin k) (v : Party)
    (labels : Fin u → EntryIndex width target) (mem : ℕ → ℕ) (hParty : ∀ i, (labels i).party = v)
    (hNumbers : L.selectors + u ≤ L.entries) (hRows : L.rows + u * 9 ≤ L.entries)
    (hTable : L.table + NativeScalar.slots N S.bits ≤ L.entries)
    (hEntries : Fits w (L.entries + u)) (hCounters : Fits w (L.counters + k))
    (hSelectorRead : ∀ i : Fin u, mem (L.selectors + i.val) = (labels i).selector.val)
    (hDigitRead : ∀ (i : Fin u) (j : Fin 9),
      mem (L.rows + i.val * 9 + j.val) = (NativeScalar.digits S (labels i) j).val)
    (hTableRead : ∀ i : Fin (NativeScalar.slots N S.bits),
      mem (L.table + i.val) = NativeScalar.tableWord S number i) :
    ∃ y, ExecWithin w code (initial L u (2 ^ S.bits) v mem) y (92 * u + 2) ∧
      (∀ i : Fin u, y.mem (L.entries + i.val) = L.counters + (number (labels i)).val) ∧
      ∀ a, a < L.entries ∨ L.entries + u ≤ a → y.mem a = mem a := by
  let turns (i : Fin u) := finProdFinEquiv
    ((labels i).selector, NativeScalar.partyOrder.symm (labels i).party)
  refine exec_columns L 6 (NativeScalar.partyOrder.symm v).val
    (fun i => (labels i).selector.val) turns (fun i => NativeScalar.digits S (labels i))
    (fun i => number (labels i)) mem ?_ hNumbers hRows
    hTable hEntries hCounters hSelectorRead hDigitRead ?_
  · intro i
    change _ = ((NativeScalar.partyOrder.symm (labels i).party).val + 6 * (labels i).selector.val)
    rw [hParty i, Nat.add_comm]
  · intro i
    exact (hTableRead (NativeScalar.key S (labels i))).trans
      (NativeScalar.tableWord_key S number (labels i))

end NativeScalarRows

end Cslib.Circuits.Frontier.SixPartyLayout

end
