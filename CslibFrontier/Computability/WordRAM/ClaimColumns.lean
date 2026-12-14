/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.BoundedWordScan
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.ExactNotation

/-!
# Accumulating physical exponent claims

Each column contains one public exponent per private job, with one column for each
compressor scalar. A native scan writes its total into the next packed counter word.
-/

public section

namespace Cslib.WordRAM.ClaimColumns

open ArrayCopySum (wordSum)
open BoundedWordScan.Reg

/-- The first eight registers run the bounded scan. -/
abbrev bank (i : Fin 8) : Fin 10 := i.castAdd 2

/-- Destination cursor. -/
abbrev dst : Fin 10 := 8

/-- The common inclusive bound on a column sum. -/
abbrev limitReg : Fin 10 := 9

/-- Commit one scanned sum, advance the two cursors and restore the budget. -/
private def advance : Code .exact 10 :=
  let v := bank value
  let remaining := bank cap
  let source := bank src
  let count := bank len
  let unit := bank one
  ram_exact[
    v ← limitReg - remaining; *dst ← v; source ← source + count; unit ← #1;
    dst ← dst + unit; remaining ← limitReg ]

/-- Scan and commit the next column of claims. -/
private def column : Code .exact 10 := .seq (BoundedWordScan.sumCode.rename bank) advance

/-- The live registers on the boundary between two columns. -/
structure Ready (x : Data 10) (source count output limit : ℕ) : Prop where
  /-- Base of the next input column. -/
  source_eq : x.regs (bank src) = source
  /-- Number of entries in every column. -/
  len_eq : x.regs (bank len) = count
  /-- Address of the next packed output word. -/
  dst_eq : x.regs dst = output
  /-- Saved common limit for the next budget reset. -/
  limit_eq : x.regs limitReg = limit
  /-- The scan begins with the full budget. -/
  budget_eq : x.regs (bank cap) = limit

/-- A column whose exponents fit the common budget is written in linear time.
Every other memory word is preserved. -/
private theorem column_exec {w source count output limit : ℕ} (x : Data 10)
    (h : Ready x source count output limit) (hs : Fits w (source + count))
    (hd : Fits w (output + 1)) (hl : Fits w limit)
    (ht : wordSum x.mem source count ≤ limit) :
    ∃ y, ExecWithin w column x y (9 * count + 11) ∧
      Ready y (source + count) count (output + 1) limit ∧
      y.mem = Function.update x.mem output (wordSum x.mem source count) := by
  have h1 : Fits w 1 := hd.of_le (by omega)
  let total := wordSum x.mem source count
  obtain ⟨a, ha, ⟨hm, hsrc, hlen, hcap⟩, hf⟩ := ExecWithin.rename_post
    (x := x) (Q := fun z => z.mem = x.mem ∧ z.regs src = source ∧ z.regs len = count ∧
      z.regs cap = limit - total) (Fin.castAdd_injective 8 2) (by
      have hmem : ∀ j < count, Fits w ((x.comap bank).mem (source + j)) := fun j hj =>
        hl.of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hj)).trans ht)
      obtain ⟨z, hz, hm, hs', hl', hc, _, _⟩ := BoundedWordScan.sum_exec_remaining
        (x.comap bank) h.source_eq h.len_eq h.budget_eq hs hl hmem h1
      exact ⟨z, hz, hm, hs', hl', hc⟩)
  change a.mem = x.mem at hm
  change a.regs (bank src) = source at hsrc
  change a.regs (bank len) = count at hlen
  change a.regs (bank cap) = limit - total at hcap
  have hout := (hf dst (by decide)).trans h.dst_eq
  have hlim := (hf limitReg (by decide)).trans h.limit_eq
  have hsub : limit - (limit - total) = total := by dsimp [total]; omega
  have hfits := hl.of_le ht
  have finish : ∃ y, ExecWithin w advance a y 6 ∧
      Ready y (source + count) count (output + 1) limit ∧
      y.mem = Function.update x.mem output total := by
    wram_exec [advance, hcap, hlim, hsub, hfits, hout, hsrc, hlen]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      wram_simp [hcap, hlim, hsub, hout, hsrc, hlen, hm]
  obtain ⟨y, hy, hy'⟩ := finish
  exact ⟨y, (ha.seq hy).mono (by omega), hy'⟩

/-- The number of columns is fixed by the compressor's scalar list. Each column
reads its row count and address from registers. -/
def table : ℕ → Code .exact 10
  | 0 => .op (.copy dst dst)
  | n + 1 => .seq column (table n)

/-- Every packed output word is the sum of its physical input column. The table
can start with arbitrary scratch and destination contents; `hCount` bounds the live
row-count register even when `n = 0`, and every written output word fits in `w` bits. -/
theorem table_exec {w source count output limit : ℕ} (n : ℕ) (x : Data 10)
    (h : Ready x source count output limit)
    (hd : Fits w (output + n)) (hl : Fits w limit) (hCount : Fits w count)
    (sep : source + n * count ≤ output)
    (ht : ∀ i < n, wordSum x.mem (source + i * count) count ≤ limit) :
    ∃ y, ExecWithin w (table n) x y (n * (9 * count + 11) + 1) ∧
      Ready y (source + n * count) count (output + n) limit ∧
      (∀ i < n, y.mem (output + i) = wordSum x.mem (source + i * count) count) ∧
      (∀ k, k < output ∨ output + n ≤ k → y.mem k = x.mem k) ∧
      Fits w (y.regs (bank len)) ∧
      (∀ i < n, Fits w (y.mem (output + i))) := by
  induction n generalizing source output x with
  | zero =>
    refine ⟨x, by simpa [table] using (ExecWithin.copy_self (x := x) (d := dst) (w := w)
      (B := .exact)), by simpa using h, by simp, fun _ _ => rfl, h.len_eq.symm ▸ hCount, by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul] at sep
    have hpos : Fits w (source + count) := hd.of_le (by omega)
    obtain ⟨a, ha, hra, hma⟩ := column_exec x h hpos (hd.of_le (by omega)) hl
      (by simpa using ht 0 (Nat.zero_lt_succ _))
    have shift (i : ℕ) : source + count + i * count = source + (i + 1) * count := by
      rw [Nat.succ_mul]; omega
    have preserved (i : ℕ) (hi : i < n) :
        wordSum a.mem (source + count + i * count) count =
          wordSum x.mem (source + (i + 1) * count) count := by
      rw [shift, wordSum, wordSum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have bound := Nat.mul_le_mul_right count (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at bound ⊢
      rw [hma, Function.update_of_ne (by omega)]
    obtain ⟨y, hy, hry, hread, hframe, hlenFit, _⟩ := ih a hra
      (hd.of_le (by omega)) (by omega)
      (fun i hi => (preserved i hi).trans_le (ht _ (by omega)))
    have hvals : ∀ i < n + 1, y.mem (output + i) = wordSum x.mem (source + i * count) count := by
      intro i hi
      cases i with
      | zero => simpa [hma] using hframe output (Or.inl (by omega))
      | succ i =>
        have hval := (hread i (by omega)).trans (preserved i (by omega))
        convert hval using 1
        congr 1
        omega
    refine ⟨y, (ha.seq hy).mono (by simp only [Nat.succ_mul]; omega), ?_, hvals, ?_, hlenFit,
      fun i hi => (hvals i hi).symm ▸ hl.of_le (ht i hi)⟩
    · simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_comm count (n * count),
        Nat.add_comm 1 n] using hry
    · intro k hk
      rw [hframe k (by omega), hma, Function.update_of_ne (by omega)]

end Cslib.WordRAM.ClaimColumns
