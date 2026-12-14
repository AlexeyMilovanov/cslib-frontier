/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordLeafCheck
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordLeafTally
public import CslibFrontier.Computability.WordRAM.Allocation
import CslibFrontier.Computability.WordRAM.CodeSize
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Fixed native leaf check with a reusable counter bank

The per-processor routine clears a dense bank, counts the inputs of its leaves and
compares the result with the signed wiring word. Both input streams are read-only.

## Main results

* `clear_exec` resets the counter bank in the exact instruction set.
* `code_size` gives the size of the entire program.
* `exec` identifies the verdict, records the final histogram and bounds the running time.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.LeafProcessor

open Cslib.WordRAM

private def clearBody : Code .exact 4 :=
  .seq (.op (.store 0 2)) (.op (.exactBin .add 0 0 3))

/-- Fixed-width exact-basis loop clearing a contiguous counter bank. -/
def clearCode : Code .exact 4 := .loop (.lt 0 1) clearBody

/-- The clear loop has five flat instructions. -/
theorem clearCode_size : clearCode.size = 5 := by
  unfold clearCode
  rfl

/-- The clear loop holds its current address, stopping address, zero and one. -/
@[expose] def clearInput (base count : ℕ) (mem : ℕ → ℕ) : Data 4 :=
  ⟨![base, base + count, 0, 1], mem⟩

/-- Resetting `k` arbitrary cells takes `4 * k + 2` ticks. -/
theorem clear_exec {w : ℕ} (base k : ℕ) (mem : ℕ → ℕ) (hfit : Fits w (base + k)) :
    ∃ y, Exec w clearCode (clearInput base k mem) y (4 * k + 2) ∧ y.mem = clear mem base k := by
  let xs (i : ℕ) : Data 4 := ⟨![base + i, base + k, 0, 1], clear mem base i⟩
  have hbody (i : ℕ) (hi : i < k) : Exec w clearBody (xs i) (xs (i + 1)) 2 := by
    have ha : Fits w (base + i + 1) := by fits
    refine WP.Exact.exec ?_
    wram_exec [clearBody, xs, ha]
    · apply Data.ext
      · funext j
        fin_cases j <;> rfl
      · exact (clear_succ mem base i).symm
    · exact ha
  have hgo (i : ℕ) (hi : i < k) : (Cond.lt 0 1).Holds (xs i) := by
    change base + i < base + k
    omega
  have hstop : ¬(Cond.lt 0 1).Holds (xs k) := by
    change ¬base + k < base + k
    omega
  have hstart : xs 0 = clearInput base k mem := by simp [xs, clearInput]
  have h := Exec.loop xs k 2 hgo hstop hbody
  rw [hstart, show k * (2 + 2) + 2 = 4 * k + 2 by omega] at h
  exact ⟨xs k, h, rfl⟩

private def clearBank (i : Fin 4) : Fin 24 := Fin.castAdd 20 i
private def tallyBank (i : Fin 10) : Fin 24 := Fin.natAdd 4 (Fin.castAdd 10 i)
private def checkBank (i : Fin 10) : Fin 24 := Fin.natAdd 4 (Fin.natAdd 10 i)

/-- The one-bit verdict of the fixed per-processor program. -/
abbrev verdict : Fin 24 := 17

/-- Reset the leaf bank, count the validated records and check the wiring word. -/
def code : Code .exact 24 :=
  .seq (clearCode.rename clearBank) <|
    .seq (LeafTally.code.rename tallyBank) (LeafCheck.code.rename checkBank)

/-- The leaf processor has thirty-eight flat instructions, independent of the input dimensions. -/
theorem code_size : code.size = 38 := by
  simp only [code, Code.size_seq, Code.size_rename, clearCode_size,
    LeafTally.code_size, LeafCheck.code_size]

/-- Initialize the three leaf processor register banks from the three memory intervals. -/
@[expose] def initial (src word base rows n : ℕ) (mem : ℕ → ℕ) : Data 24 :=
  ⟨fun i => Fin.addCases (clearInput base (n * 2) mem).regs (fun j => Fin.addCases
    (LeafTally.initial src rows base mem).regs (LeafCheck.initial word base n mem).regs j) i, mem⟩

/-- The native verifier resets its scratch on every call. It preserves the source records,
the wiring word and all other memory outside the leaf counters. Its verdict is one precisely
when the input histogram is the exponent of the signed wiring word. -/
theorem exec {s n w : ℕ} (word : Fin n → Bool) (xs : List (Param (n * 2) s n))
    (src wordBase base : ℕ) (mem : ℕ → ℕ)
    (hsrc : src + 6 * xs.length ≤ base) (hword : wordBase + n ≤ base)
    (hfit : Fits w (base + n * 2))
    (hrows : ∀ i (hi : i < xs.length) (j : Fin 6), mem (src + 6 * i + j.val) = encode xs[i] j)
    (hbits : ∀ i : Fin n, mem (wordBase + i.val) = (word i).toNat) :
    ∃ y, ExecWithin w code (initial src wordBase base xs.length n mem) y
        (12 * xs.length + 22 * n + 6) ∧
      (y.regs verdict = 1 ↔ inputHistogram xs = parseExponent word) ∧
      (∀ i : Fin (n * 2), y.mem (base + i.val) = inputHistogram xs i) ∧
      ∀ j, j < base ∨ base + n * 2 ≤ j → y.mem j = mem j := by
  let x := initial src wordBase base xs.length n mem
  have hx : x.comap clearBank = clearInput base (n * 2) mem := by
    refine Data.ext (funext fun i => ?_) rfl
    simp only [x, initial, Data.comap_regs, clearBank, Fin.addCases_left]
  obtain ⟨z, hz, hzero⟩ := clear_exec base (n * 2) mem hfit
  let xz := z.extend clearBank x
  have hzt := Exec.rename (Fin.castAdd_injective 4 20) (hx.symm ▸ hz)
  have hframe (j : ℕ) (hj : j < base ∨ base + n * 2 ≤ j) : z.mem j = mem j := by
    rw [hzero]
    exact clear_of_not_owns (show ¬(base ≤ j ∧ j < base + n * 2) by omega)
  have hinit (i : Fin (n * 2)) : z.mem (base + i.val) = 0 := by
    rw [hzero]
    exact clear_of_owns ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩
  have hrows' (i : ℕ) (hi : i < xs.length) (j : Fin 6) :
      z.mem (src + 6 * i + j.val) = encode xs[i] j :=
    (hframe _ (Or.inl (by have := j.isLt; omega))).trans (hrows i hi j)
  have hwidth : Fits w xs.length := by fits
  obtain ⟨t, ht, htally, htframe⟩ := LeafTally.exec xs src base z.mem hsrc hfit
    (fun i => by simpa only [hinit i, Nat.zero_add] using hwidth) hrows'
  have hb : xz.comap tallyBank = LeafTally.initial src xs.length base z.mem := by
    refine Data.ext (funext fun i => ?_) rfl
    rw [Data.comap_regs, Data.extend_regs_of_forall_ne z x _
      (fun j => by fin_index [clearBank, tallyBank])]
    simp only [x, initial, tallyBank, Fin.addCases_right, Fin.addCases_left]
    rfl
  let xt := t.extend tallyBank xz
  have hn : Function.Injective tallyBank :=
    (Fin.natAdd_injective 20 4).comp (Fin.castAdd_injective 10 10)
  have htt := ExecWithin.rename hn (hb.symm ▸ ht)
  have hbc : xt.comap checkBank = LeafCheck.initial wordBase base n t.mem := by
    refine Data.ext (funext fun i => ?_) rfl
    rw [Data.comap_regs, Data.extend_regs_of_forall_ne t xz _
      (fun j => by fin_index [tallyBank, checkBank]),
      Data.extend_regs_of_forall_ne z x _ (fun j => by fin_index [clearBank, checkBank])]
    simp only [x, initial, checkBank, Fin.addCases_right]
    rfl
  have hfinal (j : ℕ) (hj : j < base ∨ base + n * 2 ≤ j) : t.mem j = mem j :=
    (htframe j hj).trans (hframe j hj)
  have hbits' (i : Fin n) : t.mem (wordBase + i.val) = (word i).toNat :=
    (hfinal _ (Or.inl (by have := i.isLt; omega))).trans (hbits i)
  have hcount (i : Fin (n * 2)) : t.mem (base + i.val) = inputHistogram xs i := by
    simpa only [hinit i, Nat.zero_add] using htally i
  obtain ⟨c, hc, hmem, _, hout⟩ := LeafCheck.exec (w := w) n t.mem wordBase base
    (by fits) (by simpa only [Nat.mul_comm] using hfit)
    (fun i => by rw [hbits']; exact Bool.toNat_le _)
  let y := c.extend checkBank xt
  have hf : Function.Injective checkBank :=
    (Fin.natAdd_injective 20 4).comp (Fin.natAdd_injective 10 10)
  have hc' := ExecWithin.rename hf (hbc.symm ▸ hc)
  have hy : y.regs verdict = c.regs LeafCheck.verdict :=
    hf.extend_apply _ _ LeafCheck.verdict
  have hymem : y.mem = t.mem := hmem
  refine ⟨y, (hzt.within.seq (htt.seq hc')).mono (by omega), ?_, ?_, ?_⟩
  · rw [hy, hout]
    exact LeafCheck.pairs_iff_exponent word (inputHistogram xs) t.mem wordBase base hbits' hcount
  · simpa only [hymem] using hcount
  · simpa only [hymem] using hfinal

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.LeafProcessor

end
