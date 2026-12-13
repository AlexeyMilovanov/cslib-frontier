/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.CopyExact
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic.FinCases

/-!
# Native copying of an active description and query

The exact-basis program writes three consecutive arrays: the fixed serialized
description words, the replacement boundary field and the dense query. It reads
only the active words, so the clock is independent of unused reservation cells.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 19,
  proof of Theorem 12.2][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.DescriptionCopy.Append

open ArrayCopy

/-- Memory locations and lengths of the three source arrays and the destination. -/
structure Layout where
  /-- Base of the stored active program and advice. -/
  source : ℕ
  /-- Base of the supplied replacement index. -/
  index : ℕ
  /-- Base of the supplied dense exponent vector. -/
  exponent : ℕ
  /-- Base of the newly assembled input. -/
  output : ℕ
  /-- Number of fixed program and advice words. -/
  fixedWords : ℕ
  /-- Number of replacement index words. -/
  indexWords : ℕ
  /-- Number of dense exponent words. -/
  exponentWords : ℕ

/-- The active description ends just before the appended dense exponent. -/
def Layout.descriptionWords (L : Layout) : ℕ := L.fixedWords + L.indexWords

/-- Length of the compressor input, with description padding implicit. -/
def Layout.activeWords (L : Layout) : ℕ := L.descriptionWords + L.exponentWords

/-- First output word of the replacement index. -/
def Layout.indexOutput (L : Layout) : ℕ := L.output + L.fixedWords

/-- First output word of the dense exponent vector. -/
def Layout.exponentOutput (L : Layout) : ℕ := L.output + L.descriptionWords

/-- All sources are below the destination, which fits together with its reservation. -/
structure Layout.Valid (L : Layout) (w reserved : ℕ) : Prop where
  /-- Source for the fixed words is separate from the output. -/
  fixedBefore : L.source + L.fixedWords ≤ L.output
  /-- Source for the replacement index is separate from the output. -/
  indexBefore : L.index + L.indexWords ≤ L.output
  /-- Source for the exponents is separate from the output. -/
  exponentBefore : L.exponent + L.exponentWords ≤ L.output
  /-- Active words fit in the allotted input reservation. -/
  active_le : L.activeWords ≤ reserved
  /-- The one-past-end reservation address fits a machine word. -/
  end_fits : Fits w (L.output + reserved)

/-- Exact reads from the destination and the unchanged memory outside its active words. -/
structure Image (L : Layout) (source output : ℕ → ℕ) : Prop where
  /-- The original serialized prefix. -/
  fixedRead : ∀ i < L.fixedWords, output (L.output + i) = source (L.source + i)
  /-- The supplied replacement index. -/
  indexRead : ∀ i < L.indexWords, output (L.indexOutput + i) = source (L.index + i)
  /-- The supplied dense exponent vector. -/
  exponentRead : ∀ i < L.exponentWords, output (L.exponentOutput + i) = source (L.exponent + i)
  /-- All memory outside the active destination is preserved. -/
  outside : ∀ a, a < L.output ∨ L.output + L.activeWords ≤ a → output a = source a

/-- Register bank for the serialized prefix copy. -/
def prefixBank (i : Fin 7) : Fin 21 := Fin.castAdd 14 i
/-- Register bank for the replacement index copy. -/
def indexBank (i : Fin 7) : Fin 21 := Fin.natAdd 7 (Fin.castAdd 7 i)
/-- Register bank for the dense exponent copy. -/
def exponentBank (i : Fin 7) : Fin 21 := Fin.natAdd 14 i

/-- The same exact native code runs for every choice of layout, description and input words. -/
def code : Code .exact 21 :=
  .seq (exactProgram.rename prefixBank)
    (.seq (exactProgram.rename indexBank) (exactProgram.rename exponentBank))

/-- Initialize the three copy banks with the source, destination and length for each phase. -/
def initial (L : Layout) (mem : ℕ → ℕ) : Data 21 :=
  ⟨![L.source, L.output, L.fixedWords, 0, 0, 0, 0,
      L.index, L.indexOutput, L.indexWords, 0, 0, 0, 0,
      L.exponent, L.exponentOutput, L.exponentWords, 0, 0, 0, 0], mem⟩

/-- The three forward copies are linear in the number of active words. -/
def ticks (L : Layout) : ℕ := 7 * L.activeWords + 12

/-- The assembled native copy has thirty flat instructions before the caller's continuation. -/
theorem code_size : code.size = 30 := rfl

/-- The input machine state is bounded at any width satisfying the common reservation. -/
theorem initial_bounded {L : Layout} {w reserved : ℕ} (valid : L.Valid w reserved)
    (mem : ℕ → ℕ) (hmem : ∀ a, Fits w (mem a)) : (initial L mem).Bounded w := by
  have hp := valid.fixedBefore
  have hi := valid.indexBefore
  have hm := valid.exponentBefore
  have ha := valid.active_le
  unfold Layout.activeWords Layout.descriptionWords at ha
  have hSource : L.source ≤ L.output + reserved := by omega
  have hDest : L.output ≤ L.output + reserved := by omega
  have hFixedWords : L.fixedWords ≤ L.output + reserved := by omega
  have hIndex : L.index ≤ L.output + reserved := by omega
  have hIndexDest : L.indexOutput ≤ L.output + reserved := by
    unfold Layout.indexOutput
    omega
  have hIndexWords : L.indexWords ≤ L.output + reserved := by omega
  have hExp : L.exponent ≤ L.output + reserved := by omega
  have hExpDest : L.exponentOutput ≤ L.output + reserved := by
    unfold Layout.exponentOutput Layout.descriptionWords
    omega
  have hExpWords : L.exponentWords ≤ L.output + reserved := by omega
  refine ⟨fun j => valid.end_fits.of_le ?_, hmem⟩
  fin_cases j <;>
    first
    | exact hSource
    | exact hDest
    | exact hFixedWords
    | exact hIndex
    | exact hIndexDest
    | exact hIndexWords
    | exact hExp
    | exact hExpDest
    | exact hExpWords
    | exact Nat.zero_le _

/-- A reserved input gives an immediate linear bound on the native clock. -/
theorem ticks_le {L : Layout} {reserved : ℕ} (h : L.activeWords ≤ reserved) :
    ticks L ≤ 7 * reserved + 12 := by
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

/-- Copying any of the three source arrays preserves the word bound in every cell. -/
theorem Image.fits {w : ℕ} {L : Layout} {mem out : ℕ → ℕ} (image : Image L mem out)
    (hmem : ∀ i, Fits w (mem i)) (j : ℕ) : Fits w (out j) := by
  by_cases h : j < L.output ∨ L.output + L.activeWords ≤ j
  · rw [image.outside _ h]
    exact hmem _
  unfold Layout.activeWords Layout.descriptionWords at h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show L.output ≤ j by omega)
  rcases lt_or_ge i L.fixedWords with hi | hi
  · rw [image.fixedRead _ hi]
    exact hmem _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rcases lt_or_ge k L.indexWords with hk | hk
  · rw [← Nat.add_assoc]
    change Fits w (out (L.indexOutput + k))
    rw [image.indexRead _ hk]
    exact hmem _
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  have ht : t < L.exponentWords := by omega
  rw [← Nat.add_assoc L.fixedWords, ← Nat.add_assoc]
  change Fits w (out (L.exponentOutput + t))
  rw [image.exponentRead _ ht]
  exact hmem _

private theorem phase {r w s d n : ℕ} (x : Data r) (bank : Fin 7 → Fin r)
    (injective : bank.Injective) (hs : x.regs (bank src) = s)
    (hd : x.regs (bank dst) = d) (hn : x.regs (bank len) = n) (h1 : Fits w 1)
    (hsrc : Fits w (s + n)) (hdst : Fits w (d + n)) (hsep : s + n ≤ d) :
    ∃ y, ExecWithin w (exactProgram.rename bank) x y (7 * n + 4) ∧
      y.mem = copyPrefix x.mem s d n ∧
      ∀ i, (∀ j, bank j ≠ i) → y.regs i = x.regs i := by
  have hS : (x.comap bank).regs src = s := hs
  have hD : (x.comap bank).regs dst = d := hd
  have hN : (x.comap bank).regs len = n := hn
  apply ExecWithin.rename_post (Q := fun y => y.mem = copyPrefix x.mem s d n) injective
  obtain ⟨y, hy, hm, _⟩ := exec_exact_with_registers (x.comap bank) h1
    (by simpa only [hS, hN] using hsrc) (by simpa only [hD, hN] using hdst)
    (Or.inl (by simpa only [hS, hD, hN] using hsep))
  exact ⟨y, by simpa only [hN] using hy, by simpa only [hS, hD, hN, Data.comap_mem] using hm⟩

private theorem prefix_ne_index (i j : Fin 7) : prefixBank i ≠ indexBank j := by
  intro h
  have he : i.val = 7 + j.val := congrArg Fin.val h
  omega

private theorem prefix_ne_exponent (i j : Fin 7) : prefixBank i ≠ exponentBank j := by
  intro h
  have he : i.val = 14 + j.val := congrArg Fin.val h
  omega

private theorem index_ne_exponent (i j : Fin 7) : indexBank i ≠ exponentBank j := by
  intro h
  have he : 7 + i.val = 14 + j.val := congrArg Fin.val h
  omega

/-- The fixed native routine performs the three copies, preserving all source words and
leaving every unused destination cell untouched. -/
theorem exec {L : Layout} {w reserved : ℕ} (valid : L.Valid w reserved) (mem : ℕ → ℕ)
    (h1 : Fits w 1) :
    ∃ y, ExecWithin w code (initial L mem) y (ticks L) ∧ Image L mem y.mem := by
  let x := initial L mem
  have hl := valid.active_le
  have hs₁ := valid.fixedBefore
  have hs₂ := valid.indexBefore
  have hs₃ := valid.exponentBefore
  unfold Layout.activeWords Layout.descriptionWords at hl
  have hd₁ : L.output + L.fixedWords ≤ L.output + reserved := by omega
  have hd₂ : L.indexOutput + L.indexWords ≤ L.output + reserved := by
    unfold Layout.indexOutput
    omega
  have hd₃ : L.exponentOutput + L.exponentWords ≤ L.output + reserved := by
    unfold Layout.exponentOutput Layout.descriptionWords
    omega
  obtain ⟨a, ha, hm₁, hr₁⟩ := phase (s := L.source) (d := L.output) (n := L.fixedWords)
    x prefixBank (Fin.castAdd_injective 7 14)
    (rfl : x.regs (prefixBank src) = L.source) (rfl : x.regs (prefixBank dst) = L.output)
    (rfl : x.regs (prefixBank len) = L.fixedWords) h1
    (valid.end_fits.of_le (by omega)) (valid.end_fits.of_le hd₁) hs₁
  rw [show x.mem = mem from rfl] at hm₁
  have ri (i : Fin 7) : a.regs (indexBank i) = x.regs (indexBank i) :=
    hr₁ _ fun j => prefix_ne_index j i
  obtain ⟨b, hb, hm₂, hr₂⟩ := phase (s := L.index) (d := L.indexOutput) (n := L.indexWords)
    a indexBank ((Fin.natAdd_injective 14 7).comp (Fin.castAdd_injective 7 7))
    ((ri src).trans (rfl : x.regs (indexBank src) = L.index))
    ((ri dst).trans (rfl : x.regs (indexBank dst) = L.indexOutput))
    ((ri len).trans (rfl : x.regs (indexBank len) = L.indexWords)) h1
    (valid.end_fits.of_le (by omega)) (valid.end_fits.of_le hd₂)
    (hs₂.trans (Nat.le_add_right ..))
  have re (i : Fin 7) : b.regs (exponentBank i) = x.regs (exponentBank i) :=
    (hr₂ _ fun j => index_ne_exponent j i).trans (hr₁ _ fun j => prefix_ne_exponent j i)
  obtain ⟨y, hy, hm₃, _⟩ := phase (s := L.exponent) (d := L.exponentOutput) (n := L.exponentWords)
    b exponentBank (Fin.natAdd_injective 7 14)
    ((re src).trans (rfl : x.regs (exponentBank src) = L.exponent))
    ((re dst).trans (rfl : x.regs (exponentBank dst) = L.exponentOutput))
    ((re len).trans (rfl : x.regs (exponentBank len) = L.exponentWords)) h1
    (valid.end_fits.of_le (by omega)) (valid.end_fits.of_le hd₃)
    (hs₃.trans (Nat.le_add_right ..))
  have exactClock : 7 * L.fixedWords + 4 + (7 * L.indexWords + 4 + (7 * L.exponentWords + 4)) =
      ticks L := by
    simp only [ticks, Layout.activeWords, Layout.descriptionWords, Nat.mul_add]
    omega
  refine ⟨y, exactClock ▸ ha.seq (hb.seq hy), ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    rw [hm₃, copyPrefix_outside (by unfold Layout.exponentOutput Layout.descriptionWords; omega),
      hm₂, copyPrefix_outside (by unfold Layout.indexOutput; omega), hm₁, copyPrefix_read hi]
  · intro i hi
    rw [hm₃, copyPrefix_outside (by
      unfold Layout.indexOutput Layout.exponentOutput Layout.descriptionWords
      omega), hm₂, copyPrefix_read hi, hm₁, copyPrefix_outside (by omega)]
  · intro i hi
    rw [hm₃, copyPrefix_read hi, hm₂,
      copyPrefix_outside (by unfold Layout.indexOutput; omega), hm₁,
      copyPrefix_outside (by omega)]
  · intro a ha
    unfold Layout.activeWords Layout.descriptionWords at ha
    rw [hm₃, copyPrefix_outside (by unfold Layout.exponentOutput Layout.descriptionWords; omega),
      hm₂, copyPrefix_outside (by unfold Layout.indexOutput; omega),
      hm₁, copyPrefix_outside (by omega)]

end Cslib.WordRAM.DescriptionCopy.Append

end
