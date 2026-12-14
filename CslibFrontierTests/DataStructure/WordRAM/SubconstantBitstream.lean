/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
import Mathlib.Tactic.FinCases

/-!
# Concrete and Native Word-RAM Tests for `Bitstream`

Direct tests of arbitrary-bit-offset bitstream access (`Bitstream`) toward `#5349`
([LiLiangYuZhou2024], Sections 3.4 and 5.2) via plain `public import`: pure cross-word
round-trip, disjoint-interval preservation, padded-block outside-word framing, word-boundedness
(`writeBitsAt_lt_two_pow`), two-word width-boundary behavior (`w = 8`, words `[0, 0, 1]`,
`bitPos = 7`, `k = 16` returning `0`), and shared-code native `ExecWithin 16` (`¬ReadsWidth`,
`y ≠ x`) checks for `writeBitsAtGenProg` and `readBitsAtGenProg` across cross-word (`k = 7`),
full-word (`k = w = 16`), and zero-width (`k = 0`) accesses. The cross-word case uses both
a nonzero base and a nonzero word offset, and checks independent expected memory words.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantBitstream

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-- Pure bitstream laws: cross-word round-trip (`bitPos = 13, k = 7` and `bitPos = 7, k = 16` at
`w = 16`), disjoint preservation, outside-block framing, word-boundedness, zero-width read/write,
and the documented two-word behavior beyond `k ≤ w` (`w = 8`, words `[0, 0, 1]`, `bitPos = 7`,
`k = 16` gives `0`). -/
theorem test_bitstream_pure_laws_and_two_word_boundary :
    let m₀ : ℕ → ℕ := fun addr => if addr = 0 then 1365 else if addr = 1 then 43690 else 777
    let m₁ := writeBitsAt 0 13 7 16 m₀ 93
    let m₂ := writeBitsAt 0 7 16 16 m₀ 46605
    let mZero := writeBitsAt 0 13 0 16 m₁ 0
    let mPad : ℕ → ℕ := fun addr => if addr < 4 then m₁ addr else 9999
    readBitsAt 0 13 7 16 m₁ = 93 ∧
    readBitsAt 0 13 7 16 mPad = 93 ∧
    readBitsAt 0 13 7 16 m₁ < 2 ^ 7 ∧
    readBitsAt 0 0 13 16 m₁ = readBitsAt 0 0 13 16 m₀ ∧
    readBitsAt 0 20 12 16 m₁ = readBitsAt 0 20 12 16 m₀ ∧
    m₁ 4 = m₀ 4 ∧
    (∀ addr, m₁ addr < 2 ^ 16) ∧
    readBitsAt 0 7 16 16 m₂ = 46605 ∧
    readBitsAt 0 0 7 16 m₂ = readBitsAt 0 0 7 16 m₀ ∧
    readBitsAt 0 23 9 16 m₂ = readBitsAt 0 23 9 16 m₀ ∧
    readBitsAt 0 13 0 16 mZero = 0 ∧
    readBitsAt 0 13 7 16 mZero = 93 ∧
    readBitsAt 0 7 16 8 (fun addr => if addr = 2 then 1 else 0) = 0 := by
  intro m₀ m₁ m₂ mZero mPad
  have hfit₀ : ∀ addr, m₀ addr < 2 ^ 16 := fun addr => by dsimp only [m₀]; split_ifs <;> decide
  have hself₁ : readBitsAt 0 13 7 16 m₁ = 93 :=
    readBitsAt_writeBitsAt_self 0 13 7 16 m₀ (by decide)
  have hpad : ∀ a, 0 ≤ a → a < 0 + packedWords 32 1 16 → mPad a = m₁ a := by
    intro a _ ha
    have hp : packedWords 32 1 16 = 4 := by decide
    dsimp only [mPad]
    exact ite_eq_left (by omega)
  refine ⟨hself₁, (readBitsAt_congr (totalBits := 32) (by decide) (by decide) hpad).trans hself₁,
    readBitsAt_lt 0 13 7 16 m₁,
    readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide)) m₀ 93,
    readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by decide)) m₀ 93,
    writeBitsAt_outside (totalBits := 32) (by decide) (by decide) m₀ 93 (by decide),
    fun addr => writeBitsAt_lt_two_pow (by decide) hfit₀ 93 addr,
    readBitsAt_writeBitsAt_self 0 7 16 16 m₀ (by decide),
    readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide)) m₀ 46605,
    readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by decide)) m₀ 46605,
    readBitsAt_writeBitsAt_self 0 13 0 16 m₁ (by decide),
    (readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by decide)) m₁ 0).trans hself₁,
    by decide⟩

/-- A single native writer and a single native reader each run the cross-word, full-word,
and zero-width cases. The cross-word access starts at address `base + 1 = 2`, changes words
`2` and `3`, and preserves the words before and after that pair. -/
theorem test_native_bitstream_shared_code_write_read :
    let access : Fin 3 → BitAccess := ![⟨1, 29, 7, 16⟩, ⟨0, 7, 16, 16⟩, ⟨1, 29, 0, 16⟩]
    let val : Fin 3 → ℕ := ![86, 46605, 0]
    let before : ℕ → ℕ := fun i => if i = 1 then 1365 else if i = 2 then 43690 else 777
    let after : Fin 3 → ℕ → ℕ :=
      ![Function.update (Function.update before 2 51882) 3 778,
        Function.update (Function.update before 0 1673) 1 1371, before]
    (∀ i, memoryCost (writeBitsAtGenProg (access i, val i)) ⟨before, 5⟩ = 4 ∧
      memoryCost (readBitsAtGenProg (access i)) ⟨after i, 5⟩ = 2) ∧
    (∃ (r : ℕ) (f : Fin r) (src : Fin 5 → Fin r) (c : Code .exact r), ¬c.ReadsWidth ∧
      ∀ i, ∃ (T : ℕ) (x y : Data r),
        x.regs ∘ src = WordEncoding.encode (access i, val i) ∧
        memoryState f x = ⟨before, 5⟩ ∧ ExecWithin 16 c x y T ∧
        memoryState f y = ⟨after i, 5⟩ ∧ (val i ≠ 0 → y ≠ x)) ∧
    (∃ (r : ℕ) (f : Fin r) (src : Fin 4 → Fin r) (res : Fin 1 → Fin r) (c : Code .exact r),
      ¬c.ReadsWidth ∧ ∀ i, ∃ (T : ℕ) (x y : Data r),
        x.regs ∘ src = WordEncoding.encode (access i) ∧ memoryState f x = ⟨after i, 5⟩ ∧
        ExecWithin 16 c x y T ∧ memoryState f y = ⟨after i, 5⟩ ∧
        y.regs (res 0) = val i ∧ (val i ≠ 0 → y ≠ x)) := by
  intro access val before after
  have hWord (i : Fin 3) : (access i).wordBits = 16 := by fin_cases i <;> decide
  have hWidth (i : Fin 3) : (access i).width ≤ 16 := by fin_cases i <;> decide
  have hPos (i : Fin 3) : (access i).bitPos < 32 := by fin_cases i <;> decide
  have hFrontier (i : Fin 3) : (access i).base + packedWords 32 1 16 ≤ 5 := by
    fin_cases i <;> decide
  have hBefore : Memory.WellFormed 16 ⟨before, 5⟩ :=
    ⟨by decide, fun j => by dsimp [before, Fits]; split_ifs <;> decide⟩
  have hWrite (i : Fin 3) :
      writeBitsAt (access i).base (access i).bitPos (access i).width 16 before (val i) =
        after i := by
    fin_cases i
    · change writeBitsAt 1 29 7 16 before 86 =
        Function.update (Function.update before 2 51882) 3 778
      funext j
      by_cases h₂ : j = 2
      · subst j
        decide
      by_cases h₃ : j = 3
      · subst j
        decide
      simp [writeBitsAt, writeBitSlice, h₂, h₃]
    · change writeBitsAt 0 7 16 16 before 46605 =
        Function.update (Function.update before 0 1673) 1 1371
      funext j
      by_cases h₀ : j = 0
      · subst j
        decide
      by_cases h₁ : j = 1
      · subst j
        decide
      simp [writeBitsAt, writeBitSlice, h₀, h₁]
    · change writeBitsAt 1 29 0 16 before 0 = before
      simp [writeBitsAt, writeBitSlice]
  have hRead (i : Fin 3) :
      readBitsAt (access i).base (access i).bitPos (access i).width 16 (after i) = val i := by
    fin_cases i <;> decide
  have hAfter (i : Fin 3) : Memory.WellFormed 16 ⟨after i, 5⟩ := by
    refine ⟨(show Fits 16 5 by decide), fun j => ?_⟩
    rw [← hWrite i]
    exact writeBitsAt_lt_two_pow (hWidth i) hBefore.mem_fits _ j
  refine ⟨fun i => ⟨memoryCost_writeBitsAtGenProg _ _ _, memoryCost_readBitsAtGenProg _ _⟩, ?_, ?_⟩
  · obtain ⟨r, _, f, src, _, c, hwidth, hrun⟩ := runNativeShared realizes_writeBitsAtGen
    refine ⟨r, f, src, c, hwidth, fun i => ?_⟩
    have hspec := writeBitsAtGenProg_framedTriple (totalBits := 32) (val := val i)
      (hWord i) (hWidth i) (hPos i) hBefore (hFrontier i)
    obtain ⟨x, y, _, hin, hx, hex, hy, _⟩ := hrun 16 (access i, val i) ⟨before, 5⟩
      (fun j => by fin_cases i <;> fin_cases j <;> decide) hBefore
      ⟨32, hWord i, by decide, hWidth i, hPos i, hFrontier i⟩ hspec.validHistory
    have hfinal : memoryState f y = ⟨after i, 5⟩ := by
      rw [hy, clientState_width, clientState_writeBitsAtGenProg, hWord i, hWrite i]
    refine ⟨_, x, y, hin, hx, hex, hfinal, fun hv heq => ?_⟩
    have hmem := congrArg Memory.State.mem (hx.symm.trans ((congrArg (memoryState f) heq).symm.trans
      hfinal))
    fin_cases i
    · exact (by decide : before 2 ≠ after 0 2) (congrFun hmem 2)
    · exact (by decide : before 0 ≠ after 1 0) (congrFun hmem 0)
    · exact hv rfl
  · obtain ⟨r, _, f, src, res, c, hwidth, hrun⟩ := runNativeShared realizes_readBitsAtGen
    refine ⟨r, f, src, res, c, hwidth, fun i => ?_⟩
    have hspec := readBitsAtGenProg_framedTriple (totalBits := 32)
      (hWord i) (by decide) (hPos i) (hFrontier i) (s := ⟨after i, 5⟩)
    obtain ⟨x, y, hinit, hin, hx, hex, hy, hout⟩ := hrun 16 (access i) ⟨after i, 5⟩
      (fun j => by fin_cases i <;> fin_cases j <;> decide) (hAfter i)
      ⟨32, hWord i, by decide, hWidth i, hPos i, hFrontier i⟩ hspec.validHistory
    have hresult : y.regs (res 0) = val i := by
      have h := hout 0
      rw [clientResult_width, clientResult_readBitsAtGenProg, hWord i, hRead i] at h
      exact h
    have hstate : memoryState f y = ⟨after i, 5⟩ := by
      rw [hy, clientState_width, clientState_readBitsAtGenProg]
    refine ⟨_, x, y, hin, hx, hex, hstate, hresult, fun hv => ?_⟩
    fin_cases i
    · exact ne_of_reg_ne_init hinit hresult hv (by decide) fun j => by fin_cases j <;> decide
    · exact ne_of_reg_ne_init hinit hresult hv (by decide) fun j => by fin_cases j <;> decide
    · exact (hv rfl).elim

end CslibFrontierTests.DataStructure.WordRAM.SubconstantBitstream

end
