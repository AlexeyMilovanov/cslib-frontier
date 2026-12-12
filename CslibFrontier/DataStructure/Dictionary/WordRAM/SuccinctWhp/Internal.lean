/-
Copyright (c) 2026 Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSeedCheckProg.InitFast
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpTickHealProg
public import CslibFrontier.DataStructure.WordRAM.Randomized.HighProbability
import CslibFrontier.Computability.WordRAM.Width

/-!
# Internal Register-Bank Wiring and Sub-Program Builders for `WordRAM.SuccinctWhp`

Internal register layout, parameter-loading helpers, and compiled sub-program builders shared
between `WordRAM.SuccinctWhp.Exec` and `WordRAM.SuccinctWhp`. This module is imported privately
by `WordRAM.SuccinctWhp` and is never re-exported publicly.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM Cslib.DataStructure.WordRAM.Randomized
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-- Parameter-free scratch register bank size dominating `realizes_initFastGen` and
`realizes_whpStepPureGen`. -/
@[expose] noncomputable def scratchWhp : ℕ :=
  max (0 + realizes_initFastGen.scratchSize + 1)
    (2 + realizes_whpStepPureGen.scratchSize + 1)

/-- Canonical embedding `Fin 132 → Fin (132 + scratchWhp)` for fixed hash, control, ABI, and
parameter registers. -/
@[expose] noncomputable def sReg : Fin 132 → Fin (132 + scratchWhp) :=
  Fin.castLE (Nat.le_add_right 132 _)

theorem sReg_injective : Function.Injective sReg :=
  Fin.castLE_injective _

private theorem sReg_inj {i j : Fin 132} : sReg i = sReg j ↔ i = j :=
  sReg_injective.eq_iff

theorem sReg_ne {i j : Fin 132} (h : i ≠ j) : sReg i ≠ sReg j :=
  fun heq => h (sReg_injective heq)

@[simp] theorem update_sReg (f : Fin (132 + scratchWhp) → ℕ) (j : Fin 132) (v : ℕ)
    (i : Fin 132) :
    Function.update f (sReg j) v (sReg i) = if i = j then v else f (sReg i) := by
  simp only [Function.update_apply, sReg_inj]

theorem set_regs_sReg_ne (x : Data (132 + scratchWhp)) {i j : Fin 132} (h : i ≠ j) (v : ℕ) :
    (x.set (sReg j) v).regs (sReg i) = x.regs (sReg i) := by
  rw [Data.set_regs, Function.update_of_ne (sReg_ne h)]

/-- Embedding `Fin 12 → Fin (132 + scratchWhp)` (`0..11`) for
`BitPackedDoubleTabulation.resampleCode`. -/
@[expose] noncomputable def resampleReg : Fin 12 → Fin (132 + scratchWhp) :=
  Fin.castLE (by omega)

theorem resampleReg_injective : Function.Injective resampleReg :=
  Fin.castLE_injective _

theorem notMem_range_resampleReg {r : Fin (132 + scratchWhp)} (hr : 12 ≤ r.val) :
    r ∉ Set.range resampleReg := by
  rintro ⟨i, rfl⟩
  have := i.isLt
  dsimp only [resampleReg, Fin.val_castLE] at hr
  omega

/-- Persistent base-address register `16` (`sReg 16`). -/
noncomputable abbrev baseReg : Fin (132 + scratchWhp) := sReg 16

/-- Scratch pointer register `18` (`sReg 18`) for `allocSpan` and `zeroFillCode`. -/
noncomputable abbrev curReg : Fin (132 + scratchWhp) := sReg 18

/-- Constant-`0` scratch register `19` (`sReg 19`) for `zeroFillCode`. -/
noncomputable abbrev zeroReg : Fin (132 + scratchWhp) := sReg 19

/-- Constant-`1` scratch register `20` (`sReg 20`) for `zeroFillCode`. -/
noncomputable abbrev oneReg : Fin (132 + scratchWhp) := sReg 20

/-- Input operation-tag register `21` (`0` = `query`, `1` = `insert`, `2` = `delete`). -/
noncomputable abbrev tagReg : Fin (132 + scratchWhp) := sReg 21

/-- Input key register `22` (`u.val`). -/
noncomputable abbrev argUReg : Fin (132 + scratchWhp) := sReg 22

/-- Input value register `23` (`v` for `insert`, `0` otherwise). -/
noncomputable abbrev argVReg : Fin (132 + scratchWhp) := sReg 23

/-- Register block `32..99` holding the 68 words of `WhpCoreParams` during `initFastCode`. -/
@[expose] noncomputable def coreParamReg (i : Fin 68) : Fin (132 + scratchWhp) :=
  sReg ⟨32 + i.val, by omega⟩

@[simp] theorem val_coreParamReg (i : Fin 68) : (coreParamReg i).val = 32 + i.val := rfl

/-- Register block `32..131` holding the 100 encoded words of `WhpParams` during `opCode`. -/
@[expose] noncomputable def whpParamReg (i : Fin (WordEncoding.width WhpParams)) :
    Fin (132 + scratchWhp) :=
  sReg ⟨32 + i.val, by
    have := i.isLt
    change i.val < 68 + (16 + 16) at this
    omega⟩

@[simp] theorem val_whpParamReg (i : Fin (WordEncoding.width WhpParams)) :
    (whpParamReg i).val = 32 + i.val := rfl

/-- Load `vals ⟨0, _⟩ .. vals ⟨k, _⟩` into `reg ⟨0, _⟩ .. reg ⟨k, _⟩` in `k + 1` `const`
instructions. -/
@[expose] noncomputable def loadVecUpTo {m : ℕ} (reg : Fin m → Fin (132 + scratchWhp))
    (vals : Fin m → ℕ) : (k : ℕ) → k < m → Code .exact (132 + scratchWhp)
  | 0, hk => .op (.const (reg ⟨0, hk⟩) (vals ⟨0, hk⟩))
  | k + 1, hk =>
    .seq (loadVecUpTo reg vals k (by omega))
         (.op (.const (reg ⟨k + 1, hk⟩) (vals ⟨k + 1, hk⟩)))

theorem size_loadVecUpTo {m : ℕ} (reg : Fin m → Fin (132 + scratchWhp)) (vals : Fin m → ℕ)
    (k : ℕ) (hk : k < m) : (loadVecUpTo reg vals k hk).size = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) (ih (Nat.lt_of_succ_lt hk))

/-- Load all 68 words of `mkWhpCoreParams c U V w n_max` into `coreParamReg` in 68 instructions. -/
@[expose] noncomputable def loadCoreParamsCode (c U V w n_max : ℕ) :
    Code .exact (132 + scratchWhp) :=
  loadVecUpTo coreParamReg (mkWhpCoreParams c U V w n_max) 67 (by decide)

/-- Load all 100 encoded words of `mkWhpParams c U V w n_max` into `whpParamReg` in 100
instructions. -/
@[expose] noncomputable def loadWhpParamsCode (c U V w n_max : ℕ) :
    Code .exact (132 + scratchWhp) :=
  loadVecUpTo whpParamReg (WordEncoding.encode (α := WhpParams) (mkWhpParams c U V w n_max))
    99 (by change 99 < 68 + (16 + 16); decide)

/-- Source register map `Fin.append coreParamReg ![baseReg]` for `initFastGenProg`. -/
@[expose] noncomputable def srcInit :
    Fin (WordEncoding.width (WhpCoreParams × ℕ)) → Fin (132 + scratchWhp) :=
  Fin.append coreParamReg ![baseReg]

/-- Scratch register map for `initFastGenProg` at `132 + j.val`. -/
@[expose] noncomputable def tmpInit
    (j : Fin (0 + realizes_initFastGen.scratchSize + 1)) : Fin (132 + scratchWhp) :=
  ⟨132 + j.val, by
    have := j.isLt
    dsimp only [scratchWhp]
    omega⟩

@[simp] theorem val_tmpInit (j : Fin (0 + realizes_initFastGen.scratchSize + 1)) :
    (tmpInit j).val = 132 + j.val := rfl

/-- Emitted native code for `initFastGenProg`. -/
@[expose] noncomputable def initFastCode : Code .exact (132 + scratchWhp) :=
  realizes_initFastGen.code (sReg 17) srcInit tmpInit

/-- Source register map for `whpStepPureGenProg` (`(((wp, base), opTag), (u_val, v_val))`). -/
@[expose] noncomputable def srcStep :
    Fin (WordEncoding.width (((WhpParams × ℕ) × ℕ) × (ℕ × ℕ))) → Fin (132 + scratchWhp) :=
  Fin.append
    (Fin.append (Fin.append whpParamReg ![baseReg]) ![tagReg])
    (Fin.append ![argUReg] ![argVReg])

/-- Scratch and output register map for `whpStepPureGenProg`, placing outputs `0, 1` in
`sReg 25` (`resTagReg`) and `sReg 26` (`resValReg`) and scratch registers at `132 + j.val`. -/
@[expose] noncomputable def tmpStep
    (j : Fin (2 + realizes_whpStepPureGen.scratchSize + 1)) : Fin (132 + scratchWhp) :=
  if j.val = 0 then sReg 25
  else if j.val = 1 then sReg 26
  else ⟨132 + j.val, by
    have := j.isLt
    dsimp only [scratchWhp]
    omega⟩

@[simp] theorem val_tmpStep (j : Fin (2 + realizes_whpStepPureGen.scratchSize + 1)) :
    (tmpStep j).val = if j.val = 0 then 25 else if j.val = 1 then 26 else 132 + j.val := by
  dsimp only [tmpStep]
  split_ifs <;> rfl

/-- Emitted native code for `whpStepPureGenProg`. -/
@[expose] noncomputable def stepCode : Code .exact (132 + scratchWhp) :=
  realizes_whpStepPureGen.code (sReg 17) srcStep tmpStep

/-- Load `baseReg + off` into `sReg 0` (`resampleReg 0`) in 2 instructions. -/
@[expose] noncomputable def setResampleBaseCode (off : ℕ) : Code .exact (132 + scratchWhp) :=
  .seq (.op (.const (sReg 0) off))
       (.op (.exactBin .add (sReg 0) baseReg (sReg 0)))

/-- Resample the bucket double-tabulation seed at `base + offHashBkt`. -/
@[expose] noncomputable def resampleBktCode (c U w n_max : ℕ) : Code .exact (132 + scratchWhp) :=
  (BitPackedDoubleTabulation.resampleCode w (w0Whp U) (cTabWhp c) (dTabWhp c)
    (bCharWhp n_max) (bWhp n_max)).rename resampleReg

/-- Resample the fingerprint double-tabulation seed at `base + offHashFp c w n_max`. -/
@[expose] noncomputable def resampleFpCode (c U w n_max : ℕ) : Code .exact (132 + scratchWhp) :=
  (BitPackedDoubleTabulation.resampleCode w (w0Whp U) (cTabWhp c) (dTabWhp c)
    (bCharWhp n_max) (fpBitsWhp n_max)).rename resampleReg

/-- Large-regime (`whpThreshold c ≤ n_max`) self-contained setup code: samples both
double-tabulation hash seeds into `[base + offHashBkt, base + offQuotWhp c w n_max)` and runs
`loadCoreParamsCode` followed by `initFastCode`. -/
@[expose] noncomputable def initLargeCode (c U V w n_max : ℕ) : Code .exact (132 + scratchWhp) :=
  .seq
    (.seq
      (.seq (setResampleBaseCode offHashBkt) (resampleBktCode c U w n_max))
      (.seq (setResampleBaseCode (offHashFp c w n_max)) (resampleFpCode c U w n_max)))
    (.seq (loadCoreParamsCode c U V w n_max) initFastCode)

private theorem val_srcInit (i : Fin (WordEncoding.width (WhpCoreParams × ℕ))) :
    (srcInit i).val = 16 ∨ (32 ≤ (srcInit i).val ∧ (srcInit i).val < 100) := by
  dsimp only [srcInit]
  refine i.addCases (fun i₀ => ?_) (fun i₁ => ?_)
  · rw [Fin.append_left, val_coreParamReg]
    right
    omega
  · rw [Fin.append_right]
    fin_cases i₁
    left
    rfl

theorem tmpInit_injective : Function.Injective tmpInit := fun _ _ h => by
  have hv := (val_tmpInit _).symm.trans ((congrArg Fin.val h).trans (val_tmpInit _))
  exact Fin.ext (by omega)

theorem srcInit_ne_tmpInit (i : Fin (WordEncoding.width (WhpCoreParams × ℕ)))
    (j : Fin (0 + realizes_initFastGen.scratchSize + 1)) :
    srcInit i ≠ tmpInit j := fun h => by
  have hv := (congrArg Fin.val h).trans (val_tmpInit j)
  have hs := val_srcInit i
  omega

theorem tmpInit_ne_frontier (j : Fin (0 + realizes_initFastGen.scratchSize + 1)) :
    tmpInit j ≠ sReg 17 := fun h => by
  have hv : (tmpInit j).val = 17 := congrArg Fin.val h
  rw [val_tmpInit] at hv
  omega

theorem srcInit_ne_frontier (i : Fin (WordEncoding.width (WhpCoreParams × ℕ))) :
    srcInit i ≠ sReg 17 := fun h => by
  have hv : (srcInit i).val = 17 := congrArg Fin.val h
  have hs := val_srcInit i
  omega

private theorem val_srcStep
    (i : Fin (WordEncoding.width (((WhpParams × ℕ) × ℕ) × (ℕ × ℕ)))) :
    (srcStep i).val ∈ ({16, 21, 22, 23} : Set ℕ) ∨
      (32 ≤ (srcStep i).val ∧ (srcStep i).val < 132) := by
  dsimp only [srcStep]
  refine i.addCases (fun i₀ => ?_) (fun i₁ => ?_)
  · rw [Fin.append_left]
    refine i₀.addCases (fun j₀ => ?_) (fun j₁ => ?_)
    · rw [Fin.append_left]
      refine j₀.addCases (fun k₀ => ?_) (fun k₁ => ?_)
      · rw [Fin.append_left, val_whpParamReg]
        have hk := k₀.isLt
        change k₀.val < 68 + (16 + 16) at hk
        right
        omega
      · rw [Fin.append_right]
        fin_cases k₁
        exact Or.inl (Or.inl rfl)
    · rw [Fin.append_right]
      fin_cases j₁
      exact Or.inl (Or.inr (Or.inl rfl))
  · rw [Fin.append_right]
    refine i₁.addCases (fun j₀ => ?_) (fun j₁ => ?_)
    · rw [Fin.append_left]
      fin_cases j₀
      exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    · rw [Fin.append_right]
      fin_cases j₁
      exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))

theorem tmpStep_injective : Function.Injective tmpStep := by
  intro a b h
  have hv := congrArg Fin.val h
  rw [val_tmpStep, val_tmpStep] at hv
  split_ifs at hv <;> exact Fin.ext (by omega)

theorem srcStep_ne_tmpStep
    (i : Fin (WordEncoding.width (((WhpParams × ℕ) × ℕ) × (ℕ × ℕ))))
    (j : Fin (2 + realizes_whpStepPureGen.scratchSize + 1)) :
    srcStep i ≠ tmpStep j := fun h => by
  have hv := (congrArg Fin.val h).trans (val_tmpStep j)
  have hs := val_srcStep i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  split_ifs at hv <;> omega

theorem tmpStep_ne_frontier (j : Fin (2 + realizes_whpStepPureGen.scratchSize + 1)) :
    tmpStep j ≠ sReg 17 := fun h => by
  have hv : (tmpStep j).val = 17 := congrArg Fin.val h
  rw [val_tmpStep] at hv
  split_ifs at hv <;> omega

theorem srcStep_ne_frontier
    (i : Fin (WordEncoding.width (((WhpParams × ℕ) × ℕ) × (ℕ × ℕ)))) :
    srcStep i ≠ sReg 17 := fun h => by
  have hv : (srcStep i).val = 17 := congrArg Fin.val h
  have hs := val_srcStep i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  omega

private theorem not_readsWidth_loadVecUpTo {m : ℕ} (reg : Fin m → Fin (132 + scratchWhp))
    (vals : Fin m → ℕ) (k : ℕ) (hk : k < m) :
    ¬(loadVecUpTo reg vals k hk).ReadsWidth := by
  induction k with
  | zero => simp [loadVecUpTo, Code.ReadsWidth, Op.ReadsWidth]
  | succ k ih =>
    simp only [loadVecUpTo, Code.ReadsWidth, Op.ReadsWidth, or_false]
    exact ih (by omega)

theorem not_readsWidth_initLargeCode (c U V w n_max : ℕ) :
    ¬(initLargeCode c U V w n_max).ReadsWidth := by
  have hfast := (realizes_initFastGen.code_spec (sReg 17) srcInit tmpInit
    tmpInit_injective srcInit_ne_tmpInit tmpInit_ne_frontier srcInit_ne_frontier).1
  have hload := not_readsWidth_loadVecUpTo coreParamReg (mkWhpCoreParams c U V w n_max) 67
    (by decide)
  simp [initLargeCode, setResampleBaseCode, resampleBktCode, resampleFpCode,
    loadCoreParamsCode, initFastCode, Code.ReadsWidth, Code.readsWidth_rename,
    Op.ReadsWidth, Op.exactBin, BitPackedDoubleTabulation.not_readsWidth_resampleCode, hload,
    hfast]

theorem not_readsWidth_opCodeBody (c U V w n_max : ℕ) :
    ¬(Code.seq (loadWhpParamsCode c U V w n_max) stepCode).ReadsWidth := by
  have hstep := (realizes_whpStepPureGen.code_spec (sReg 17) srcStep tmpStep
    tmpStep_injective srcStep_ne_tmpStep tmpStep_ne_frontier srcStep_ne_frontier).1
  have hload := not_readsWidth_loadVecUpTo whpParamReg
    (WordEncoding.encode (α := WhpParams) (mkWhpParams c U V w n_max)) 99
    (by change 99 < 68 + (16 + 16); decide)
  simp only [loadWhpParamsCode, stepCode, Code.ReadsWidth]
  exact not_or.mpr ⟨hload, hstep⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
