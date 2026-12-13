/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RegisterReduce.Basis
public import CslibFrontier.Computability.WordRAM.Compile

/-!
# Three-Register Micro-Operations and Structured Compiler

Defines the `3`-register micro-operations (`clearScratch`, `loadReg`, `storeReg`, `translateAddr`,
`loadCond`, `compileAlu`, `compileOp`, `compileRand`, `compileCode`, `initBase`, and
`reduceCode`) and proves static code-size (`compileCode_size_le`, `size_compileOp`),
width-read preservation (`compileCode_not_readsWidth`), and randomness-freeness
(`compileCode_isRandFree`) over `CslibFrontier.Computability.WordRAM.RegisterReduce.Basis`.

## Main definitions

* `Cslib.WordRAM.RegisterReduce.compileCode`, `Cslib.WordRAM.RegisterReduce.reduceCode`:
  structured `Code B r → Code B 3` compiler and standalone `State.init` wrapper.

## Main results

* `Cslib.WordRAM.RegisterReduce.compileCode_size_le`: linear structured code-size bound
  `(compileCode φ subWidth off slots c).size ≤ dilation * c.size`.
* `Cslib.WordRAM.RegisterReduce.compileCode_not_readsWidth`,
  `Cslib.WordRAM.RegisterReduce.compileCode_isRandFree`: preservation of `ReadsWidth`-freeness and
  randomness-freeness.
-/

public section

namespace Cslib.WordRAM.RegisterReduce

open Cslib.WordRAM

/-! ## §3. Three-register micro-operations and structured compiler -/

section Compile

variable {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B)

/-- Clear both scratch registers `r0` and `r1` to `0` (`2` instructions). -/
@[expose] def clearScratch : Code B 3 :=
  .seq (.op (.const r0 0)) (.op (.const r1 0))

/-- Load virtual register `j` into physical scratch register `dst` (`3` instructions). -/
@[expose] def loadReg (off : ℕ) (j : Fin r) (dst : Fin 3) : Code B 3 :=
  .seq (.op (.const dst (off + j.val)))
    (.seq (.op (addOp φ dst dst rBase)) (.op (.load dst dst)))

/-- Store physical register `val` into virtual register `j`, using `tmp` for address arithmetic
(`3` instructions). -/
@[expose] def storeReg (off : ℕ) (j : Fin r) (val tmp : Fin 3) : Code B 3 :=
  .seq (.op (.const tmp (off + j.val)))
    (.seq (.op (addOp φ tmp tmp rBase)) (.op (.store tmp val)))

/-- Shift the virtual address in `r0` by `slots` when `rBase ≤ r0`, using `r1` as scratch
(`1` instruction if below `rBase`, `4` otherwise; static size `4`). -/
@[expose] def translateAddr (slots : ℕ) : Code B 3 :=
  .branch (.lt r0 rBase) .skip
    (.seq (.op (.const r1 slots)) (.op (addOp φ r0 r0 r1)))

/-- Extract the two source registers compared by a condition. -/
@[expose] def condRegs : Cond r → Fin r × Fin r
  | .eq i j | .lt i j => (i, j)

/-- Corresponding comparison on scratch registers `r0` and `r1`. -/
@[expose] def condOp : Cond r → Cond 3
  | .eq _ _ => .eq r0 r1
  | .lt _ _ => .lt r0 r1

/-- Load the two operands of condition `t` into `r0` and `r1` (`6` instructions). -/
@[expose] def loadCond (off : ℕ) (t : Cond r) : Code B 3 :=
  .seq (loadReg φ off (condRegs t).1 r0) (loadReg φ off (condRegs t).2 r1)

/-- Canonical `3`-register embedding with `r0` and `r1` loaded with the operands of `t`. -/
@[expose] def embCond (base off slots door : ℕ) (t : Cond r) (x : Data r) : Data 3 :=
  embWith base off slots door (x.regs (condRegs t).1) (x.regs (condRegs t).2) x

/-- Guard predicate `condOp t` on `embCond` agrees with `t.Holds`. -/
theorem condOp_holds (base off slots door : ℕ) (t : Cond r) (x : Data r) :
    (condOp t).Holds (embCond base off slots door t x) ↔ t.Holds x := by
  cases t <;> rfl

/-- Load up to two ALU source registers into physical scratch registers `r0` and `r1`. -/
@[expose] def loadAluArgs (off : ℕ) : (k : ℕ) → (Fin k → Fin r) → Code B 3
  | 0, _ => .skip
  | 1, args => loadReg φ off (args 0) r0
  | 2, args => .seq (loadReg φ off (args 0) r0) (loadReg φ off (args 1) r1)
  | _ + 3, _ => .skip

/-- Compile an ALU instruction of arity at most `2` into `Code B 3`. When `subWidth` is `true`
and `B.ReadsWidth f`, subtract `1` from the result to emulate width `w` at width `w + 1`. -/
@[expose] def compileAlu (subWidth : Bool) (off : ℕ) (f : B.Op) (d : Fin r)
    (args : Fin (B.Arity f) → Fin r) : Code B 3 :=
  let evalOp : Code B 3 := .op (.alu f r0 fun i => if i.val = 0 then r0 else r1)
  let adj : Code B 3 :=
    if subWidth && decide (B.ReadsWidth f) then
      .seq evalOp (.seq (.op (.const r1 1)) (.op (subOp φ r0 r0 r1)))
    else evalOp
  .seq (loadAluArgs φ off (B.Arity f) args)
    (.seq adj (.seq (storeReg φ off d r0 r1) clearScratch))

/-- Compile a single deterministic Word-RAM operation into `Code B 3`. -/
@[expose] def compileOp (subWidth : Bool) (off slots : ℕ) : Op B r → Code B 3
  | .const d v => .seq (.op (.const r0 v)) (.seq (storeReg φ off d r0 r1) clearScratch)
  | .copy d s => .seq (loadReg φ off s r0) (.seq (storeReg φ off d r0 r1) clearScratch)
  | .alu f d args => compileAlu φ subWidth off f d args
  | .load d a =>
    .seq (loadReg φ off a r0)
      (.seq (translateAddr φ slots)
        (.seq (.op (.load r0 r0)) (.seq (storeReg φ off d r0 r1) clearScratch)))
  | .store a s =>
    .seq (loadReg φ off a r0)
      (.seq (translateAddr φ slots)
        (.seq (loadReg φ off s r1) (.seq (.op (.store r0 r1)) clearScratch)))

/-- Compile a single `rand dst src` instruction into `Code B 3` (`9` instructions, `1` draw). -/
@[expose] def compileRand (off : ℕ) (dst src : Fin r) : Code B 3 :=
  .seq (loadReg φ off src r0)
    (.seq (.rand r0 r0) (.seq (storeReg φ off dst r0 r1) clearScratch))

/-- Compiled inner loop body: clear scratch, run the compiled body, and reload guard `t`. -/
abbrev compiledLoopBody (off : ℕ) (t : Cond r) (body' : Code B 3) : Code B 3 :=
  .seq clearScratch (.seq body' (loadCond φ off t))

/-- Compile structured `Code B r` into `Code B 3` storing virtual registers in `[base + off,
base + off + r)` and shifting addresses `a ≥ base` by `slots`. -/
@[expose] def compileCode (subWidth : Bool) (off slots : ℕ) : Code B r → Code B 3
  | .skip => .skip
  | .op o => compileOp φ subWidth off slots o
  | .rand dst src => compileRand φ off dst src
  | .seq c₁ c₂ => .seq (compileCode subWidth off slots c₁) (compileCode subWidth off slots c₂)
  | .branch t pos neg =>
    .seq (loadCond φ off t)
      (.branch (condOp t)
        (.seq clearScratch (compileCode subWidth off slots pos))
        (.seq clearScratch (compileCode subWidth off slots neg)))
  | .loop t body =>
    .seq (loadCond φ off t)
      (.seq (.loop (condOp t)
        (.seq clearScratch (.seq (compileCode subWidth off slots body) (loadCond φ off t))))
        clearScratch)
  | .loopUntil t body =>
    .seq (loadCond φ off t)
      (.seq (.loopUntil (condOp t)
        (.seq clearScratch (.seq (compileCode subWidth off slots body) (loadCond φ off t))))
        clearScratch)

/-- Standalone prologue caching `mem[0] + 1 = input.length + 1` in `rBase` and clearing `r0`, `r1`
(`6` instructions). -/
@[expose] def initBase : Code B 3 :=
  .seq (.op (.const r0 0))
    (.seq (.op (.load rBase r0))
      (.seq (.op (.const r1 1))
        (.seq (.op (addOp φ rBase rBase r1)) clearScratch)))

/-- Standalone `3`-register program compiled from structured `c : Code B r` returning `out`. -/
@[expose] def reduceCode (subWidth : Bool) (c : Code B r) (out : Fin r) : Program B 3 :=
  Code.program (.seq (initBase φ) (.seq (compileCode φ subWidth 0 r c) (loadReg φ 0 out r0))) r0

/-! ### Static size, width-read, and randomness-freeness properties -/

/-- Static size of `clearScratch` (`2` instructions). -/
@[simp] theorem size_clearScratch : (clearScratch (B := B)).size = 2 := rfl
/-- Static size of `loadReg` (`3` instructions). -/
@[simp] theorem size_loadReg (off : ℕ) (j : Fin r) (dst : Fin 3) :
    (loadReg φ off j dst).size = 3 := rfl
@[simp] private theorem size_storeReg (off : ℕ) (j : Fin r) (val tmp : Fin 3) :
    (storeReg φ off j val tmp).size = 3 := rfl
@[simp] private theorem size_translateAddr (slots : ℕ) : (translateAddr φ slots).size = 4 := rfl
/-- Static size of `loadCond` (`6` instructions). -/
@[simp] theorem size_loadCond (off : ℕ) (t : Cond r) : (loadCond φ off t).size = 6 := rfl
/-- Static size of `initBase` (`initBaseSteps = 6` instructions). -/
@[simp] theorem size_initBase : (initBase φ).size = initBaseSteps := rfl

private theorem size_loadAluArgs (off : ℕ) :
    ∀ (k : ℕ) (args : Fin k → Fin r), (loadAluArgs φ off k args).size ≤ 6
  | 0, _ | 1, _ | 2, _ | _ + 3, _ => by simp [loadAluArgs, Code.size, Cslib.Program.Code.size]

/-- Each compiled operation uses at most `dilation = 14` static instructions. -/
theorem size_compileOp (subWidth : Bool) (off slots : ℕ) (o : Op B r) :
    (compileOp φ subWidth off slots o).size ≤ dilation := by
  cases o with
  | alu f d args =>
    have hc := size_loadAluArgs φ off (B.Arity f) args
    unfold compileOp compileAlu
    dsimp only
    split_ifs <;>
      simp only [Code.size, Cslib.Program.Code.size, size_storeReg, size_clearScratch,
        dilation] at hc ⊢ <;>
      omega
  | const | copy | load | store => simp [compileOp, dilation, Code.size, Cslib.Program.Code.size]

theorem compileCode_size_le (subWidth : Bool) (off slots : ℕ) (c : Code B r) :
    (compileCode φ subWidth off slots c).size ≤ dilation * c.size := by
  induction c with
  | skip => simp [compileCode, Code.size, Cslib.Program.Code.size]
  | op o => simpa [compileCode, Code.size, Cslib.Program.Code.size] using
      size_compileOp φ subWidth off slots o
  | rand => simp [compileCode, compileRand, dilation, Code.size, Cslib.Program.Code.size]
  | seq _ _ ih1 ih2 =>
    simp only [compileCode, Code.size, Cslib.Program.Code.size, dilation] at *
    omega
  | branch _ _ _ ih1 ih2 =>
    simp only [compileCode, Code.size, Cslib.Program.Code.size, size_loadCond,
      size_clearScratch, dilation] at *
    omega
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [compileCode, Code.size, Cslib.Program.Code.size, size_loadCond,
      size_clearScratch, dilation] at *
    omega

private theorem not_readsWidth_loadReg (off : ℕ) (j : Fin r) (dst : Fin 3) :
    ¬(loadReg φ off j dst).ReadsWidth := by
  rintro (h | h | h)
  · exact h
  · exact addOp_not_readsWidth φ _ _ _ h
  · exact h

private theorem not_readsWidth_storeReg (off : ℕ) (j : Fin r) (val tmp : Fin 3) :
    ¬(storeReg φ off j val tmp).ReadsWidth := by
  rintro (h | h | h)
  · exact h
  · exact addOp_not_readsWidth φ _ _ _ h
  · exact h

private theorem not_readsWidth_loadAluArgs (off : ℕ) :
    ∀ (k : ℕ) (args : Fin k → Fin r), ¬(loadAluArgs φ off k args).ReadsWidth
  | 0, _ | _ + 3, _ => id
  | 1, _ => not_readsWidth_loadReg φ _ _ _
  | 2, _ => fun h => h.elim (not_readsWidth_loadReg φ _ _ _) (not_readsWidth_loadReg φ _ _ _)

private theorem not_readsWidth_compileOp {subWidth : Bool} (off slots : ℕ) {o : Op B r}
    (ho : ¬o.ReadsWidth) : ¬(compileOp φ subWidth off slots o).ReadsWidth := by
  cases o with
  | const => rintro (h | h | h | h) <;> first | exact h | exact not_readsWidth_storeReg φ _ _ _ _ h
  | copy => rintro (h | h | h | h) <;> first | exact h | exact not_readsWidth_loadReg φ _ _ _ h
  | load =>
    rintro (h | (h | h | h) | h | h | h | h) <;>
      first | exact h | exact not_readsWidth_loadReg φ _ _ _ h
            | exact addOp_not_readsWidth φ _ _ _ h
  | store =>
    rintro (h | (h | h | h) | h | h | h | h) <;>
      first | exact h | exact not_readsWidth_loadReg φ _ _ _ h
            | exact addOp_not_readsWidth φ _ _ _ h
  | alu f _ _ =>
    have hf : (subWidth && decide (B.ReadsWidth f)) = false := by
      simp [show ¬B.ReadsWidth f from ho]
    simp only [compileOp, compileAlu, clearScratch, hf, Bool.false_eq_true, ↓reduceIte,
      Code.ReadsWidth, not_or]
    exact ⟨not_readsWidth_loadAluArgs φ _ _ _, ho, not_readsWidth_storeReg φ _ _ _ _, id, id⟩

/-- `compileCode` introduces no width-reading instructions when `c` reads no width. -/
theorem compileCode_not_readsWidth {subWidth : Bool} (off slots : ℕ) {c : Code B r}
    (hc : ¬c.ReadsWidth) : ¬(compileCode φ subWidth off slots c).ReadsWidth := by
  induction c with
  | skip => exact id
  | op => exact not_readsWidth_compileOp φ off slots hc
  | rand => rintro (h | h | h | h | h) <;> first | exact h | exact not_readsWidth_loadReg φ _ _ _ h
  | seq _ _ ih1 ih2 =>
    simp only [compileCode, Code.ReadsWidth, not_or] at hc ⊢
    exact ⟨ih1 hc.1, ih2 hc.2⟩
  | branch _ _ _ ih1 ih2 =>
    simp only [compileCode, loadCond, clearScratch, Code.ReadsWidth, not_or] at hc ⊢
    exact ⟨⟨not_readsWidth_loadReg φ _ _ _, not_readsWidth_loadReg φ _ _ _⟩,
      ⟨⟨id, id⟩, ih1 hc.1⟩, ⟨⟨id, id⟩, ih2 hc.2⟩⟩
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [compileCode, loadCond, clearScratch, Code.ReadsWidth, not_or] at hc ⊢
    exact ⟨⟨not_readsWidth_loadReg φ _ _ _, not_readsWidth_loadReg φ _ _ _⟩,
      ⟨⟨id, id⟩, ih hc, not_readsWidth_loadReg φ _ _ _, not_readsWidth_loadReg φ _ _ _⟩, id, id⟩

private theorem isRandFree_loadAluArgs (off : ℕ) :
    ∀ (k : ℕ) (args : Fin k → Fin r), (loadAluArgs φ off k args).IsRandFree
  | 0, _ | 1, _ | 2, _ | _ + 3, _ => by simp [loadAluArgs, loadReg, Code.IsRandFree]

theorem compileCode_isRandFree (subWidth : Bool) (off slots : ℕ) {c : Code B r}
    (hc : c.IsRandFree) : (compileCode φ subWidth off slots c).IsRandFree := by
  induction c with
  | skip => trivial
  | rand => exact hc.elim
  | op o =>
    cases o with
    | const | copy | load | store =>
      simp [compileCode, compileOp, loadReg, storeReg, translateAddr, clearScratch, Code.IsRandFree]
    | alu =>
      unfold compileCode compileOp compileAlu
      dsimp only
      split_ifs <;> simp [isRandFree_loadAluArgs, storeReg, clearScratch, Code.IsRandFree]
  | seq _ _ ih1 ih2 | branch _ _ _ ih1 ih2 =>
    simp only [compileCode, loadCond, loadReg, clearScratch, Code.IsRandFree] at hc ⊢
    tauto
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [compileCode, loadCond, loadReg, clearScratch, Code.IsRandFree] at hc ⊢
    tauto

end Compile

end Cslib.WordRAM.RegisterReduce
