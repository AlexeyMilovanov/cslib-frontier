/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.AVL

/-!
# Shared persistent-AVL descent primitives (`descendEqCheckCode`, `branchReadChild`)

Factors the register-bank key-equality load+call (`descendEqCheckCode`), strict-order child
comparison (`descendLtCheck_execWithin`), and conditional left/right child pointer load
(`branchReadChild`) shared between `PersistentMap.Get` (`mGetLoopBody`) and `PersistentMap.Set`
(`mSetPhase1Body`).

## Main definitions

- `descendEqCheckCode`: load node key `*curPtr` into `tmpK` and run `OrdCode.callBank true`.
- `branchReadChild`: branch on `cond` to load left (`*(curPtr + 2)`) or right (`*(curPtr + 3)`)
  child pointer into `curPtr`.

## Main results

- `descendEqCheck_preserves`, `descendEqCheck_not_readsWidth`, `descendEqCheck_isRandFree`,
  `descendEqCheck_execWithin`: structural properties and `R.eqTime + 7` execution certificate for
  `descendEqCheckCode`.
- `descendLtCheck_execWithin`: strict-order `callBank false` wrapper transporting `MapAVL.Rep`.
- `branchReadChild_preserves`, `branchReadChild_not_readsWidth`, `branchReadChild_isRandFree`,
  `branchReadChild_execWithin`: structural properties and `5`-step child-descent certificate for
  `branchReadChild`.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.WordRAM

/-! ## 1. Node-Key Equality Check (`descendEqCheckCode`) -/

/-- Load the key word `*curPtr` into `tmpK`, then invoke `C.callBank` at offset `base` with
`isEq = true` to test equality with `keyR`, storing the Boolean flag in `cmp`. -/
def descendEqCheckCode {base rOrd : ℕ} (C : OrdCode rOrd)
    (hp one keyR curPtr tmpK cmp : Fin (base + rOrd)) : Code .standard (base + rOrd) :=
  ram[ tmpK ← *curPtr; ⟪C.callBank (base := base) true hp one tmpK keyR cmp⟫ ]

/-- `descendEqCheckCode` preserves every register outside `[base, base + rOrd)` other than
`hp`, `tmpK`, and `cmp`. -/
theorem descendEqCheck_preserves {base rOrd : ℕ} (C : OrdCode rOrd)
    (hp one keyR curPtr tmpK cmp : Fin (base + rOrd)) {j : Fin (base + rOrd)}
    (hlow : j.val < base) (hhp : j ≠ hp) (htmp : j ≠ tmpK) (hcmp : j ≠ cmp) :
    (descendEqCheckCode C hp one keyR curPtr tmpK cmp).Preserves j :=
  ⟨fun h => htmp (Option.some.inj h).symm,
   C.callBank_preserves true hp one tmpK keyR cmp (Or.inl hlow) hhp hcmp⟩

/-- `descendEqCheckCode` does not inspect the physical word width `w` when `C.eqCode` does not. -/
theorem descendEqCheck_not_readsWidth {base rOrd : ℕ} (C : OrdCode rOrd)
    (hp one keyR curPtr tmpK cmp : Fin (base + rOrd)) (h : ¬C.eqCode.ReadsWidth) :
    ¬(descendEqCheckCode C hp one keyR curPtr tmpK cmp).ReadsWidth := by
  simp only [descendEqCheckCode, Code.ReadsWidth, Op.ReadsWidth, false_or]
  exact C.callBank_not_readsWidth true hp one tmpK keyR cmp h

/-- `descendEqCheckCode` is deterministic (`rand`-free) when `C.eqCode` is. -/
theorem descendEqCheck_isRandFree {base rOrd : ℕ} (C : OrdCode rOrd)
    (hp one keyR curPtr tmpK cmp : Fin (base + rOrd)) (h : C.eqCode.IsRandFree) :
    (descendEqCheckCode C hp one keyR curPtr tmpK cmp).IsRandFree :=
  ⟨trivial, C.callBank_isRandFree true hp one tmpK keyR cmp h⟩

/-- Compiled instruction count of `descendEqCheckCode`. -/
theorem descendEqCheckCode_size {base rOrd : ℕ} (C : OrdCode rOrd)
    (hp one keyR curPtr tmpK cmp : Fin (base + rOrd)) :
    (descendEqCheckCode C hp one keyR curPtr tmpK cmp).size = C.eqCode.size + 7 := by
  simp only [descendEqCheckCode, Cslib.Program.Code.size, OrdCode.callBank_size, Bool.cond_true]
  omega

/-- Execute `descendEqCheckCode R.toOrdCode` within `R.eqTime + 7` instructions, loading `k₀` into
`tmpK`, writing `eqE k₀ key` into `cmp`, preserving `curPtr` and all low registers `< base` outside
`{hp, tmpK, cmp}`, and transporting both `ValRep k k₀` and `MapAVL.Rep`. -/
theorem descendEqCheck_execWithin {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w base rOrd W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    (hp one keyR curPtr tmpK cmp : Fin (base + rOrd))
    (key : k.denote S) {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ}
    {l r : MapAVL (k.denote S) (v.denote S)} (x : Data (base + rOrd))
    (hhp0 : hp.val < base) (hone0 : one.val < base) (hkey0 : keyR.val < base)
    (htmp0 : tmpK.val < base) (hcurPtr0 : curPtr.val < base)
    (hhpTmp : hp ≠ tmpK) (honeTmp : one ≠ tmpK) (hkeyTmp : keyR ≠ tmpK)
    (hhpCmp : hp ≠ cmp) (htmpCmp : tmpK ≠ cmp)
    (hcurPtrHp : curPtr ≠ hp) (hcurPtrCmp : curPtr ≠ cmp) (hcurPtrTmp : curPtr ≠ tmpK)
    (hpos : 1 ≤ x.regs hp) (hone : x.regs one = 1) (hW : eqE.staticWidth W ≤ w)
    (hkFits : k.Fits S W key) (hk0Fits : k.Fits S W k₀)
    (hSpace : Fits w (x.regs hp + R.eqSpace))
    (hkeyRep : ValRep BRep (x.regs hp) x.mem k key (x.regs keyR))
    (hcur : MapAVL.Rep w (x.regs hp) x.mem (ValRep BRep (x.regs hp) x.mem k)
      (ValRep BRep (x.regs hp) x.mem v) (.node (k₀, v₀) h l r) (x.regs curPtr)) :
    ∃ x₂, ExecWithin w (descendEqCheckCode R.toOrdCode hp one keyR curPtr tmpK cmp) x x₂
        (R.eqTime + 7) ∧
      PrefixFrame (x.regs hp) (x.regs hp) (x₂.regs hp) x.mem x₂.mem ∧
      x₂.regs hp ≤ x.regs hp + R.eqSpace ∧
      x₂.regs cmp = (if eqE.eval OI (.cons k₀ (.cons key .nil)) then 1 else 0) ∧
      ValRep BRep (x₂.regs hp) x₂.mem k k₀ (x₂.regs tmpK) ∧
      MapAVL.Rep w (x₂.regs hp) x₂.mem (ValRep BRep (x₂.regs hp) x₂.mem k)
        (ValRep BRep (x₂.regs hp) x₂.mem v) (.node (k₀, v₀) h l r) (x₂.regs curPtr) ∧
      ∀ j : Fin (base + rOrd), j.val < base → j ≠ hp → j ≠ cmp → j ≠ tmpK →
        x₂.regs j = x.regs j := by
  have hcur' := hcur
  cases hcur' with
  | node _ _ _ _ _ _ hcell hk0Rep _ _ _ =>
    set x₁ := x.set tmpK (x.mem (x.regs curPtr))
    have hx₁r : ∀ j : Fin (base + rOrd), j ≠ tmpK → x₁.regs j = x.regs j := fun j hj => by
      simp [x₁, Function.update_of_ne hj]
    have hx₁hp : x₁.regs hp = x.regs hp := hx₁r hp hhpTmp
    have h0 := hcell 0
    simp only [Block.read, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.add_zero,
      Matrix.cons_val_zero] at h0
    have hx₁k0 : ValRep BRep (x₁.regs hp) x₁.mem k k₀ (x₁.regs tmpK) := by
      simpa only [x₁, Data.set_regs, Data.set_mem, Function.update_of_ne hhpTmp, h0,
        Function.update_self] using hk0Rep
    obtain ⟨x₂, hx₂, hext₂, hsp₂, hcmp₂, hx₂keep⟩ := R.callBank_execWithin true hp one tmpK keyR
      cmp k₀ key x₁ hhp0 hone0 htmp0 hkey0 hhpCmp (hx₁hp ▸ hpos)
      ((hx₁r one honeTmp).trans hone) hk0Fits hkFits (by simpa only [Bool.cond_true] using hW)
      (hx₁hp ▸ (by simpa only [Bool.cond_true] using hSpace)) hx₁k0
      (by simpa only [hx₁hp, hx₁r keyR hkeyTmp, show x₁.mem = x.mem from rfl] using hkeyRep)
    simp only [Bool.cond_true] at hx₂ hext₂ hsp₂ hcmp₂
    have hext₂' : PrefixFrame (x.regs hp) (x.regs hp) (x₂.regs hp) x.mem x₂.mem := by
      simpa only [hx₁hp, show x₁.mem = x.mem from rfl] using hext₂
    have hkeep₂ : ∀ j : Fin (base + rOrd), j.val < base → j ≠ hp → j ≠ cmp → j ≠ tmpK →
        x₂.regs j = x.regs j := fun j hj jhp jcmp jtmp =>
      (hx₂keep j hj jhp jcmp).trans (hx₁r j jtmp)
    refine ⟨x₂, (Exec.load.within.seq hx₂).mono (by omega), hext₂',
      hx₁hp ▸ hsp₂, hcmp₂,
      ValRep.frame_eq hext₂ (hx₂keep tmpK htmp0 hhpTmp.symm htmpCmp) hx₁k0,
      MapAVL.Rep.frame_eq hext₂' (hkeep₂ curPtr hcurPtr0 hcurPtrHp hcurPtrCmp hcurPtrTmp) hcur,
      hkeep₂⟩

/-! ## 2. Strict-Order Comparison and Conditional Child Descent (`branchReadChild`) -/

/-- Invoke `R.toOrdCode.callBank` at offset `base` with `isEq = false` to compare `key` against
`k₀`, writing `ltE key k₀` into `cmp` and transporting `MapAVL.Rep` across `PrefixFrame`. -/
theorem descendLtCheck_execWithin {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w base rOrd W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    (hp one keyR curPtr tmpK cmp : Fin (base + rOrd))
    (key : k.denote S) {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ}
    {l r : MapAVL (k.denote S) (v.denote S)} (x₂ : Data (base + rOrd))
    (hhp0 : hp.val < base) (hone0 : one.val < base) (hkey0 : keyR.val < base)
    (htmp0 : tmpK.val < base) (hcurPtr0 : curPtr.val < base)
    (hhpCmp : hp ≠ cmp) (hcurPtrHp : curPtr ≠ hp) (hcurPtrCmp : curPtr ≠ cmp)
    (hpos : 1 ≤ x₂.regs hp) (hone : x₂.regs one = 1) (hW : ltE.staticWidth W ≤ w)
    (hkFits : k.Fits S W key) (hk0Fits : k.Fits S W k₀)
    (hSpace : Fits w (x₂.regs hp + R.ltSpace))
    (hkeyRep : ValRep BRep (x₂.regs hp) x₂.mem k key (x₂.regs keyR))
    (hk0Rep : ValRep BRep (x₂.regs hp) x₂.mem k k₀ (x₂.regs tmpK))
    (hcur : MapAVL.Rep w (x₂.regs hp) x₂.mem (ValRep BRep (x₂.regs hp) x₂.mem k)
      (ValRep BRep (x₂.regs hp) x₂.mem v) (.node (k₀, v₀) h l r) (x₂.regs curPtr)) :
    ∃ x₃, ExecWithin w (R.toOrdCode.callBank (base := base) false hp one keyR tmpK cmp)
        x₂ x₃ (R.ltTime + 6) ∧
      PrefixFrame (x₂.regs hp) (x₂.regs hp) (x₃.regs hp) x₂.mem x₃.mem ∧
      x₃.regs hp ≤ x₂.regs hp + R.ltSpace ∧
      x₃.regs cmp = (if ltE.eval OI (.cons key (.cons k₀ .nil)) then 1 else 0) ∧
      MapAVL.Rep w (x₃.regs hp) x₃.mem (ValRep BRep (x₃.regs hp) x₃.mem k)
        (ValRep BRep (x₃.regs hp) x₃.mem v) (.node (k₀, v₀) h l r) (x₃.regs curPtr) ∧
      ∀ j : Fin (base + rOrd), j.val < base → j ≠ hp → j ≠ cmp → x₃.regs j = x₂.regs j := by
  obtain ⟨x₃, hx₃, hext₃, hsp₃, hcmp₃, hx₃keep⟩ := R.callBank_execWithin false hp one keyR tmpK
    cmp key k₀ x₂ hhp0 hone0 hkey0 htmp0 hhpCmp hpos hone hkFits hk0Fits
    (by simpa only [Bool.cond_false] using hW)
    (by simpa only [Bool.cond_false] using hSpace) hkeyRep hk0Rep
  simp only [Bool.cond_false] at hx₃ hext₃ hsp₃ hcmp₃
  exact ⟨x₃, hx₃, hext₃, hsp₃, hcmp₃,
    MapAVL.Rep.frame_eq hext₃ (hx₃keep curPtr hcurPtr0 hcurPtrHp hcurPtrCmp) hcur, hx₃keep⟩

/-- Branch on `cond` to load either the left child pointer (`*(curPtr + 2)`) or the right child
pointer (`*(curPtr + 3)`) into `curPtr`, using scratch register `cur`. -/
def branchReadChild {r : ℕ} (cond : Cond r) (curPtr cur : Fin r) : Code .standard r :=
  Code.branch cond (readField curPtr curPtr cur 2) (readField curPtr curPtr cur 3)

/-- `branchReadChild cond curPtr cur` preserves every register other than `curPtr` and `cur`. -/
theorem branchReadChild_preserves {r : ℕ} (cond : Cond r) (curPtr cur : Fin r) {j : Fin r}
    (hjPtr : j ≠ curPtr) (hjCur : j ≠ cur) :
    (branchReadChild cond curPtr cur).Preserves j :=
  ⟨readField_preserves curPtr curPtr cur 2 hjPtr hjCur,
   readField_preserves curPtr curPtr cur 3 hjPtr hjCur⟩

/-- `branchReadChild cond curPtr cur` does not inspect the physical word width `w`. -/
theorem branchReadChild_not_readsWidth {r : ℕ} (cond : Cond r) (curPtr cur : Fin r) :
    ¬(branchReadChild cond curPtr cur).ReadsWidth := by
  simp [branchReadChild, Code.ReadsWidth, readField_not_readsWidth]

/-- `branchReadChild cond curPtr cur` is deterministic (`rand`-free). -/
theorem branchReadChild_isRandFree {r : ℕ} (cond : Cond r) (curPtr cur : Fin r) :
    (branchReadChild cond curPtr cur).IsRandFree :=
  ⟨readField_isRandFree .., readField_isRandFree ..⟩

/-- Compiled instruction count of `branchReadChild`. -/
theorem branchReadChild_size {r : ℕ} (cond : Cond r) (curPtr cur : Fin r) :
    (branchReadChild cond curPtr cur).size = 8 := by
  simp [branchReadChild, readField, readAt]

/-- Execute `branchReadChild cond curPtr cur` in at most `5` instructions, loading the left child
when `cond` holds (`b = true`) or the right child when `cond` does not hold (`b = false`), leaving
memory and all registers outside `{curPtr, cur}` unchanged, and returning `MapAVL.Rep` for
`if b then l else rT`. -/
theorem branchReadChild_execWithin {B : Type} {S : SortInterp B} {w r : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} (cond : Cond r) (hp curPtr cur : Fin r) (b : Bool)
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l rT : MapAVL (k.denote S) (v.denote S)}
    (x : Data r) (hhpPtr : hp ≠ curPtr) (hhpCur : hp ≠ cur) (hptrCur : curPtr ≠ cur)
    (hfitHp : Fits w (x.regs hp))
    (hcond : if b then cond.Holds x else ¬cond.Holds x)
    (hcur : MapAVL.Rep w (x.regs hp) x.mem (ValRep BRep (x.regs hp) x.mem k)
      (ValRep BRep (x.regs hp) x.mem v) (.node (k₀, v₀) h l rT) (x.regs curPtr)) :
    ∃ y, ExecWithin w (branchReadChild cond curPtr cur) x y 5 ∧
      y.mem = x.mem ∧
      y.regs hp = x.regs hp ∧
      MapAVL.Rep w (y.regs hp) y.mem (ValRep BRep (y.regs hp) y.mem k)
        (ValRep BRep (y.regs hp) y.mem v) (if b then l else rT) (y.regs curPtr) ∧
      ∀ j : Fin r, j ≠ curPtr → j ≠ cur → y.regs j = x.regs j := by
  cases hcur with
  | node _ hbd _ _ _ _ hcell _ _ hl hr =>
    obtain ⟨y, hy, hyPtr, hyMem, hyr⟩ := readField_exec curPtr curPtr cur (if b then 2 else 3) x
      hptrCur (hfitHp.of_le (by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega))
    have hyHp : y.regs hp = x.regs hp := hyr hp hhpPtr hhpCur
    have hbranch : ExecWithin w (branchReadChild cond curPtr cur) x y 5 := by
      cases b <;> dsimp at hcond hy
      · exact (ExecWithin.branch_neg hcond hy.within).mono (by omega)
      · exact (ExecWithin.branch_pos hcond hy.within).mono (by omega)
    refine ⟨y, hbranch, hyMem, hyHp, ?_, hyr⟩
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hyPtr ⊢
    · have hc3 := hcell 3
      simp only [Block.read, Fin.coe_ofNat_eq_mod, Nat.reduceMod] at hc3
      rw [hyMem, hyHp, hyPtr, hc3]
      exact hr
    · have hc2 := hcell 2
      simp only [Block.read, Fin.coe_ofNat_eq_mod, Nat.reduceMod] at hc2
      rw [hyMem, hyHp, hyPtr, hc2]
      exact hl

end Cslib.Computability.CostedIR
