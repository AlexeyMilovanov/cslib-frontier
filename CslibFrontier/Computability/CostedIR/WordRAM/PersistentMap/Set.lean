/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Balance
import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Descend
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Tactic.FinCases

/-!
# Path-copying persistent AVL insertion (`mSet`) for `CostedIR` on the word RAM

Implements and verifies `mSetCode`, the path-copying, AVL-rebalancing persistent map insertion
routine over `MapAVL.Rep` in the append-only bump arena (`PersistentMap.{AVL, Descend, Balance}`),
parameterized by a capacity `cap` (with width precondition `Fits w cap`), a width-independent
`OrdCode` comparator bundle for code generation, and an `OrdRealization` for `(eqE, ltE)`
satisfying `LawfulMapOrd` in `mSet_execWithin` (part of #2205).

## Main definitions

- `mSetHpReg`, `mSetResReg`, `mSetRootReg`, `mSetKeyReg`, `mSetValReg`, `mSetZeroReg`,
  `mSetOneReg`: caller register indices of `mSetCode` on `Fin (42 + rOrd)`.
- `mSetTimeBudget`, `mSetSpaceBudget`: instruction bound
  `(2 * RAM.bitLength cap) * (eqTime + ltTime + 230) + 36` and arena-word bound
  `(2 * RAM.bitLength cap) * (eqSpace + ltSpace + 21) + 6`.
- `mSetCode`: compiled Word-RAM persistent AVL insertion routine on `Fin (42 + rOrd)`.

## Main results

- `mSet_preserves`, `mSet_not_readsWidth`, `mSet_isRandFree`: register-preservation,
  width-independence, and randomness-freeness of `mSetCode`.
- `mSet_execWithin`: execution certificate assuming `Fits w cap`, showing `mSetCode cap R.toOrdCode`
  terminates within `mSetTimeBudget` instructions and `mSetSpaceBudget` arena words, extends memory
  via `PrefixFrame`, preserves `MapAVL.Valid` and capacity `t'.numNodes ≤ cap`, preserves key width
  bounds, and produces both `MapAVL.Rep` and `ValRep (.map cap k v) t'.toList` for a balanced tree
  `t'` satisfying `MapEquiv OI eqE t'.toList (mSetVal OI cap eqE t.toList key val)`.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.WordRAM
open Cslib.DataStructure (AVLTree)

/-! ## 1. Registers, Budgets, Program Definition (`mSetCode`), and Structural Properties -/

section MapSet

/-- `mSetCode` frontier register index. -/
@[expose] def mSetHpReg (rOrd : ℕ) : Fin (42 + rOrd) := ⟨0, by omega⟩
/-- `mSetCode` output register index (receives new map root pointer). -/
@[expose] def mSetResReg (rOrd : ℕ) : Fin (42 + rOrd) := ⟨1, by omega⟩
/-- `mSetCode` input map-root register index. -/
@[expose] def mSetRootReg (rOrd : ℕ) : Fin (42 + rOrd) := ⟨2, by omega⟩
/-- `mSetCode` input key register index. -/
@[expose] def mSetKeyReg (rOrd : ℕ) : Fin (42 + rOrd) := ⟨3, by omega⟩
/-- `mSetCode` input value register index. -/
@[expose] def mSetValReg (rOrd : ℕ) : Fin (42 + rOrd) := ⟨4, by omega⟩
/-- `mSetCode` constant-`0` register index. -/
@[expose] def mSetZeroReg (rOrd : ℕ) : Fin (42 + rOrd) := ⟨5, by omega⟩
/-- `mSetCode` constant-`1` register index. -/
@[expose] def mSetOneReg (rOrd : ℕ) : Fin (42 + rOrd) := ⟨6, by omega⟩

private abbrev mSetCur (rOrd : ℕ) : Fin (42 + rOrd) := ⟨7, by omega⟩
private abbrev mSetCurPtr (rOrd : ℕ) : Fin (42 + rOrd) := ⟨8, by omega⟩
private abbrev mSetStack (rOrd : ℕ) : Fin (42 + rOrd) := ⟨9, by omega⟩
private abbrev mSetFound (rOrd : ℕ) : Fin (42 + rOrd) := ⟨10, by omega⟩
private abbrev mSetFoundNode (rOrd : ℕ) : Fin (42 + rOrd) := ⟨11, by omega⟩
private abbrev mSetCmp (rOrd : ℕ) : Fin (42 + rOrd) := ⟨12, by omega⟩
private abbrev mSetDir (rOrd : ℕ) : Fin (42 + rOrd) := ⟨13, by omega⟩
private abbrev mSetTmpL (rOrd : ℕ) : Fin (42 + rOrd) := ⟨14, by omega⟩
private abbrev mSetTmpR (rOrd : ℕ) : Fin (42 + rOrd) := ⟨15, by omega⟩
private abbrev mSetTmpH (rOrd : ℕ) : Fin (42 + rOrd) := ⟨16, by omega⟩
private abbrev mSetTmpSz (rOrd : ℕ) : Fin (42 + rOrd) := ⟨17, by omega⟩

private abbrev mSetBalMap (rOrd : ℕ) : Fin 24 → Fin (42 + rOrd) :=
  fun i => ⟨18 + i.val, by omega⟩

local macro "fin_set" : tactic =>
  `(tactic| (try dsimp only [mSetHpReg, mSetResReg, mSetRootReg, mSetKeyReg, mSetValReg,
    mSetZeroReg, mSetOneReg]) <;>
    (first | fin_index |
      (simp (discharger := omega) only [Fin.ext_iff, ne_eq, Fin.val_natAdd, Fin.val_mk,
        Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt] at * <;> omega) |
      (simp (discharger := omega) only [Fin.ext_iff, ne_eq, Fin.val_natAdd, Fin.val_mk,
        Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt] <;> omega) |
      ((try simp only [Fin.ext_iff, ne_eq, Fin.val_natAdd, Fin.val_mk, Fin.coe_ofNat_eq_mod]) <;>
        (repeat rw [Nat.mod_eq_of_lt (by omega)]) <;> omega)))

private theorem mSetHpReg_eq (rOrd : ℕ) : mSetHpReg rOrd = 0 := by fin_set
private theorem mSetResReg_eq (rOrd : ℕ) : mSetResReg rOrd = 1 := by fin_set
private theorem mSetRootReg_eq (rOrd : ℕ) : mSetRootReg rOrd = 2 := by fin_set
private theorem mSetKeyReg_eq (rOrd : ℕ) : mSetKeyReg rOrd = 3 := by fin_set
private theorem mSetValReg_eq (rOrd : ℕ) : mSetValReg rOrd = 4 := by fin_set
private theorem mSetZeroReg_eq (rOrd : ℕ) : mSetZeroReg rOrd = 5 := by fin_set
private theorem mSetOneReg_eq (rOrd : ℕ) : mSetOneReg rOrd = 6 := by fin_set
private theorem mSetCur_eq (rOrd : ℕ) : mSetCur rOrd = 7 := by fin_set
private theorem mSetCurPtr_eq (rOrd : ℕ) : mSetCurPtr rOrd = 8 := by fin_set
private theorem mSetStack_eq (rOrd : ℕ) : mSetStack rOrd = 9 := by fin_set
private theorem mSetFound_eq (rOrd : ℕ) : mSetFound rOrd = 10 := by fin_set
private theorem mSetFoundNode_eq (rOrd : ℕ) : mSetFoundNode rOrd = 11 := by fin_set
private theorem mSetCmp_eq (rOrd : ℕ) : mSetCmp rOrd = 12 := by fin_set
private theorem mSetDir_eq (rOrd : ℕ) : mSetDir rOrd = 13 := by fin_set
private theorem mSetTmpL_eq (rOrd : ℕ) : mSetTmpL rOrd = 14 := by fin_set
private theorem mSetTmpR_eq (rOrd : ℕ) : mSetTmpR rOrd = 15 := by fin_set
private theorem mSetTmpH_eq (rOrd : ℕ) : mSetTmpH rOrd = 16 := by fin_set
private theorem mSetTmpSz_eq (rOrd : ℕ) : mSetTmpSz rOrd = 17 := by fin_set

local syntax "set_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (" using " term)? : tactic
local macro_rules
  | `(tactic| set_simp) =>
    `(tactic| (try simp only [← mSetHpReg_eq, ← mSetResReg_eq, ← mSetRootReg_eq, ← mSetKeyReg_eq,
      ← mSetValReg_eq, ← mSetZeroReg_eq, ← mSetOneReg_eq, ← mSetCur_eq, ← mSetCurPtr_eq,
      ← mSetStack_eq, ← mSetFound_eq, ← mSetFoundNode_eq, ← mSetCmp_eq, ← mSetDir_eq,
      ← mSetTmpL_eq, ← mSetTmpR_eq, ← mSetTmpH_eq, ← mSetTmpSz_eq]) <;>
      wram_simp <;>
      (try simp only [mSetHpReg_eq, mSetResReg_eq, mSetRootReg_eq, mSetKeyReg_eq,
        mSetValReg_eq, mSetZeroReg_eq, mSetOneReg_eq, mSetCur_eq, mSetCurPtr_eq,
        mSetStack_eq, mSetFound_eq, mSetFoundNode_eq, mSetCmp_eq, mSetDir_eq,
        mSetTmpL_eq, mSetTmpR_eq, mSetTmpH_eq, mSetTmpSz_eq]))
  | `(tactic| set_simp [$hs,*]) =>
    `(tactic| (try simp only [← mSetHpReg_eq, ← mSetResReg_eq, ← mSetRootReg_eq, ← mSetKeyReg_eq,
      ← mSetValReg_eq, ← mSetZeroReg_eq, ← mSetOneReg_eq, ← mSetCur_eq, ← mSetCurPtr_eq,
      ← mSetStack_eq, ← mSetFound_eq, ← mSetFoundNode_eq, ← mSetCmp_eq, ← mSetDir_eq,
      ← mSetTmpL_eq, ← mSetTmpR_eq, ← mSetTmpH_eq, ← mSetTmpSz_eq]) <;>
      wram_simp [$hs,*] <;>
      (try simp only [mSetHpReg_eq, mSetResReg_eq, mSetRootReg_eq, mSetKeyReg_eq,
        mSetValReg_eq, mSetZeroReg_eq, mSetOneReg_eq, mSetCur_eq, mSetCurPtr_eq,
        mSetStack_eq, mSetFound_eq, mSetFoundNode_eq, mSetCmp_eq, mSetDir_eq,
        mSetTmpL_eq, mSetTmpR_eq, mSetTmpH_eq, mSetTmpSz_eq]) <;>
      (try simp only [$hs,*]))
  | `(tactic| set_simp using $e) => `(tactic| set_simp <;> exact $e)
  | `(tactic| set_simp [$hs,*] using $e) => `(tactic| set_simp [$hs,*] <;> exact $e)

private theorem mSetBalMap_inj (rOrd : ℕ) : Function.Injective (mSetBalMap rOrd) := by
  intro a b h
  exact Fin.ext (by have := congrArg Fin.val h; dsimp [mSetBalMap] at this; omega)

private theorem fin_lt_18_ne_bal {rOrd : ℕ} {j : Fin (42 + rOrd)} (hj : j.val < 18)
    (a : Fin 24) : j ≠ mSetBalMap rOrd a := fun h => by
  have := congrArg Fin.val h; dsimp [mSetBalMap] at this; omega

/-- Instruction upper bound for `mSetCode` at capacity `cap` and comparator times
`(eqTime, ltTime)`. -/
@[expose] def mSetTimeBudget (cap eqTime ltTime : ℕ) : ℕ :=
  (2 * RAM.bitLength cap) * (eqTime + ltTime + 230) + 36

/-- Arena-word upper bound for `mSetCode` at capacity `cap` and comparator spaces
`(eqSpace, ltSpace)`. -/
@[expose] def mSetSpaceBudget (cap eqSpace ltSpace : ℕ) : ℕ :=
  (2 * RAM.bitLength cap) * (eqSpace + ltSpace + 21) + 6

private def mSetPhase1PushCode (rOrd : ℕ) : Code .standard (42 + rOrd) :=
  let hp := mSetHpReg rOrd; let zero := mSetZeroReg rOrd; let one := mSetOneReg rOrd
  let cur := mSetCur rOrd; let curPtr := mSetCurPtr rOrd; let stack := mSetStack rOrd
  let dir := mSetDir rOrd; let tmpR := mSetTmpR rOrd
  ram[ ⟪allocWords hp tmpR cur one ![curPtr, dir, stack]⟫;
       stack ← tmpR;
       ⟪branchReadChild (.eq dir zero) curPtr cur⟫ ]

private def mSetPhase1NeCode {rOrd : ℕ} (C : OrdCode rOrd) : Code .standard (42 + rOrd) :=
  let hp := mSetHpReg rOrd; let key := mSetKeyReg rOrd; let zero := mSetZeroReg rOrd
  let one := mSetOneReg rOrd; let cmp := mSetCmp rOrd; let dir := mSetDir rOrd
  let tmpL := mSetTmpL rOrd
  ram[ ⟪C.callBank (base := 42) false hp one key tmpL cmp⟫;
       if cmp = one then [ dir ← zero ] else [ dir ← one ];
       ⟪mSetPhase1PushCode rOrd⟫ ]

private def mSetPhase1Body {rOrd : ℕ} (C : OrdCode rOrd) : Code .standard (42 + rOrd) :=
  let hp := mSetHpReg rOrd; let key := mSetKeyReg rOrd; let zero := mSetZeroReg rOrd
  let one := mSetOneReg rOrd; let curPtr := mSetCurPtr rOrd
  let found := mSetFound rOrd; let foundNode := mSetFoundNode rOrd
  let cmp := mSetCmp rOrd; let tmpL := mSetTmpL rOrd
  ram[ ⟪descendEqCheckCode C (base := 42) hp one key curPtr tmpL cmp⟫;
       if cmp = one then [
         found ← one; foundNode ← curPtr; curPtr ← zero
       ] else [ ⟪mSetPhase1NeCode C⟫ ] ]

private def mSetPhase2Code (cap rOrd : ℕ) : Code .standard (42 + rOrd) :=
  let hp := mSetHpReg rOrd; let res := mSetResReg rOrd; let root := mSetRootReg rOrd
  let key := mSetKeyReg rOrd; let val := mSetValReg rOrd; let zero := mSetZeroReg rOrd
  let one := mSetOneReg rOrd; let cur := mSetCur rOrd; let stack := mSetStack rOrd
  let found := mSetFound rOrd; let foundNode := mSetFoundNode rOrd; let tmpL := mSetTmpL rOrd
  let tmpR := mSetTmpR rOrd; let tmpH := mSetTmpH rOrd; let tmpSz := mSetTmpSz rOrd
  ram[ if found = one then [
         tmpR ← foundNode + one;
         tmpR ← tmpR + one;
         ⟪loadRecord tmpR cur one ![tmpL, tmpR, tmpH, tmpSz]⟫;
         ⟪allocWords hp res cur one ![key, val, tmpL, tmpR, tmpH, tmpSz]⟫
       ] else [
         ⟪mapTreeSize tmpSz root cur zero⟫;
         tmpH ← #cap;
         if tmpSz < tmpH then [
           tmpH ← one; tmpSz ← one;
           ⟪allocWords hp res cur one ![key, val, zero, zero, tmpH, tmpSz]⟫
         ] else [ stack ← zero; res ← root ]
       ] ]

private def mSetPhase3PopCode (rOrd : ℕ) : Code .standard (42 + rOrd) :=
  let hp := mSetHpReg rOrd; let res := mSetResReg rOrd; let zero := mSetZeroReg rOrd
  let one := mSetOneReg rOrd; let cur := mSetCur rOrd; let stack := mSetStack rOrd
  let dir := mSetDir rOrd; let tmpL := mSetTmpL rOrd; let tmpR := mSetTmpR rOrd
  let fBal := mSetBalMap rOrd
  let bal0 := fBal 0; let bal2 := fBal 2; let bal3 := fBal 3; let bal6 := fBal 6; let bal7 := fBal 7
  ram[ ⟪loadRecord stack cur one ![tmpL, dir, tmpR]⟫;
       stack ← tmpR;
       ⟪loadRecord tmpL cur one ![fBal 4, fBal 5, fBal 6, fBal 7]⟫;
       if dir = zero then [ bal6 ← res ] else [ bal7 ← res ];
       bal0 ← hp; bal2 ← zero; bal3 ← one ]

private def mSetPhase3Body (rOrd : ℕ) : Code .standard (42 + rOrd) :=
  let hp := mSetHpReg rOrd; let res := mSetResReg rOrd; let fBal := mSetBalMap rOrd
  let bal0 := fBal 0; let bal1 := fBal 1
  ram[ ⟪mSetPhase3PopCode rOrd⟫; ⟪balanceCode.rename fBal⟫; hp ← bal0; res ← bal1 ]

/-- Compiled path-copying persistent AVL `mSet` routine on `Fin (42 + rOrd)`. -/
def mSetCode {rOrd : ℕ} (cap : ℕ) (C : OrdCode rOrd) : Code .standard (42 + rOrd) :=
  let root := mSetRootReg rOrd; let zero := mSetZeroReg rOrd; let curPtr := mSetCurPtr rOrd
  let stack := mSetStack rOrd; let found := mSetFound rOrd; let foundNode := mSetFoundNode rOrd
  ram[ curPtr ← root; stack ← zero; found ← zero; foundNode ← zero;
       while zero < curPtr do [ ⟪mSetPhase1Body C⟫ ];
       ⟪mSetPhase2Code cap rOrd⟫;
       while zero < stack do [ ⟪mSetPhase3Body rOrd⟫ ] ]

private theorem mSet_op_preserves {rOrd : ℕ} {o : Op .standard (42 + rOrd)}
    {d j : Fin (42 + rOrd)} (hj : 2 ≤ j.val ∧ j.val ≤ 6) (hd : o.dest = some d)
    (hdv : d.val < 2 ∨ 7 ≤ d.val) : (Code.op o).Preserves j := fun h => by
  have := congrArg Fin.val (Option.some.inj (hd.symm.trans h)); omega

private theorem mSetPhase1_preserves {rOrd : ℕ} (C : OrdCode rOrd) {j : Fin (42 + rOrd)}
    (hj : 2 ≤ j.val ∧ j.val ≤ 6) : (mSetPhase1Body C).Preserves j := by
  have hne : ∀ k : Fin (42 + rOrd), (k.val < 2 ∨ 7 ≤ k.val) → j ≠ k := fun k hk h => by
    subst h; omega
  exact ⟨descendEqCheck_preserves C _ _ _ _ _ _ (by omega) (hne _ (by fin_set))
      (hne _ (by fin_set)) (hne _ (by fin_set)),
    ⟨⟨mSet_op_preserves hj rfl (by fin_set), mSet_op_preserves hj rfl (by fin_set),
      mSet_op_preserves hj rfl (by fin_set)⟩,
     ⟨C.callBank_preserves false _ _ _ _ _ (Or.inl (by omega)) (hne _ (by fin_set))
        (hne _ (by fin_set)),
      ⟨mSet_op_preserves hj rfl (by fin_set), mSet_op_preserves hj rfl (by fin_set)⟩,
      allocWords_preserves _ _ _ _ ![_, _, _] (hne _ (by fin_set)) (hne _ (by fin_set))
        (hne _ (by fin_set)),
      mSet_op_preserves hj rfl (by fin_set),
      branchReadChild_preserves _ _ _ (hne _ (by fin_set)) (hne _ (by fin_set))⟩⟩⟩

private theorem mSetPhase2_preserves (cap rOrd : ℕ) {j : Fin (42 + rOrd)}
    (hj : 2 ≤ j.val ∧ j.val ≤ 6) : (mSetPhase2Code cap rOrd).Preserves j := by
  have hne : ∀ k : Fin (42 + rOrd), (k.val < 2 ∨ 7 ≤ k.val) → j ≠ k := fun k hk h => by
    subst h; omega
  refine ⟨⟨mSet_op_preserves hj rfl (by fin_set), mSet_op_preserves hj rfl (by fin_set),
      loadRecord_preserves _ _ _ _ (fun h => h.elim (hne _ (by fin_set)) fun ⟨i, hi⟩ =>
        hne _ (Or.inr (by fin_cases i <;> dsimp <;> fin_set)) hi),
      allocWords_preserves _ _ _ _ ![_, _, _, _, _, _] (hne _ (by fin_set)) (hne _ (by fin_set))
        (hne _ (by fin_set))⟩,
    ⟨readNullableField_preserves _ _ _ _ 5 (hne _ (by fin_set)) (hne _ (by fin_set)),
     mSet_op_preserves hj rfl (by fin_set),
     ⟨⟨mSet_op_preserves hj rfl (by fin_set), mSet_op_preserves hj rfl (by fin_set),
       allocWords_preserves _ _ _ _ ![_, _, _, _, _, _] (hne _ (by fin_set)) (hne _ (by fin_set))
         (hne _ (by fin_set))⟩,
      ⟨mSet_op_preserves hj rfl (by fin_set), mSet_op_preserves hj rfl (by fin_set)⟩⟩⟩⟩

private theorem mSetPhase3_preserves (rOrd : ℕ) {j : Fin (42 + rOrd)}
    (hj : 2 ≤ j.val ∧ j.val ≤ 6) : (mSetPhase3Body rOrd).Preserves j := by
  have hne : ∀ k : Fin (42 + rOrd), (k.val < 2 ∨ 7 ≤ k.val) → j ≠ k := fun k hk h => by
    subst h; omega
  have hnl : ∀ {n} {fs : Fin n → Fin (42 + rOrd)}, (∀ i, 7 ≤ (fs i).val) →
      ¬LoadRecordLocal (mSetCur rOrd) fs j := fun hf h =>
    h.elim (hne _ (by fin_set)) fun ⟨i, hi⟩ => hne _ (Or.inr (hf i)) hi
  exact ⟨⟨loadRecord_preserves _ _ _ _ (hnl fun i => by fin_cases i <;> dsimp <;> fin_set),
      mSet_op_preserves hj rfl (by fin_set),
      loadRecord_preserves _ _ _ _ (hnl fun i => by fin_cases i <;> dsimp <;> fin_set),
      ⟨mSet_op_preserves hj rfl (by fin_set), mSet_op_preserves hj rfl (by fin_set)⟩,
      mSet_op_preserves hj rfl (by fin_set), mSet_op_preserves hj rfl (by fin_set),
      mSet_op_preserves hj rfl (by fin_set)⟩,
    Code.preserves_rename_of_forall_ne balanceCode _ j
      (fun a => (fin_lt_18_ne_bal (by omega) a).symm),
    mSet_op_preserves hj rfl (by fin_set), mSet_op_preserves hj rfl (by fin_set)⟩

/-- `mSetCode cap C` preserves the caller input registers `(root, key, val, zero, one)`. -/
theorem mSet_preserves {rOrd : ℕ} (cap : ℕ) (C : OrdCode rOrd) :
    (mSetCode cap C).Preserves (mSetRootReg rOrd) ∧
      (mSetCode cap C).Preserves (mSetKeyReg rOrd) ∧
      (mSetCode cap C).Preserves (mSetValReg rOrd) ∧
      (mSetCode cap C).Preserves (mSetZeroReg rOrd) ∧
      (mSetCode cap C).Preserves (mSetOneReg rOrd) := by
  have step : ∀ {j : Fin (42 + rOrd)}, 2 ≤ j.val ∧ j.val ≤ 6 → (mSetCode cap C).Preserves j :=
    fun hj => ⟨mSet_op_preserves hj rfl (by fin_set), mSet_op_preserves hj rfl (by fin_set),
      mSet_op_preserves hj rfl (by fin_set), mSet_op_preserves hj rfl (by fin_set),
      mSetPhase1_preserves C hj, mSetPhase2_preserves cap rOrd hj, mSetPhase3_preserves rOrd hj⟩
  exact ⟨step (by fin_set), step (by fin_set), step (by fin_set),
    step (by fin_set), step (by fin_set)⟩

/-- `mSetCode cap C` does not inspect the physical word width `w` when `C.eqCode` and `C.ltCode`
do not. -/
theorem mSet_not_readsWidth {rOrd : ℕ} (cap : ℕ) (C : OrdCode rOrd)
    (heq : ¬C.eqCode.ReadsWidth) (hlt : ¬C.ltCode.ReadsWidth) :
    ¬(mSetCode cap C).ReadsWidth := by
  have heqB := descendEqCheck_not_readsWidth C (mSetHpReg rOrd) (mSetOneReg rOrd)
    (mSetKeyReg rOrd) (mSetCurPtr rOrd) (mSetTmpL rOrd) (mSetCmp rOrd) (base := 42) heq
  have hltB := C.callBank_not_readsWidth false (mSetHpReg rOrd) (mSetOneReg rOrd)
    (mSetKeyReg rOrd) (mSetTmpL rOrd) (mSetCmp rOrd) (base := 42) hlt
  have hbal : ¬(balanceCode.rename (mSetBalMap rOrd)).ReadsWidth :=
    mt (Code.readsWidth_rename _ _).mp balanceCode_not_readsWidth
  simp [mSetCode, mSetPhase1Body, mSetPhase1NeCode, mSetPhase1PushCode, mSetPhase2Code,
    mSetPhase3Body, mSetPhase3PopCode, mapTreeSize, Code.ReadsWidth, Op.ReadsWidth, Op.bin, heqB,
    hltB, hbal, allocWords_not_readsWidth, branchReadChild_not_readsWidth,
    readNullableField_not_readsWidth, loadRecord_not_readsWidth]

/-- `mSetCode cap C` is deterministic (`rand`-free) when `C.eqCode` and `C.ltCode` are. -/
theorem mSet_isRandFree {rOrd : ℕ} (cap : ℕ) (C : OrdCode rOrd)
    (heq : C.eqCode.IsRandFree) (hlt : C.ltCode.IsRandFree) :
    (mSetCode cap C).IsRandFree :=
  ⟨trivial, trivial, trivial, trivial,
   ⟨descendEqCheck_isRandFree _ _ _ _ _ _ _ (base := 42) heq,
    ⟨⟨trivial, trivial, trivial⟩,
     ⟨C.callBank_isRandFree false _ _ _ _ _ (base := 42) hlt, ⟨trivial, trivial⟩,
      allocWords_isRandFree .., trivial,
      branchReadChild_isRandFree ..⟩⟩⟩,
   ⟨⟨trivial, trivial, loadRecord_isRandFree .., allocWords_isRandFree ..⟩,
    ⟨readNullableField_isRandFree .., trivial,
     ⟨⟨trivial, trivial, allocWords_isRandFree ..⟩, ⟨trivial, trivial⟩⟩⟩⟩,
   ⟨⟨loadRecord_isRandFree .., trivial, loadRecord_isRandFree .., ⟨trivial, trivial⟩,
     trivial, trivial, trivial⟩,
    Code.isRandFree_rename _ balanceCode_isRandFree, trivial, trivial⟩⟩

/-- Exact compiled instruction count of `mSetCode cap C` (linear in comparator sizes and
independent of `cap`). -/
theorem mSetCode_size {rOrd : ℕ} (cap : ℕ) (C : OrdCode rOrd) :
    (mSetCode cap C).size = C.eqCode.size + C.ltCode.size + balanceCode.size + 129 := by
  simp only [mSetCode, mSetPhase1Body, mSetPhase1NeCode, mSetPhase1PushCode, mSetPhase2Code,
    mSetPhase3Body, mSetPhase3PopCode, mapTreeSize, Cslib.Program.Code.size, Code.size_rename,
    descendEqCheckCode_size, OrdCode.callBank_size, Bool.cond_false, branchReadChild_size,
    allocWords, storeRecord, storeCursor, loadRecord, loadCursor, readNullableField, readField,
    readAt]
  omega

/-! ## 2. Private Path Stack Representation, Record Loading, and Zipper Helpers -/

private inductive PathStackRep {α β : Type} (w : ℕ) :
    ℕ → (ℕ → ℕ) → (α → ℕ → Prop) → (β → ℕ → Prop) →
    List (MapAVL.ZipperFrame α β) → MapAVL α β → ℕ → Prop
  | nil {hp : ℕ} {mem : ℕ → ℕ} {Rk : α → ℕ → Prop} {Rv : β → ℕ → Prop} (hole : MapAVL α β) :
      PathStackRep w hp mem Rk Rv [] hole 0
  | cons {hp : ℕ} {mem : ℕ → ℕ} {Rk : α → ℕ → Prop} {Rv : β → ℕ → Prop}
      {f : MapAVL.ZipperFrame α β} {rest : List (MapAVL.ZipperFrame α β)}
      {hole : MapAVL α β} {ptr parentPtr tailPtr : ℕ} :
      1 ≤ ptr → ptr + 3 ≤ hp → Fits w ptr →
      (Block.mk ptr 3).Realizes mem ![parentPtr, if f.right then 1 else 0, tailPtr] →
      MapAVL.Rep w hp mem Rk Rv (AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling)
        parentPtr →
      PathStackRep w hp mem Rk Rv rest (AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling)
        tailPtr →
      PathStackRep w hp mem Rk Rv (f :: rest) hole ptr

private theorem PathStackRep.nil_ptr {α β : Type} {w hp : ℕ} {mem : ℕ → ℕ}
    {Rk : α → ℕ → Prop} {Rv : β → ℕ → Prop} {hole : MapAVL α β} {ptr : ℕ}
    (h : PathStackRep w hp mem Rk Rv [] hole ptr) : ptr = 0 := by cases h; rfl

private theorem PathStackRep.frame {α β : Type} {w hp hp' : ℕ} {mem mem' : ℕ → ℕ}
    {Rk Rk' : α → ℕ → Prop} {Rv Rv' : β → ℕ → Prop} (hext : PrefixFrame hp hp hp' mem mem')
    (hRk : ∀ a p, Rk a p → Rk' a p) (hRv : ∀ b p, Rv b p → Rv' b p) :
    ∀ {stack : List (MapAVL.ZipperFrame α β)} {hole : MapAVL α β} {ptr : ℕ},
      PathStackRep w hp mem Rk Rv stack hole ptr →
      PathStackRep w hp' mem' Rk' Rv' stack hole ptr
  | _, _, _, .nil hole => .nil hole
  | _, _, _, .cons h1 hbd hfit hcell hpar htl =>
    .cons h1 (hbd.trans hext.le) hfit (hext.realizes_block hbd hcell)
      (hpar.frame hext hRk hRv) (htl.frame hext hRk hRv)

private abbrev MapRepAt {B : Type} {S : SortInterp B} {w : ℕ} (BRep : BaseRepr S w)
    (k v : Ty B) (hp : ℕ) (mem : ℕ → ℕ) (t : MapAVL (k.denote S) (v.denote S))
    (ptr : ℕ) : Prop :=
  MapAVL.Rep w hp mem (ValRep BRep hp mem k) (ValRep BRep hp mem v) t ptr

private abbrev StackRepAt {B : Type} {S : SortInterp B} {w : ℕ} (BRep : BaseRepr S w)
    (k v : Ty B) (hp : ℕ) (mem : ℕ → ℕ)
    (stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S)))
    (hole : MapAVL (k.denote S) (v.denote S)) (ptr : ℕ) : Prop :=
  PathStackRep w hp mem (ValRep BRep hp mem k) (ValRep BRep hp mem v) stack hole ptr

private theorem PathStackRep.frame_eq {B : Type} {S : SortInterp B} {w : ℕ} {BRep : BaseRepr S w}
    {k v : Ty B} {hp hp' : ℕ} {mem mem' : ℕ → ℕ} (hext : PrefixFrame hp hp hp' mem mem')
    {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {hole : MapAVL (k.denote S) (v.denote S)} {ptr ptr' : ℕ} (hptr : ptr' = ptr)
    (h : PathStackRep w hp mem (ValRep BRep hp mem k) (ValRep BRep hp mem v) stack hole ptr) :
    PathStackRep w hp' mem' (ValRep BRep hp' mem' k) (ValRep BRep hp' mem' v) stack hole ptr' := by
  rw [hptr]
  exact h.frame hext (fun _ _ => ValRep.frame hext) (fun _ _ => ValRep.frame hext)

private theorem block6_slice4 {p off : ℕ} {mem : ℕ → ℕ} {v : Fin 6 → ℕ} (hoff : off ≤ 2)
    (h : (Block.mk p 6).Realizes mem v) :
    (Block.mk (p + off) 4).Realizes mem (fun i => v ⟨i.val + off, by
      have : i.val < 4 := i.isLt
      omega⟩) := fun i => by
  have hiLt : i.val < 4 := i.isLt
  have hi := h ⟨i.val + off, show i.val + off < 6 by omega⟩
  simpa only [Block.read, Nat.add_assoc, Nat.add_comm off] using hi

private theorem loadBlock_execWithin {w rOrd n : ℕ} [NeZero n] (addr : Fin (42 + rOrd))
    (fields : Fin n → Fin (42 + rOrd)) (vals : Fin n → ℕ) (x : Data (42 + rOrd))
    (hone : x.regs 6 = 1) (hfit : Fits w (x.regs addr + (n - 1)))
    (hreal : (Block.mk (x.regs addr) n).Realizes x.mem vals)
    (hf_cur : ∀ i, fields i ≠ mSetCur rOrd := by
      intro i
      fin_cases i <;> dsimp <;> fin_set)
    (hf_one : ∀ i, fields i ≠ mSetOneReg rOrd := by
      intro i
      fin_cases i <;> dsimp <;> fin_set)
    (hinj : Function.Injective fields := by
      intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by dsimp; fin_set)) :
    ∃ y, ExecWithin w (loadRecord addr (mSetCur rOrd) (mSetOneReg rOrd) fields) x y (2 * n) ∧
      y.mem = x.mem ∧ (∀ i, y.regs (fields i) = vals i) ∧
      ∀ j, j ≠ mSetCur rOrd → (∀ i, j ≠ fields i) → y.regs j = x.regs j := by
  obtain ⟨y, hy, hm, hf, _, hfr⟩ := loadRecord_exec addr (mSetCur rOrd) (mSetOneReg rOrd)
    fields x (by fin_set) hf_cur hf_one hinj (mSetOneReg_eq rOrd ▸ hone) hfit
  exact ⟨y, hy.within, hm, fun i => (hf i).trans (hreal i), fun j jc hfj =>
    hfr j fun h => h.elim jc fun ⟨i, hi⟩ => hfj i hi⟩

private theorem allocNode_execWithin {B : Type} {S : SortInterp B} {w rOrd : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B} {kVal : k.denote S} {vVal : v.denote S}
    {l rT : MapAVL (k.denote S) (v.denote S)}
    (lReg rReg hReg szReg : Fin (42 + rOrd)) (x : Data (42 + rOrd))
    (hpos : 1 ≤ x.regs 0) (hone : x.regs 6 = 1) (hfitHp : Fits w (x.regs 0 + 6))
    (hfitSz : Fits w (l.numNodes + 1 + rT.numNodes))
    (hhReg : x.regs hReg = max l.cachedHeight rT.cachedHeight + 1)
    (hszReg : x.regs szReg = l.numNodes + 1 + rT.numNodes)
    (hk : ValRep BRep (x.regs 0) x.mem k kVal (x.regs 3))
    (hv : ValRep BRep (x.regs 0) x.mem v vVal (x.regs 4))
    (hl : MapRepAt BRep k v (x.regs 0) x.mem l (x.regs lReg))
    (hr : MapRepAt BRep k v (x.regs 0) x.mem rT (x.regs rReg))
    (hl_cur : lReg ≠ mSetCur rOrd := by fin_set) (hr_cur : rReg ≠ mSetCur rOrd := by fin_set)
    (hh_cur : hReg ≠ mSetCur rOrd := by fin_set) (hsz_cur : szReg ≠ mSetCur rOrd := by fin_set) :
    ∃ y, ExecWithin w
        (allocWords (mSetHpReg rOrd) (mSetResReg rOrd) (mSetCur rOrd) (mSetOneReg rOrd)
          ![mSetKeyReg rOrd, mSetValReg rOrd, lReg, rReg, hReg, szReg]) x y 15 ∧
      y.regs 0 = x.regs 0 + 6 ∧ PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      MapRepAt BRep k v (y.regs 0) y.mem
        (.node (kVal, vVal) (max l.cachedHeight rT.cachedHeight + 1) l rT) (y.regs 1) ∧
      ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 7 → y.regs j = x.regs j := by
  obtain ⟨y, hy, hy0, hext, hrep, hyr⟩ := MapAVL.Rep.allocWords_node
    (mSetHpReg rOrd) (mSetResReg rOrd) (mSetCur rOrd) (mSetOneReg rOrd)
    (mSetKeyReg rOrd) (mSetValReg rOrd) lReg rReg hReg szReg x
    (mSetHpReg_eq rOrd ▸ hpos) (by fin_set) (by fin_set) (by fin_set)
    hl_cur hr_cur hh_cur hsz_cur (by fin_set) (by fin_set) (by fin_set) (by fin_set)
    (mSetOneReg_eq rOrd ▸ hone) (mSetHpReg_eq rOrd ▸ hfitHp) hfitSz hhReg hszReg
    (mSetHpReg_eq rOrd ▸ mSetKeyReg_eq rOrd ▸ hk) (mSetHpReg_eq rOrd ▸ mSetValReg_eq rOrd ▸ hv)
    (mSetHpReg_eq rOrd ▸ hl) (mSetHpReg_eq rOrd ▸ hr)
  rw [mSetHpReg_eq] at hy0 hext hrep
  rw [mSetResReg_eq] at hrep
  exact ⟨y, hy.within, hy0, hext, hrep, fun j j0 j1 j7 =>
    hyr j (by rwa [mSetHpReg_eq]) (by rwa [mSetResReg_eq]) (by rwa [mSetCur_eq])⟩

private theorem zipper_toList_mkNodeAt {α β : Type} (f : MapAVL.ZipperFrame α β)
    (hole : MapAVL α β) :
    MapAVL.toList (AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling) =
      if f.right then f.sibling.toList ++ (f.key, f.val) :: hole.toList
      else hole.toList ++ (f.key, f.val) :: f.sibling.toList := by
  cases f.right <;> simp [AVLTree.mkNodeAt, AVLTree.mkNode, MapAVL.toList_node]

section ZipperProps

variable {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O} {k v : Ty B}
  {eqE ltE : Expr O [k, k] .bool}

private theorem zipper_hole_subset {key : k.denote S} :
    ∀ {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
      {hole origRoot : MapAVL (k.denote S) (v.denote S)},
      MapAVL.ZipperValid OI ltE key stack hole origRoot → ∀ p ∈ hole.toList, p ∈ origRoot.toList
  | [], _, _, rfl, _, hp => hp
  | f :: _, hole, _, ⟨_, _, hz⟩, p, hp =>
    zipper_hole_subset hz p (by rw [zipper_toList_mkNodeAt]; cases f.right <;> simp [hp])

private theorem zipper_hole_numNodes_le {key : k.denote S} :
    ∀ {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
      {hole origRoot : MapAVL (k.denote S) (v.denote S)},
      MapAVL.ZipperValid OI ltE key stack hole origRoot → hole.numNodes ≤ origRoot.numNodes
  | [], _, _, rfl => le_rfl
  | f :: _, hole, _, ⟨_, _, hz⟩ => by
    have hle := zipper_hole_numNodes_le hz
    rw [AVLTree.numNodes_mkNodeAt] at hle; omega

private theorem zipper_origRoot_get_eq_none (hord : LawfulMapOrd OI eqE ltE) {key : k.denote S} :
    ∀ {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
      {hole origRoot : MapAVL (k.denote S) (v.denote S)},
      MapAVL.ZipperValid OI ltE key stack hole origRoot →
      hole.get OI eqE ltE key = none → origRoot.get OI eqE ltE key = none
  | [], _, _, rfl, hget => hget
  | f :: _, hole, _, ⟨hpV, hlt, hz⟩, hget => by
    refine zipper_origRoot_get_eq_none hord hz ?_
    rw [MapAVL.Ordered.get_eq_mapLookup hord key hpV.1, zipper_toList_mkNodeAt]
    have hpOrd := hpV.1
    cases hdir : f.right
    · simp only [AVLTree.mkNodeAt, AVLTree.mkNode, hdir, Bool.false_eq_true, ↓reduceIte]
        at hlt hpOrd ⊢
      obtain ⟨hol, _, _, hpk_r⟩ := hpOrd
      have hne := (hord.eq_symm _ _).symm ▸ hord.lt_not_eq hlt
      have hr := mapLookup_eq_none_of_gt hord fun q hq => hord.lt_trans _ _ _ hlt (hpk_r q hq)
      have hl := (MapAVL.Ordered.get_eq_mapLookup hord key hol).symm.trans hget
      simp [mapLookup_append, mapLookup_cons, hl, hne, hr]
    · simp only [AVLTree.mkNodeAt, AVLTree.mkNode, hdir, ↓reduceIte] at hlt hpOrd ⊢
      obtain ⟨_, hor, hl_pk, _⟩ := hpOrd
      have hne := hord.lt_not_eq hlt
      have hl := mapLookup_eq_none_of_lt hord fun q hq => hord.lt_trans _ _ _ (hl_pk q hq) hlt
      have hr := (MapAVL.Ordered.get_eq_mapLookup hord key hor).symm.trans hget
      simp [mapLookup_append, mapLookup_cons, hl, hne, hr]

private theorem zipper_rebuildBalance_keys_mem {key : k.denote S} :
    ∀ {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
      {hole origRoot newHole : MapAVL (k.denote S) (v.denote S)},
      MapAVL.ZipperValid OI ltE key stack hole origRoot →
      (∀ p ∈ newHole.toList, p.1 = key ∨ ∃ q ∈ hole.toList, p.1 = q.1) →
      ∀ p ∈ (MapAVL.rebuildBalance stack newHole).toList,
        p.1 = key ∨ ∃ q ∈ origRoot.toList, p.1 = q.1
  | [], _, _, _, rfl, hnew, p, hp => hnew p hp
  | f :: rest, hole, _, newHole, ⟨_, _, hz⟩, hnew, p, hp => by
    refine zipper_rebuildBalance_keys_mem (stack := rest) hz (fun a ha => ?_) p hp
    rw [MapAVL.toList_balanceAt] at ha
    have hmem : ∀ q ∈ (f.key, f.val) :: f.sibling.toList,
        q ∈ MapAVL.toList (AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling) :=
      fun q hq => by
        rw [zipper_toList_mkNodeAt]
        cases f.right <;> (rcases List.mem_cons.1 hq with rfl | hq <;> simp [hq])
    cases hdir : f.right <;> simp only [hdir, Bool.false_eq_true, ↓reduceIte,
      List.mem_append, List.mem_cons] at ha
    · rcases ha with ha | rfl | ha
      · rcases hnew a ha with ha1 | ⟨q, hq, haq⟩
        · exact Or.inl ha1
        · exact Or.inr ⟨q, by rw [← hdir, zipper_toList_mkNodeAt, hdir]; simp [hq], haq⟩
      · exact Or.inr ⟨(f.key, f.val), by rw [← hdir]; exact hmem _ List.mem_cons_self, rfl⟩
      · exact Or.inr ⟨a, by rw [← hdir]; exact hmem _ (List.mem_cons_of_mem _ ha), rfl⟩
    · rcases ha with ha | rfl | ha
      · exact Or.inr ⟨a, by rw [← hdir]; exact hmem _ (List.mem_cons_of_mem _ ha), rfl⟩
      · exact Or.inr ⟨(f.key, f.val), by rw [← hdir]; exact hmem _ List.mem_cons_self, rfl⟩
      · rcases hnew a ha with ha1 | ⟨q, hq, haq⟩
        · exact Or.inl ha1
        · exact Or.inr ⟨q, by rw [← hdir, zipper_toList_mkNodeAt, hdir]; simp [hq], haq⟩

private theorem valid_replace_root_key (hord : LawfulMapOrd OI eqE ltE) {key k₀ : k.denote S}
    (val v₀ : v.denote S) {h₀ : ℕ} {l₀ r₀ : MapAVL (k.denote S) (v.denote S)}
    (hv : MapAVL.Valid OI ltE (.node (k₀, v₀) h₀ l₀ r₀))
    (heq : eqE.eval OI (.cons k₀ (.cons key .nil)) = true) :
    MapAVL.Valid OI ltE (.node (key, val) h₀ l₀ r₀) ∧
      (∀ z, MapAVL.get OI eqE ltE z (.node (key, val) h₀ l₀ r₀) =
        if eqE.eval OI (.cons z (.cons key .nil)) then some val
        else MapAVL.get OI eqE ltE z (.node (k₀, v₀) h₀ l₀ r₀)) := by
  obtain ⟨⟨hol, hor, hl, hr⟩, hhc, hbal⟩ := hv
  refine ⟨⟨⟨hol, hor, fun p hp => (hord.lt_congr_right p.1 k₀ key heq) ▸ hl p hp,
      fun p hp => (hord.lt_congr_left k₀ key p.1 heq) ▸ hr p hp⟩, hhc, hbal⟩, fun z => ?_⟩
  have heqZ : eqE.eval OI (.cons key (.cons z .nil)) = eqE.eval OI (.cons z (.cons key .nil)) :=
    hord.eq_symm _ _
  have heqK : eqE.eval OI (.cons k₀ (.cons z .nil)) = eqE.eval OI (.cons z (.cons key .nil)) := by
    rw [hord.eq_symm k₀ z]
    exact Bool.eq_iff_iff.2 ⟨fun h => hord.eq_trans _ _ _ h heq,
      fun h => hord.eq_trans _ _ _ h ((hord.eq_symm _ _).trans heq)⟩
  have hltZ : ltE.eval OI (.cons z (.cons key .nil)) = ltE.eval OI (.cons z (.cons k₀ .nil)) :=
    (hord.lt_congr_right z k₀ key heq).symm
  by_cases hc : eqE.eval OI (.cons z (.cons key .nil)) = true <;>
    simp only [MapAVL.get, heqZ, heqK, hltZ, hc, ↓reduceIte, Bool.false_eq_true]

end ZipperProps

/-! ## 3. Phase 1: Binary-Search Descent and Path Stack Construction -/

section Phase1

variable {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O} {w rOrd W : ℕ}
  {BRep : BaseRepr S w} {k v : Ty B} {eqE ltE : Expr O [k, k] .bool}

private theorem mSetPhase1_push (key : k.denote S) (dirBit : Bool)
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {origRoot : MapAVL (k.denote S) (v.denote S)} (x₄ : Data (42 + rOrd))
    (hpos : 1 ≤ x₄.regs 0) (hzero : x₄.regs 5 = 0) (hone : x₄.regs 6 = 1)
    (hSpace : Fits w (x₄.regs 0 + 3)) (hdir : x₄.regs 13 = if dirBit then 1 else 0)
    (hdirCond : if dirBit then ltE.eval OI (.cons k₀ (.cons key .nil)) = true
      else ltE.eval OI (.cons key (.cons k₀ .nil)) = true)
    (hz : MapAVL.ZipperValid OI ltE key stack (.node (k₀, v₀) h l r) origRoot)
    (hcurV : MapAVL.Valid OI ltE (.node (k₀, v₀) h l r))
    (hcurRep : MapRepAt BRep k v (x₄.regs 0) x₄.mem (.node (k₀, v₀) h l r) (x₄.regs 8))
    (hstk : StackRepAt BRep k v (x₄.regs 0) x₄.mem stack (.node (k₀, v₀) h l r) (x₄.regs 9)) :
    let frame : MapAVL.ZipperFrame (k.denote S) (v.denote S) :=
      ⟨k₀, v₀, dirBit, if dirBit then l else r⟩
    ∃ y, ExecWithin w (mSetPhase1PushCode rOrd) x₄ y 15 ∧
      PrefixFrame (x₄.regs 0) (x₄.regs 0) (y.regs 0) x₄.mem y.mem ∧
      y.regs 0 = x₄.regs 0 + 3 ∧ y.regs 10 = x₄.regs 10 ∧
      MapAVL.ZipperValid OI ltE key (frame :: stack) (if dirBit then r else l) origRoot ∧
      StackRepAt BRep k v (y.regs 0) y.mem (frame :: stack) (if dirBit then r else l) (y.regs 9) ∧
      MapRepAt BRep k v (y.regs 0) y.mem (if dirBit then r else l) (y.regs 8) := by
  intro frame
  have hpar : AVLTree.mkNodeAt dirBit (k₀, v₀) (if dirBit then r else l)
      (if dirBit then l else r) = .node (k₀, v₀) h l r := by
    obtain ⟨rfl, _⟩ := hcurV.2.1
    cases dirBit <;> simp [AVLTree.mkNodeAt, AVLTree.mkNode]
  apply WP.exists_execWithin
  dsimp only [mSetPhase1PushCode]
  obtain ⟨x₅, hx₅, hx₅tr, hx₅hp, -, hext₅, hcell₅, hx₅r⟩ := allocWords_exec
    (mSetHpReg rOrd) (mSetTmpR rOrd) (mSetCur rOrd) (mSetOneReg rOrd)
    ![mSetCurPtr rOrd, mSetDir rOrd, mSetStack rOrd] x₄ (by fin_set)
    (fun i => by fin_cases i <;> dsimp <;> fin_set) (by fin_set) (by fin_set) (by fin_set)
    (by fin_set) (mSetOneReg_eq rOrd ▸ hone) (mSetHpReg_eq rOrd ▸ hSpace)
  apply WP.seq
  refine WP.of_execWithin hx₅.within ?_
  rw [mSetHpReg_eq] at hx₅tr hx₅hp hext₅
  rw [mSetTmpR_eq] at hx₅tr
  wram_exec
  set x₆ := x₅.set (mSetStack rOrd) (x₅.regs (mSetTmpR rOrd))
  have hcond : if !dirBit then Cond.Holds (.eq (mSetDir rOrd) (mSetZeroReg rOrd)) x₆
      else ¬Cond.Holds (.eq (mSetDir rOrd) (mSetZeroReg rOrd)) x₆ := by
    have h13 : x₆.regs (mSetDir rOrd) = if dirBit then 1 else 0 := by
      set_simp [x₆] using (hx₅r 13 (by fin_set) (by fin_set) (by fin_set)).trans hdir
    have h5 : x₆.regs (mSetZeroReg rOrd) = 0 := by
      set_simp [x₆] using (hx₅r 5 (by fin_set) (by fin_set) (by fin_set)).trans hzero
    cases dirBit <;> simp [Cond.Holds, h13, h5]
  wram_call (branchReadChild_execWithin (.eq (mSetDir rOrd) (mSetZeroReg rOrd))
    (mSetHpReg rOrd) (mSetCurPtr rOrd) (mSetCur rOrd) (!dirBit) x₆ (by fin_set) (by fin_set)
    (by fin_set) (by set_simp [x₆, hx₅hp] using hSpace) hcond
    (by set_simp [x₆] using
      MapAVL.Rep.frame_eq hext₅ (hx₅r 8 (by fin_set) (by fin_set) (by fin_set)) hcurRep))
    with y ⟨hym, hy0, hnext, hyk⟩
  rw [mSetHpReg_eq] at hy0 hnext
  rw [mSetCurPtr_eq] at hnext
  have hy0' : y.regs 0 = x₄.regs 0 + 3 := hy0.trans (by set_simp [x₆] using hx₅hp)
  have hextFin : PrefixFrame (x₄.regs 0) (x₄.regs 0) (y.regs 0) x₄.mem y.mem := by
    simpa only [hym, show x₆.mem = x₅.mem from rfl, hy0', hx₅hp] using hext₅
  have hy9 : y.regs 9 = x₄.regs 0 :=
    (hyk 9 (by fin_set) (by fin_set)).trans (by set_simp [x₆] using hx₅tr)
  have harr : (fun i : Fin 3 => x₄.regs (![mSetCurPtr rOrd, mSetDir rOrd, mSetStack rOrd] i)) =
      ![x₄.regs 8, if dirBit then 1 else 0, x₄.regs 9] := by
    funext i
    fin_cases i <;> simp [mSetCurPtr_eq, mSetDir_eq, mSetStack_eq, hdir]
  rw [mSetTmpR_eq, hx₅tr, harr] at hcell₅
  refine ⟨by omega, hextFin, hy0',
    (hyk 10 (by fin_set) (by fin_set)).trans
      (by set_simp [x₆] using hx₅r 10 (by fin_set) (by fin_set) (by fin_set)),
    ⟨by simpa only [frame, hpar] using hcurV, hdirCond, by simpa only [frame, hpar] using hz⟩,
    .cons (hy9 ▸ hpos) (by omega) (hy9 ▸ (by fits)) (by rw [hym, hy9]; exact hcell₅)
      (by dsimp only [frame]; rw [hpar]; exact MapAVL.Rep.frame_eq hextFin rfl hcurRep)
      (by dsimp only [frame]; rw [hpar]; exact hstk.frame_eq hextFin rfl),
    by cases dirBit <;> exact hnext⟩

private theorem mSetPhase1_step_ne (R : OrdRealization OI BRep eqE ltE rOrd)
    (hord : LawfulMapOrd OI eqE ltE) (key : k.denote S)
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {origRoot : MapAVL (k.denote S) (v.denote S)} (x₂ : Data (42 + rOrd))
    (hpos : 1 ≤ x₂.regs 0) (hzero : x₂.regs 5 = 0) (hone : x₂.regs 6 = 1)
    (hW : max (eqE.staticWidth W) (ltE.staticWidth W) ≤ w)
    (hkFits : k.Fits S W key) (hk0Fits : k.Fits S W k₀)
    (hSpace : Fits w (x₂.regs 0 + R.ltSpace + 3))
    (heqf : eqE.eval OI (.cons k₀ (.cons key .nil)) = false)
    (hz : MapAVL.ZipperValid OI ltE key stack (.node (k₀, v₀) h l r) origRoot)
    (hcurV : MapAVL.Valid OI ltE (.node (k₀, v₀) h l r))
    (hkeyRep : ValRep BRep (x₂.regs 0) x₂.mem k key (x₂.regs 3))
    (hk0Rep : ValRep BRep (x₂.regs 0) x₂.mem k k₀ (x₂.regs 14))
    (hcurRep : MapRepAt BRep k v (x₂.regs 0) x₂.mem (.node (k₀, v₀) h l r) (x₂.regs 8))
    (hstk : StackRepAt BRep k v (x₂.regs 0) x₂.mem stack (.node (k₀, v₀) h l r) (x₂.regs 9)) :
    let dirBit := !ltE.eval OI (.cons key (.cons k₀ .nil))
    let frame : MapAVL.ZipperFrame (k.denote S) (v.denote S) :=
      ⟨k₀, v₀, dirBit, if dirBit then l else r⟩
    ∃ y, ExecWithin w (mSetPhase1NeCode R.toOrdCode) x₂ y (R.ltTime + 24) ∧
      PrefixFrame (x₂.regs 0) (x₂.regs 0) (y.regs 0) x₂.mem y.mem ∧
      y.regs 0 ≤ x₂.regs 0 + R.ltSpace + 3 ∧ y.regs 10 = x₂.regs 10 ∧
      MapAVL.ZipperValid OI ltE key (frame :: stack) (if dirBit then r else l) origRoot ∧
      StackRepAt BRep k v (y.regs 0) y.mem (frame :: stack) (if dirBit then r else l) (y.regs 9) ∧
      MapRepAt BRep k v (y.regs 0) y.mem (if dirBit then r else l) (y.regs 8) := by
  intro dirBit frame
  have hdirCond : if dirBit then ltE.eval OI (.cons k₀ (.cons key .nil)) = true
      else ltE.eval OI (.cons key (.cons k₀ .nil)) = true := by
    dsimp only [dirBit]
    rcases hord.trichotomy key k₀ with h1 | h1 | h1
    · simp [h1]
    · exact absurd ((hord.eq_symm _ _).trans h1) (by simp [heqf])
    · have hf : ltE.eval OI (.cons key (.cons k₀ .nil)) = false := by
        cases hc : (ltE.eval OI (.cons key (.cons k₀ .nil)) : Bool)
        · rfl
        · exact absurd (hord.lt_trans _ _ _ hc h1) (by simp [hord.lt_irrefl])
      simp [hf, h1]
  apply WP.exists_execWithin
  dsimp only [mSetPhase1NeCode]
  wram_call (descendLtCheck_execWithin R (mSetHpReg rOrd) (mSetOneReg rOrd) (mSetKeyReg rOrd)
    (mSetCurPtr rOrd) (mSetTmpL rOrd) (mSetCmp rOrd) key x₂ (by fin_set) (by fin_set) (by fin_set)
    (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set) (mSetHpReg_eq rOrd ▸ hpos)
    (mSetOneReg_eq rOrd ▸ hone) ((le_max_right _ _).trans hW)
    hkFits hk0Fits (mSetHpReg_eq rOrd ▸ (by fits))
    (mSetHpReg_eq rOrd ▸ mSetKeyReg_eq rOrd ▸ hkeyRep)
    (mSetHpReg_eq rOrd ▸ mSetTmpL_eq rOrd ▸ hk0Rep)
    (mSetHpReg_eq rOrd ▸ mSetCurPtr_eq rOrd ▸ hcurRep))
    with x₃ ⟨hext₃, hsp₃, hcmp₃, hcur₃, hx₃keep⟩
  rw [mSetHpReg_eq] at hext₃ hsp₃ hcur₃
  rw [mSetCurPtr_eq] at hcur₃
  rw [mSetCmp_eq] at hcmp₃
  have hx₃5 := (hx₃keep 5 (by fin_set) (by fin_set) (by fin_set)).trans hzero
  have hx₃6 := (hx₃keep 6 (by fin_set) (by fin_set) (by fin_set)).trans hone
  have hdirExec : ExecWithin (B := .standard) w
      (Code.branch (.eq (mSetCmp rOrd) (mSetOneReg rOrd))
        (.op (.copy (mSetDir rOrd) (mSetZeroReg rOrd)))
        (.op (.copy (mSetDir rOrd) (mSetOneReg rOrd))))
      x₃ (x₃.set (mSetDir rOrd) (if dirBit then 1 else 0)) 3 := by
    cases hlt : ltE.eval OI (.cons key (.cons k₀ .nil)) <;>
      simp only [dirBit, hlt, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    · rw [← hx₃6, ← mSetOneReg_eq]
      exact Exec.copy.within.branch_neg
        (by simp [Cond.Holds, mSetCmp_eq, mSetOneReg_eq, hcmp₃, hlt, hx₃6])
    · rw [← hx₃5, ← mSetZeroReg_eq]
      exact (Exec.copy.within.branch_pos
        (by simp [Cond.Holds, mSetCmp_eq, mSetOneReg_eq, hcmp₃, hlt, hx₃6])).mono (by omega)
  wram_call hdirExec with x₄ hx₄eq
  have hx₄0 : x₄.regs 0 = x₃.regs 0 := by set_simp [hx₄eq]
  wram_call (mSetPhase1_push key dirBit x₄ (hx₄0.symm ▸ hext₃.le.trans' hpos)
    (by set_simp [hx₄eq] using hx₃5) (by set_simp [hx₄eq] using hx₃6) (hx₄0.symm ▸ (by fits))
    (by set_simp [hx₄eq]) hdirCond hz hcurV (by set_simp [hx₄eq] using hcur₃)
    (by set_simp [hx₄eq] using
      hstk.frame_eq hext₃ (hx₃keep 9 (by fin_set) (by fin_set) (by fin_set))))
    with y ⟨hext₄, hy0, hy10, hz', hstk', hnext⟩
  have hx₄m : x₄.mem = x₃.mem := (congrArg Data.mem hx₄eq).trans rfl
  exact ⟨by omega, hext₃.trans_frontier (hx₄0 ▸ hx₄m ▸ hext₄), by omega,
    hy10.trans (by set_simp [hx₄eq] using hx₃keep 10 (by fin_set) (by fin_set) (by fin_set)),
    hz', hstk', hnext⟩

private theorem mSetPhase1_step (R : OrdRealization OI BRep eqE ltE rOrd)
    (hord : LawfulMapOrd OI eqE ltE) (key : k.denote S)
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {origRoot : MapAVL (k.denote S) (v.denote S)} (x : Data (42 + rOrd))
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 5 = 0) (hone : x.regs 6 = 1)
    (hW : max (eqE.staticWidth W) (ltE.staticWidth W) ≤ w)
    (hkFits : k.Fits S W key) (hk0Fits : k.Fits S W k₀)
    (hSpace : Fits w (x.regs 0 + R.eqSpace + R.ltSpace + 3))
    (hz : MapAVL.ZipperValid OI ltE key stack (.node (k₀, v₀) h l r) origRoot)
    (hcurV : MapAVL.Valid OI ltE (.node (k₀, v₀) h l r))
    (hkeyRep : ValRep BRep (x.regs 0) x.mem k key (x.regs 3))
    (hcurRep : MapRepAt BRep k v (x.regs 0) x.mem (.node (k₀, v₀) h l r) (x.regs 8))
    (hstk : StackRepAt BRep k v (x.regs 0) x.mem stack (.node (k₀, v₀) h l r) (x.regs 9)) :
    ∃ y, ExecWithin w (mSetPhase1Body R.toOrdCode) x y (R.eqTime + R.ltTime + 33) ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      y.regs 0 ≤ x.regs 0 + R.eqSpace + R.ltSpace + 3 ∧
      (if eqE.eval OI (.cons k₀ (.cons key .nil)) then
        y.regs 10 = 1 ∧ y.regs 8 = 0 ∧ y.regs 11 = x.regs 8 ∧
        MapRepAt BRep k v (y.regs 0) y.mem (.node (k₀, v₀) h l r) (y.regs 11) ∧
        StackRepAt BRep k v (y.regs 0) y.mem stack (.node (k₀, v₀) h l r) (y.regs 9)
      else
        let dirBit := !ltE.eval OI (.cons key (.cons k₀ .nil))
        let frame : MapAVL.ZipperFrame (k.denote S) (v.denote S) :=
          ⟨k₀, v₀, dirBit, if dirBit then l else r⟩
        y.regs 10 = x.regs 10 ∧
        MapAVL.ZipperValid OI ltE key (frame :: stack) (if dirBit then r else l) origRoot ∧
        StackRepAt BRep k v (y.regs 0) y.mem (frame :: stack) (if dirBit then r else l) (y.regs 9) ∧
        MapRepAt BRep k v (y.regs 0) y.mem (if dirBit then r else l) (y.regs 8)) := by
  apply WP.exists_execWithin
  dsimp only [mSetPhase1Body]
  wram_call (descendEqCheck_execWithin R (mSetHpReg rOrd) (mSetOneReg rOrd) (mSetKeyReg rOrd)
    (mSetCurPtr rOrd) (mSetTmpL rOrd) (mSetCmp rOrd) key x (by fin_set) (by fin_set) (by fin_set)
    (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set) (by fin_set)
    (by fin_set) (by fin_set) (by fin_set) (mSetHpReg_eq rOrd ▸ hpos) (mSetOneReg_eq rOrd ▸ hone)
    ((le_max_left _ _).trans hW) hkFits hk0Fits
    (mSetHpReg_eq rOrd ▸ (by fits)) (mSetHpReg_eq rOrd ▸ mSetKeyReg_eq rOrd ▸ hkeyRep)
    (mSetHpReg_eq rOrd ▸ mSetCurPtr_eq rOrd ▸ hcurRep))
    with x₂ ⟨hext₂, hsp₂, hcmp₂, hk0₂, hcur₂, hkeep₂⟩
  rw [mSetHpReg_eq] at hext₂ hsp₂ hk0₂ hcur₂
  rw [mSetCmp_eq] at hcmp₂
  rw [mSetTmpL_eq] at hk0₂
  rw [mSetCurPtr_eq] at hcur₂
  have hx₂5 := (hkeep₂ 5 (by fin_set) (by fin_set) (by fin_set) (by fin_set)).trans hzero
  have hx₂6 := (hkeep₂ 6 (by fin_set) (by fin_set) (by fin_set) (by fin_set)).trans hone
  have hstk₂ := hstk.frame_eq hext₂ (hkeep₂ 9 (by fin_set) (by fin_set) (by fin_set) (by fin_set))
  cases heq : eqE.eval OI (.cons k₀ (.cons key .nil))
  · wram_exec [hcmp₂, heq, hx₂6, mSetCmp_eq, mSetOneReg_eq]
    wram_call (mSetPhase1_step_ne R hord key x₂ (hext₂.le.trans' hpos) hx₂5 hx₂6 hW hkFits hk0Fits
      (by fits) heq hz hcurV
      (ValRep.frame_eq hext₂ (hkeep₂ 3 (by fin_set) (by fin_set) (by fin_set) (by fin_set)) hkeyRep)
      hk0₂ hcur₂ hstk₂) with y ⟨hext₃, hsp₃, hy10, hz', hstk', hnext⟩
    exact ⟨by omega, hext₂.trans_frontier hext₃, by omega,
      hy10.trans (hkeep₂ 10 (by fin_set) (by fin_set) (by fin_set) (by fin_set)), hz', hstk', hnext⟩
  · wram_exec [hcmp₂, heq, hx₂5, hx₂6, mSetCmp_eq, mSetOneReg_eq, mSetZeroReg_eq]
    refine ⟨by set_simp using hext₂, by set_simp using hsp₂.trans (by omega), by set_simp,
      by set_simp, by set_simp using hkeep₂ 8 (by fin_set) (by fin_set) (by fin_set) (by fin_set),
      by set_simp using hcur₂, by set_simp using hstk₂⟩

private theorem mSetPhase1_loop_child (dirBit : Bool) {k₀ : k.denote S} {v₀ : v.denote S}
    {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    (hV : MapAVL.Valid OI ltE (.node (k₀, v₀) h l r))
    (hkeys : ∀ p ∈ MapAVL.toList (.node (k₀, v₀) h l r), k.Fits S W p.1) :
    let child := if dirBit then r else l
    child.cachedHeight + 1 ≤ h ∧ MapAVL.Valid OI ltE child ∧
      (∀ p ∈ child.toList, k.Fits S W p.1) := by
  obtain ⟨hhc, hhcL, hhcR⟩ := hV.2.1
  cases dirBit <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · refine ⟨by omega, ⟨hV.1.1, hhcL, hV.2.2.2.2.1⟩, fun p hp => ?_⟩
    exact hkeys p (by rw [MapAVL.toList_node]; exact List.mem_append.2 (Or.inl hp))
  · refine ⟨by omega, ⟨hV.1.2.1, hhcR, hV.2.2.2.2.2⟩, fun p hp => ?_⟩
    exact hkeys p (by
      rw [MapAVL.toList_node]
      exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ hp)))

private theorem mSetPhase1_loop (R : OrdRealization OI BRep eqE ltE rOrd)
    (hord : LawfulMapOrd OI eqE ltE) (key : k.denote S) :
    ∀ (t : MapAVL (k.denote S) (v.denote S))
      {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
      {origRoot : MapAVL (k.denote S) (v.denote S)} (x : Data (42 + rOrd)),
      1 ≤ x.regs 0 → x.regs 5 = 0 → x.regs 6 = 1 → x.regs 10 = 0 →
      max (eqE.staticWidth W) (ltE.staticWidth W) ≤ w → k.Fits S W key →
      (∀ p ∈ t.toList, k.Fits S W p.1) →
      MapAVL.ZipperValid OI ltE key stack t origRoot → MapAVL.Valid OI ltE t →
      Fits w (x.regs 0 + t.cachedHeight * (R.eqSpace + R.ltSpace + 3)) →
      ValRep BRep (x.regs 0) x.mem k key (x.regs 3) →
      MapRepAt BRep k v (x.regs 0) x.mem t (x.regs 8) →
      StackRepAt BRep k v (x.regs 0) x.mem stack t (x.regs 9) →
      ∃ y, ExecWithin w (.loop (.lt (mSetZeroReg rOrd) (mSetCurPtr rOrd))
          (mSetPhase1Body R.toOrdCode)) x y (t.cachedHeight * (R.eqTime + R.ltTime + 35) + 2) ∧
        PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
        y.regs 0 ≤ x.regs 0 + t.cachedHeight * (R.eqSpace + R.ltSpace + 3) ∧
        ((y.regs 10 = 1 ∧ ∃ k₀ v₀ h₀ l₀ r₀ stack',
          MapAVL.ZipperValid OI ltE key stack' (.node (k₀, v₀) h₀ l₀ r₀) origRoot ∧
          stack'.length ≤ t.cachedHeight + stack.length ∧
          MapAVL.Valid OI ltE (.node (k₀, v₀) h₀ l₀ r₀) ∧
          eqE.eval OI (.cons k₀ (.cons key .nil)) = true ∧
          MapRepAt BRep k v (y.regs 0) y.mem (.node (k₀, v₀) h₀ l₀ r₀) (y.regs 11) ∧
          StackRepAt BRep k v (y.regs 0) y.mem stack' (.node (k₀, v₀) h₀ l₀ r₀) (y.regs 9)) ∨
         (y.regs 10 = 0 ∧ ∃ stack', MapAVL.ZipperValid OI ltE key stack' .nil origRoot ∧
          stack'.length ≤ t.cachedHeight + stack.length ∧
          StackRepAt BRep k v (y.regs 0) y.mem stack' .nil (y.regs 9)))
  | .nil, stack, _, x, _, hzero, _, h10, _, _, _, hz, _, _, _, hcurRep, hstk => by
    have hcond : ¬Cond.Holds (.lt (mSetZeroReg rOrd) (mSetCurPtr rOrd)) x := by
      simp [Cond.Holds, mSetZeroReg_eq, mSetCurPtr_eq, hzero, hcurRep.nil_ptr]
    exact ⟨x, (ExecWithin.loop_exit hcond).mono (by simp), PrefixFrame.refl le_rfl,
      by simp, Or.inr ⟨h10, stack, hz, by simp, hstk⟩⟩
  | .node (k₀, v₀) h l r, stack, _, x, hpos, hzero, hone, h10, hW, hkFits, hkeys, hz, hV,
      hSpace, hkeyRep, hcurRep, hstk => by
    have hx8 : 1 ≤ x.regs 8 := match hcurRep with | .node hp .. => hp
    have hcond : Cond.Holds (.lt (mSetZeroReg rOrd) (mSetCurPtr rOrd)) x := by
      simp only [Cond.Holds, mSetZeroReg_eq, mSetCurPtr_eq, hzero]; omega
    obtain ⟨hhc, _, _⟩ := hV.2.1
    dsimp only [AVLTree.cachedHeight] at hSpace ⊢
    obtain ⟨x₁, hx₁, hext₁, hx₁sp, hstep⟩ := mSetPhase1_step R hord key x hpos hzero hone
      hW hkFits (hkeys (k₀, v₀) (by simp [MapAVL.toList_node]))
      (hSpace.of_le (by stride_omega)) hz hV hkeyRep hcurRep hstk
    have hx₁5 : x₁.regs 5 = 0 :=
      (hx₁.regs_eq (mSetPhase1_preserves R.toOrdCode (by fin_set))).trans hzero
    have hx₁6 : x₁.regs 6 = 1 :=
      (hx₁.regs_eq (mSetPhase1_preserves R.toOrdCode (by fin_set))).trans hone
    cases heq : eqE.eval OI (.cons k₀ (.cons key .nil))
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨hx₁10, hz', hstk', hnext⟩ := hstep
      obtain ⟨hchBd, hchV, hchKeys⟩ :=
        mSetPhase1_loop_child (!ltE.eval OI (.cons key (.cons k₀ .nil))) hV hkeys
      obtain ⟨y, hy, hext₂, hysp, hyres⟩ := mSetPhase1_loop R hord key _ x₁
        (hext₁.le.trans' hpos) hx₁5 hx₁6 (hx₁10.trans h10) hW hkFits hchKeys hz' hchV
        (hSpace.of_le (by stride_omega))
        (ValRep.frame_eq hext₁
          (hx₁.regs_eq (mSetPhase1_preserves R.toOrdCode (by fin_set))) hkeyRep)
        hnext hstk'
      refine ⟨y, (ExecWithin.loop_iter hcond hx₁ hy).mono (by stride_omega),
        hext₁.trans_frontier hext₂, by stride_omega, ?_⟩
      rcases hyres with ⟨h10', a, b, c, d, e, s', hz'', hl', hv', heq', hrep', hstk''⟩ |
            ⟨h10', s', hz'', hl', hstk''⟩
      · exact Or.inl ⟨h10', a, b, c, d, e, s', hz'', by simp only [List.length_cons] at hl'; omega,
          hv', heq', hrep', hstk''⟩
      · exact Or.inr ⟨h10', s', hz'', by simp only [List.length_cons] at hl'; omega, hstk''⟩
    · simp only [heq, ↓reduceIte] at hstep
      obtain ⟨hx₁10, hx₁8, _, hx₁rep, hx₁stk⟩ := hstep
      have hExit : ¬Cond.Holds (.lt (mSetZeroReg rOrd) (mSetCurPtr rOrd)) x₁ := by
        simp [Cond.Holds, mSetZeroReg_eq, mSetCurPtr_eq, hx₁5, hx₁8]
      exact ⟨x₁, (ExecWithin.loop_iter hcond hx₁ (ExecWithin.loop_exit hExit)).mono
          (by stride_omega),
        hext₁, by stride_omega,
        Or.inl ⟨hx₁10, k₀, v₀, h, l, r, stack, hz, Nat.le_add_left _ _, hV, heq, hx₁rep, hx₁stk⟩⟩
termination_by t => t.cachedHeight
decreasing_by
  cases hdir : (!ltE.eval OI (.cons key (.cons k₀ .nil))) <;>
    simp only [hdir, Bool.false_eq_true, ↓reduceIte, AVLTree.cachedHeight] at hchBd ⊢ <;> omega

end Phase1

/-! ## 4. Phase 2 Base-Node Updates and Phase 3 Zipper Rebalancing -/

section Phase23

variable {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O} {w rOrd cap : ℕ}
  {BRep : BaseRepr S w} {k v : Ty B} {eqE ltE : Expr O [k, k] .bool}

private theorem mSetPhase2_found (key : k.denote S) (val : v.denote S)
    {k₀ : k.denote S} {v₀ : v.denote S} {h₀ : ℕ} {l₀ r₀ : MapAVL (k.denote S) (v.denote S)}
    {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))} (x : Data (42 + rOrd))
    (hpos : 1 ≤ x.regs 0) (hone : x.regs 6 = 1) (h10 : x.regs 10 = 1)
    (hSpace : Fits w (x.regs 0 + 6))
    (hkeyRep : ValRep BRep (x.regs 0) x.mem k key (x.regs 3))
    (hvalRep : ValRep BRep (x.regs 0) x.mem v val (x.regs 4))
    (hrep₀ : MapRepAt BRep k v (x.regs 0) x.mem (.node (k₀, v₀) h₀ l₀ r₀) (x.regs 11))
    (hstk : StackRepAt BRep k v (x.regs 0) x.mem stack (.node (k₀, v₀) h₀ l₀ r₀) (x.regs 9)) :
    ∃ y, ExecWithin w (mSetPhase2Code cap rOrd) x y 26 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧ y.regs 0 ≤ x.regs 0 + 6 ∧
      MapRepAt BRep k v (y.regs 0) y.mem (.node (key, val) h₀ l₀ r₀) (y.regs 1) ∧
      StackRepAt BRep k v (y.regs 0) y.mem stack (.node (k₀, v₀) h₀ l₀ r₀) (y.regs 9) := by
  match hrep₀ with
  | .node (lPtr := lPtr) (rPtr := rPtr) _ hbd _ _ hfitSz hh hcell _ _ hlRep hrRep =>
    apply WP.exists_execWithin
    dsimp only [mSetPhase2Code]
    have hfit1 : Fits w (x.regs 11 + 1) := by fits
    have hfit2 : Fits w (x.regs 11 + 1 + 1) := by fits
    wram_exec [h10, hone, hfit1, hfit2, mSetFound_eq, mSetOneReg_eq, mSetFoundNode_eq, mSetTmpR_eq]
    have hreal := block6_slice4 (off := 2) (by decide) hcell
    wram_call (loadBlock_execWithin (mSetTmpR rOrd)
      ![mSetTmpL rOrd, mSetTmpR rOrd, mSetTmpH rOrd, mSetTmpSz rOrd] _ _
      (by set_simp using hone) (by set_simp using (by fits : Fits w (x.regs 11 + 2 + 3)))
      (by set_simp using hreal)) with x₃ ⟨hx₃m, hx₃f, hx₃r⟩
    have hx₃low : ∀ j : Fin (42 + rOrd), j.val ≤ 11 → j ≠ 7 → x₃.regs j = x.regs j := fun j hj j7 =>
      (hx₃r j (by rwa [mSetCur_eq]) (fun i => by fin_cases i <;> dsimp <;> fin_set)).trans
        (by wram_simp [show j ≠ mSetTmpR rOrd by fin_set])
    have hx₃0 := hx₃low 0 (by fin_set) (by fin_set)
    wram_call (allocNode_execWithin (mSetTmpL rOrd) (mSetTmpR rOrd) (mSetTmpH rOrd)
      (mSetTmpSz rOrd) x₃ (hx₃0.symm ▸ hpos) ((hx₃low 6 (by fin_set) (by fin_set)).trans hone)
      (hx₃0.symm ▸ hSpace) hfitSz (by simpa [hh] using hx₃f 2) (by simpa using hx₃f 3)
      (hx₃0.symm ▸ hx₃m.symm ▸ (hx₃low 3 (by fin_set) (by fin_set)).symm ▸ hkeyRep)
      (hx₃0.symm ▸ hx₃m.symm ▸ (hx₃low 4 (by fin_set) (by fin_set)).symm ▸ hvalRep)
      (hx₃0.symm ▸ hx₃m.symm ▸ (by simpa using hx₃f 0 : x₃.regs _ = lPtr) ▸ hlRep)
      (hx₃0.symm ▸ hx₃m.symm ▸ (by simpa using hx₃f 1 : x₃.regs _ = rPtr) ▸ hrRep))
      with y ⟨hy0, hext, hyRep, hyr⟩
    rw [hx₃0] at hy0 hext
    rw [← hh] at hyRep
    have hext' : PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem := hx₃m ▸ hext
    exact ⟨by omega, hext', by omega, hyRep,
      hstk.frame_eq hext' ((hyr 9 (by fin_set) (by fin_set) (by fin_set)).trans
        (hx₃low 9 (by fin_set) (by fin_set)))⟩

private theorem mSetPhase2_notFound (hord : LawfulMapOrd OI eqE ltE)
    (key : k.denote S) (val : v.denote S)
    {stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {origRoot : MapAVL (k.denote S) (v.denote S)} (x : Data (42 + rOrd))
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 5 = 0) (hone : x.regs 6 = 1) (h10 : x.regs 10 = 0)
    (hSpace : Fits w (x.regs 0 + 6)) (hfitCap : Fits w cap) (hcap : origRoot.numNodes ≤ cap)
    (hz : MapAVL.ZipperValid OI ltE key stack .nil origRoot)
    (hkeyRep : ValRep BRep (x.regs 0) x.mem k key (x.regs 3))
    (hvalRep : ValRep BRep (x.regs 0) x.mem v val (x.regs 4))
    (htRep : MapRepAt BRep k v (x.regs 0) x.mem origRoot (x.regs 2))
    (hstk : StackRepAt BRep k v (x.regs 0) x.mem stack .nil (x.regs 9)) :
    ∃ y, ExecWithin w (mSetPhase2Code cap rOrd) x y 26 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧ y.regs 0 ≤ x.regs 0 + 6 ∧
      ((origRoot.numNodes < cap ∧
        MapRepAt BRep k v (y.regs 0) y.mem (.node (key, val) 1 .nil .nil) (y.regs 1) ∧
        StackRepAt BRep k v (y.regs 0) y.mem stack .nil (y.regs 9)) ∨
       (origRoot.numNodes = cap ∧ y.regs 9 = 0 ∧ y.regs 1 = x.regs 2 ∧
        origRoot.get OI eqE ltE key = none)) := by
  apply WP.exists_execWithin
  dsimp only [mSetPhase2Code]
  wram_exec [h10, hone, mSetFound_eq, mSetOneReg_eq]
  wram_call (MapTreeRep.size_execWithin (hp := x.regs 0)
    (Rk := ValRep BRep (x.regs 0) x.mem k) (Rv := ValRep BRep (x.regs 0) x.mem v)
    (mSetTmpSz rOrd) (mSetRootReg rOrd) (mSetCur rOrd) (mSetZeroReg rOrd) x (by fin_set)
    (mSetZeroReg_eq rOrd ▸ hzero) (by fits) ⟨origRoot, mSetRootReg_eq rOrd ▸ htRep, rfl, rfl⟩)
    with x₁ ⟨hx₁sz, hx₁m, hx₁r⟩
  rw [← MapAVL.numNodes_eq_length_toList origRoot, mSetTmpSz_eq] at hx₁sz
  have hx₁0 := hx₁r 0 (by fin_set) (by fin_set)
  have hx₁5 := (hx₁r 5 (by fin_set) (by fin_set)).trans hzero
  have hx₁6 := (hx₁r 6 (by fin_set) (by fin_set)).trans hone
  wram_exec [hfitCap, hx₁sz, hx₁5, hx₁6, mSetTmpH_eq, mSetTmpSz_eq, mSetOneReg_eq, mSetZeroReg_eq]
  · set x₂ := ((x₁.set (mSetTmpH rOrd) cap).set (mSetTmpH rOrd) 1).set (mSetTmpSz rOrd) 1
    have hx₂low : ∀ j : Fin (42 + rOrd), j.val ≤ 9 → j ≠ 7 → x₂.regs j = x.regs j := fun j hj j7 =>
      (by wram_simp [x₂, show j ≠ mSetTmpSz rOrd by fin_set,
        show j ≠ mSetTmpH rOrd by fin_set] : x₂.regs j = x₁.regs j).trans
        (hx₁r j (by fin_set) (by rwa [mSetCur_eq]))
    have hx₂0 := hx₂low 0 (by fin_set) (by fin_set)
    have hx₂m : x₂.mem = x.mem := hx₁m
    wram_call (allocNode_execWithin (BRep := BRep) (kVal := key) (vVal := val) (l := .nil)
      (rT := .nil) (mSetZeroReg rOrd) (mSetZeroReg rOrd) (mSetTmpH rOrd) (mSetTmpSz rOrd) x₂
      (hx₂0.symm ▸ hpos) ((hx₂low 6 (by fin_set) (by fin_set)).trans hone) (hx₂0.symm ▸ hSpace)
      (by change Fits w 1
          fits)
      (by set_simp [x₂] using rfl) (by set_simp [x₂] using rfl)
      (hx₂0.symm ▸ hx₂m.symm ▸ (hx₂low 3 (by fin_set) (by fin_set)).symm ▸ hkeyRep)
      (hx₂0.symm ▸ hx₂m.symm ▸ (hx₂low 4 (by fin_set) (by fin_set)).symm ▸ hvalRep)
      (mSetZeroReg_eq rOrd ▸ ((hx₂low 5 (by fin_set) (by fin_set)).trans hzero).symm ▸ .nil)
      (mSetZeroReg_eq rOrd ▸ ((hx₂low 5 (by fin_set) (by fin_set)).trans hzero).symm ▸ .nil))
      with y ⟨hy0, hext, hyRep, hyr⟩
    have hext' : PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem := hx₂0 ▸ hx₂m ▸ hext
    exact ⟨by omega, hext', by rw [hy0, hx₂0],
      Or.inl ⟨hc, hyRep, hstk.frame_eq hext'
        ((hyr 9 (by fin_set) (by fin_set) (by fin_set)).trans
          (hx₂low 9 (by fin_set) (by fin_set)))⟩⟩
  · refine ⟨by set_simp [hx₁0, hx₁m] using PrefixFrame.refl le_rfl,
      by set_simp [hx₁0] using Nat.le_add_right (x.regs 0) 6,
      Or.inr ⟨by omega, by set_simp, by set_simp using hx₁r 2 (by fin_set) (by fin_set),
        zipper_origRoot_get_eq_none hord hz rfl⟩⟩

private theorem mSetPhase3_pop {f : MapAVL.ZipperFrame (k.denote S) (v.denote S)}
    {rest : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {hole acc : MapAVL (k.denote S) (v.denote S)} (x : Data (42 + rOrd))
    (hzero : x.regs 5 = 0) (hone : x.regs 6 = 1) (hfit0 : Fits w (x.regs 0))
    (hstk : StackRepAt BRep k v (x.regs 0) x.mem (f :: rest) hole (x.regs 9))
    (hacc : MapRepAt BRep k v (x.regs 0) x.mem acc (x.regs 1)) :
    let fBal := mSetBalMap rOrd
    ∃ x₅, ExecWithin w (mSetPhase3PopCode rOrd) x x₅ 21 ∧ x₅.mem = x.mem ∧
      x₅.regs (fBal 0) = x.regs 0 ∧ x₅.regs (fBal 2) = 0 ∧ x₅.regs (fBal 3) = 1 ∧
      ValRep BRep (x.regs 0) x₅.mem k f.key (x₅.regs (fBal 4)) ∧
      ValRep BRep (x.regs 0) x₅.mem v f.val (x₅.regs (fBal 5)) ∧
      MapRepAt BRep k v (x.regs 0) x₅.mem (if f.right then f.sibling else acc) (x₅.regs (fBal 6)) ∧
      MapRepAt BRep k v (x.regs 0) x₅.mem (if f.right then acc else f.sibling) (x₅.regs (fBal 7)) ∧
      StackRepAt BRep k v (x.regs 0) x₅.mem rest
        (AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling) (x₅.regs 9) := by
  match hstk with
  | .cons (parentPtr := parentPtr) (tailPtr := tailPtr) _ hbd _ hcell hpar hrest =>
    apply WP.exists_execWithin
    dsimp only [mSetPhase3PopCode]
    wram_call (loadBlock_execWithin (mSetStack rOrd)
      ![mSetTmpL rOrd, mSetDir rOrd, mSetTmpR rOrd]
      ![parentPtr, if f.right then 1 else 0, tailPtr] x
      hone (mSetStack_eq rOrd ▸ (by fits)) (mSetStack_eq rOrd ▸ hcell))
      with x₁ ⟨hx₁m, hx₁f, hx₁r⟩
    wram_exec
    obtain ⟨n, hn⟩ : ∃ n, AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling =
        .node (f.key, f.val) n (if f.right then f.sibling else hole)
          (if f.right then hole else f.sibling) := by cases f.right <;> exact ⟨_, rfl⟩
    rw [hn] at hpar
    match hpar with
    | .node (kW := kW) (vW := vW) (lPtr := lPtr) (rPtr := rPtr)
        _ hparBd _ _ _ _ hparCell hk hv hl hr =>
      have h10 : x₁.regs 14 = parentPtr := by simpa [mSetTmpL_eq] using hx₁f 0
      have hreal₄ := block6_slice4 (off := 0) (by decide) hparCell
      rw [Nat.add_zero, ← hx₁m, ← h10] at hreal₄
      wram_call (loadBlock_execWithin (mSetTmpL rOrd)
        ![mSetBalMap rOrd 4, mSetBalMap rOrd 5, mSetBalMap rOrd 6, mSetBalMap rOrd 7] _
        (x₁.set (mSetStack rOrd) (x₁.regs (mSetTmpR rOrd)))
        (by set_simp using (hx₁r 6 (by fin_set)
          (fun i => by fin_cases i <;> dsimp <;> fin_set)).trans hone)
        (by
          set_simp [h10]
          fits)
        (by rw [Data.set_regs, Function.update_of_ne (by fin_set), mSetTmpL_eq]
            exact hreal₄)) with x₃ ⟨hx₃m, hx₃f, hx₃r⟩
      have hx₃fr : ∀ j : Fin (42 + rOrd), j.val < 18 → j ≠ 7 →
          x₃.regs j = (x₁.set (mSetStack rOrd) (x₁.regs (mSetTmpR rOrd))).regs j := fun j hj j7 =>
        hx₃r j (by rwa [mSetCur_eq]) (fun i => by fin_cases i <;> exact fin_lt_18_ne_bal hj _)
      have hx₃low : ∀ j : Fin (42 + rOrd), j.val ≤ 6 → x₃.regs j = x.regs j := fun j hj =>
        (hx₃fr j (by omega) (by fin_set)).trans
          (by rw [Data.set_regs, Function.update_of_ne (by fin_set)]
              exact hx₁r j (by fin_set) (fun i => by fin_cases i <;> dsimp <;> fin_set))
      have hx₃9 : x₃.regs 9 = tailPtr := (hx₃fr 9 (by fin_set) (by fin_set)).trans
        (by set_simp using (by simpa [mSetTmpR_eq] using hx₁f 2 : x₁.regs 15 = tailPtr))
      have hx₃13 := (hx₃fr 13 (by fin_set) (by fin_set)).trans
        (by set_simp using (by simpa [mSetDir_eq] using hx₁f 1 : x₁.regs 13 = _))
      have hf0 : x₃.regs (mSetBalMap rOrd 4) = kW := by simpa using hx₃f 0
      have hf1 : x₃.regs (mSetBalMap rOrd 5) = vW := by simpa using hx₃f 1
      have hf2 : x₃.regs (mSetBalMap rOrd 6) = lPtr := by simpa using hx₃f 2
      have hf3 : x₃.regs (mSetBalMap rOrd 7) = rPtr := by simpa using hx₃f 3
      cases hdir : f.right <;>
        simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hx₃13 hl hr hrest ⊢ <;>
        (wram_exec [hx₃13, (hx₃low 5 (by fin_set)).trans hzero,
          (hx₃low 6 (by fin_set)).trans hone, hx₃low 0 (by fin_set), hx₃low 1 (by fin_set),
          mSetDir_eq, mSetZeroReg_eq, mSetOneReg_eq, mSetHpReg_eq, mSetResReg_eq]
         exact ⟨hx₃m.trans hx₁m, by set_simp, by set_simp, by set_simp,
           by set_simp [hx₃m, hx₁m, hf0] using hk,
           by set_simp [hx₃m, hx₁m, hf1] using hv,
           by
             set_simp [hx₃m, hx₁m, hf2]
             first | exact hacc | exact hl,
           by
             set_simp [hx₃m, hx₁m, hf3]
             first | exact hr | exact hacc,
           by set_simp [hx₃m, hx₁m, hx₃9] using hrest⟩)

private theorem mSetPhase3_step {f : MapAVL.ZipperFrame (k.denote S) (v.denote S)}
    {rest : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {hole acc : MapAVL (k.denote S) (v.denote S)} (x : Data (42 + rOrd))
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 5 = 0) (hone : x.regs 6 = 1)
    (hSpace : Fits w (x.regs 0 + 18))
    (hfitSz : Fits w ((if f.right then f.sibling else acc).numNodes + 1 +
      (if f.right then acc else f.sibling).numNodes))
    (hstk : StackRepAt BRep k v (x.regs 0) x.mem (f :: rest) hole (x.regs 9))
    (hacc : MapRepAt BRep k v (x.regs 0) x.mem acc (x.regs 1)) :
    ∃ y, ExecWithin w (mSetPhase3Body rOrd) x y 191 ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧ y.regs 0 ≤ x.regs 0 + 18 ∧
      MapRepAt BRep k v (y.regs 0) y.mem
        (AVLTree.balanceAt f.right (f.key, f.val) acc f.sibling) (y.regs 1) ∧
      StackRepAt BRep k v (y.regs 0) y.mem rest
        (AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling) (y.regs 9) := by
  apply WP.exists_execWithin
  dsimp only [mSetPhase3Body]
  wram_call (mSetPhase3_pop x hzero hone (by fits) hstk hacc) with
    x₅ ⟨hx₅m, hb0, hb2, hb3, hbk, hbv, hbl, hbr, hrest₅⟩
  wram_call (balanceCode_execWithin (BRep := BRep) (k := k) (v := v)
      (x₅.comap (mSetBalMap rOrd))
      (by rwa [Data.comap_regs, hb0]) (by rwa [Data.comap_regs]) (by rwa [Data.comap_regs])
      (by rwa [Data.comap_regs, hb0]) hfitSz
      (by rwa [Data.comap_regs, hb0, Data.comap_mem])
      (by rwa [Data.comap_regs, hb0, Data.comap_mem])
      (by rwa [Data.comap_regs, hb0, Data.comap_mem])
      (by rwa [Data.comap_regs, hb0, Data.comap_mem]))
    renamed (mSetBalMap_inj rOrd) with b ⟨⟨hbsp, hbext, hbrep⟩, hbframe⟩
  rw [hb0] at hbsp hbext
  wram_exec
  have hextFin : PrefixFrame (x.regs 0) (x.regs 0) (b.regs (mSetBalMap rOrd 0)) x.mem b.mem := by
    simpa only [hx₅m] using hbext
  have hbalAt : AVLTree.balanceAt f.right (f.key, f.val) acc f.sibling =
      AVLTree.balance (f.key, f.val) (if f.right then f.sibling else acc)
        (if f.right then acc else f.sibling) := by cases f.right <;> rfl
  refine ⟨by set_simp using hextFin, by set_simp using hbsp,
    by set_simp [hbalAt] using hbrep, ?_⟩
  set_simp
  rw [hbframe 9 fun a => (fin_lt_18_ne_bal (by fin_set) a).symm]
  exact (hx₅m ▸ hrest₅).frame_eq hextFin rfl

private theorem mSetPhase3_loop {key : k.denote S} {δ : ℕ}
    {origRoot : MapAVL (k.denote S) (v.denote S)} :
    ∀ (stack : List (MapAVL.ZipperFrame (k.denote S) (v.denote S)))
      {hole acc : MapAVL (k.denote S) (v.denote S)} (x : Data (42 + rOrd)),
      1 ≤ x.regs 0 → x.regs 5 = 0 → x.regs 6 = 1 →
      origRoot.numNodes + δ ≤ cap → Fits w cap → Fits w (x.regs 0 + stack.length * 18) →
      acc.numNodes = hole.numNodes + δ → MapAVL.ZipperValid OI ltE key stack hole origRoot →
      StackRepAt BRep k v (x.regs 0) x.mem stack hole (x.regs 9) →
      MapRepAt BRep k v (x.regs 0) x.mem acc (x.regs 1) →
      ∃ y, ExecWithin w (.loop (.lt (mSetZeroReg rOrd) (mSetStack rOrd)) (mSetPhase3Body rOrd))
          x y (stack.length * 193 + 2) ∧
        PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
        y.regs 0 ≤ x.regs 0 + stack.length * 18 ∧
        MapRepAt BRep k v (y.regs 0) y.mem (MapAVL.rebuildBalance stack acc) (y.regs 1)
  | [], _, _, x, _, hzero, _, _, _, _, _, _, hstk, hacc => by
    have hcond : ¬Cond.Holds (.lt (mSetZeroReg rOrd) (mSetStack rOrd)) x := by
      simp [Cond.Holds, mSetZeroReg_eq, mSetStack_eq, hzero, hstk.nil_ptr]
    exact ⟨x, ExecWithin.loop_exit hcond, PrefixFrame.refl le_rfl, by omega, hacc⟩
  | f :: rest, hole, acc, x, hpos, hzero, hone, hcapδ, hfitCap, hSpace, hsz, hz, hstk, hacc => by
    obtain ⟨_, _, hz'⟩ := hz
    have h9pos : 1 ≤ x.regs 9 := match hstk with | .cons h1 .. => h1
    have hcond : Cond.Holds (.lt (mSetZeroReg rOrd) (mSetStack rOrd)) x := by
      simp only [Cond.Holds, mSetZeroReg_eq, mSetStack_eq, hzero]; omega
    have hpSize := zipper_hole_numNodes_le hz'
    have hfitSz : Fits w ((if f.right then f.sibling else acc).numNodes + 1 +
        (if f.right then acc else f.sibling).numNodes) := by
      rw [AVLTree.numNodes_mkNodeAt] at hpSize
      cases f.right <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fits
    obtain ⟨x₁, hx₁, hext₁, hx₁sp, hx₁rep, hx₁stk⟩ := mSetPhase3_step x hpos hzero hone
      (by simp only [List.length_cons] at hSpace; fits) hfitSz hstk hacc
    have hsz' : (AVLTree.balanceAt f.right (f.key, f.val) acc f.sibling).numNodes =
        (AVLTree.mkNodeAt f.right (f.key, f.val) hole f.sibling).numNodes + δ := by
      rw [AVLTree.numNodes_balanceAt, AVLTree.numNodes_mkNodeAt, hsz]; omega
    obtain ⟨y, hy, hext₂, hsp₂, hyrep⟩ := mSetPhase3_loop (origRoot := origRoot) rest x₁
      (hext₁.le.trans' hpos)
      ((hx₁.regs_eq (mSetPhase3_preserves rOrd (by fin_set))).trans hzero)
      ((hx₁.regs_eq (mSetPhase3_preserves rOrd (by fin_set))).trans hone) hcapδ hfitCap
      (by simp only [List.length_cons] at hSpace; fits) hsz' hz' hx₁stk hx₁rep
    exact ⟨y, (ExecWithin.loop_iter hcond hx₁ hy).mono (by rw [List.length_cons]; omega),
      hext₁.trans_frontier hext₂, by rw [List.length_cons]; omega, hyrep⟩

end Phase23

/-! ## 5. Top-Level `mSetCode` Execution Certificate (`mSet_execWithin`) -/

section TopLevel

variable {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O} {w rOrd cap W : ℕ}
  {BRep : BaseRepr S w} {k v : Ty B} {eqE ltE : Expr O [k, k] .bool}

private abbrev MSetFinishPost {B : Type} {S : SortInterp B} {O : OpSig B} (OI : OpsInterp S O)
    {w rOrd : ℕ} (cap W : ℕ) (BRep : BaseRepr S w) {k v : Ty B}
    (eqE ltE : Expr O [k, k] .bool) (key : k.denote S) (val : v.denote S)
    (t : MapAVL (k.denote S) (v.denote S)) (x₂ : Data (42 + rOrd))
    (hInit boundT boundSp : ℕ) : Prop :=
  ∃ (y : Data (42 + rOrd)) (t' : MapAVL (k.denote S) (v.denote S)),
    ExecWithin w (Code.seq (mSetPhase2Code cap rOrd)
      (.loop (.lt (mSetZeroReg rOrd) (mSetStack rOrd)) (mSetPhase3Body rOrd))) x₂ y boundT ∧
    PrefixFrame (x₂.regs 0) (x₂.regs 0) (y.regs 0) x₂.mem y.mem ∧
    y.regs 0 ≤ hInit + boundSp ∧
    MapAVL.Valid OI ltE t' ∧ t'.numNodes ≤ cap ∧ (∀ p ∈ t'.toList, k.Fits S W p.1) ∧
    MapEquiv OI eqE t'.toList (mSetVal OI cap eqE t.toList key val) ∧
    MapRepAt BRep k v (y.regs 0) y.mem t' (y.regs 1)

private theorem mSet_budget_le (cap eqCost ltCost h s a b c : ℕ)
    (hh : h ≤ 2 * RAM.bitLength cap) (hs : s ≤ 2 * RAM.bitLength cap) :
    h * (eqCost + ltCost + a) + b + s * c ≤
      (2 * RAM.bitLength cap) * (eqCost + ltCost + a + c) + b := by
  rw [Nat.mul_add (2 * RAM.bitLength cap)]
  stride_omega

private theorem mSet_rebuild_and_loop (hord : LawfulMapOrd OI eqE ltE)
    (key : k.denote S) (val : v.denote S)
    {stack' : List (MapAVL.ZipperFrame (k.denote S) (v.denote S))}
    {hole newHole t : MapAVL (k.denote S) (v.denote S)} (ht : MapAVL.Valid OI ltE t)
    (x₂ x₃ : Data (42 + rOrd)) (hx₂0 : 1 ≤ x₂.regs 0) (hx₂5 : x₂.regs 5 = 0)
    (hx₂6 : x₂.regs 6 = 1) (hx₃ : ExecWithin w (mSetPhase2Code cap rOrd) x₂ x₃ 26)
    (hext₃ : PrefixFrame (x₂.regs 0) (x₂.regs 0) (x₃.regs 0) x₂.mem x₃.mem)
    (hx₃sp : x₃.regs 0 ≤ x₂.regs 0 + 6)
    (hfitCap : Fits w cap) (hkFits : k.Fits S W key) (hkeys : ∀ p ∈ t.toList, k.Fits S W p.1)
    (hSpace : Fits w (x₂.regs 0 + 6 + stack'.length * 18))
    (hz' : MapAVL.ZipperValid OI ltE key stack' hole t)
    (hnewV : MapAVL.Valid OI ltE newHole) {δ : ℕ} (hsz : newHole.numNodes = hole.numNodes + δ)
    (hhLo : hole.cachedHeight ≤ newHole.cachedHeight)
    (hhHi : newHole.cachedHeight ≤ hole.cachedHeight + 1)
    (hkeyFitNew : ∀ p ∈ newHole.toList, p.1 = key ∨ ∃ q ∈ hole.toList, p.1 = q.1)
    (hget : ∀ z, newHole.get OI eqE ltE z =
      if eqE.eval OI (.cons z (.cons key .nil)) then some val else hole.get OI eqE ltE z)
    (hroom : (mapLookup OI eqE t.toList key).isSome ∨ t.numNodes < cap) (hδ : t.numNodes + δ ≤ cap)
    (hnewRep : MapRepAt BRep k v (x₃.regs 0) x₃.mem newHole (x₃.regs 1))
    (hstk₃ : StackRepAt BRep k v (x₃.regs 0) x₃.mem stack' hole (x₃.regs 9)) :
    MSetFinishPost OI cap W BRep eqE ltE key val t x₂ (x₂.regs 0)
      (stack'.length * 193 + 28) (6 + stack'.length * 18) := by
  set t' := MapAVL.rebuildBalance stack' newHole
  obtain ⟨ht'V, ht'Sz, ht'Eq⟩ := MapAVL.rebuildBalance_spec hord key val hz' ht.1 (by omega) hnewV
    hsz hhLo hhHi hget hroom
  have ht'Keys : ∀ p ∈ t'.toList, k.Fits S W p.1 := fun p hp => by
    rcases zipper_rebuildBalance_keys_mem hz' hkeyFitNew p hp with hp1 | ⟨q, hq, hpq⟩
    · exact hp1 ▸ hkFits
    · exact hpq ▸ hkeys q hq
  obtain ⟨y, hy, hext₄, hysp, hyrep⟩ := mSetPhase3_loop (origRoot := t) (δ := δ)
    stack' x₃ (hext₃.le.trans' hx₂0)
    ((hx₃.regs_eq (mSetPhase2_preserves cap rOrd (by fin_set))).trans hx₂5)
    ((hx₃.regs_eq (mSetPhase2_preserves cap rOrd (by fin_set))).trans hx₂6)
    hδ hfitCap (by fits) hsz hz' hstk₃ hnewRep
  exact ⟨y, t', (hx₃.seq hy).mono (by omega), hext₃.trans_frontier hext₄, by omega,
    ht'V, by dsimp only [t']; omega, ht'Keys, ht'Eq, hyrep⟩

private theorem mSet_finish_mono (R : OrdRealization OI BRep eqE ltE rOrd)
    {key : k.denote S} {val : v.denote S} {t : MapAVL (k.denote S) (v.denote S)}
    {x₂ : Data (42 + rOrd)} {h0 s : ℕ} (hhBd : t.cachedHeight ≤ 2 * RAM.bitLength cap)
    (hs : s ≤ t.cachedHeight)
    (hx₂sp : x₂.regs 0 ≤ h0 + t.cachedHeight * (R.eqSpace + R.ltSpace + 3))
    (h : MSetFinishPost OI cap W BRep eqE ltE key val t x₂ (x₂.regs 0) (s * 193 + 28)
      (6 + s * 18)) :
    MSetFinishPost OI cap W BRep eqE ltE key val t x₂ h0 (t.cachedHeight * 193 + 28)
      (mSetSpaceBudget cap R.eqSpace R.ltSpace) := by
  obtain ⟨y, t', hy, hext, hysp, ht'V, ht'Cap, ht'Keys, ht'Eq, hyrep⟩ := h
  have hspB := mSet_budget_le cap R.eqSpace R.ltSpace t.cachedHeight s 3 6 18 hhBd (hs.trans hhBd)
  have h318 : R.eqSpace + R.ltSpace + 3 + 18 = R.eqSpace + R.ltSpace + 21 := by omega
  simp only [mSetSpaceBudget] at hspB ⊢
  rw [h318] at hspB
  exact ⟨y, t', hy.mono (by stride_omega), hext, by omega, ht'V, ht'Cap, ht'Keys, ht'Eq, hyrep⟩

private theorem mSet_finish (R : OrdRealization OI BRep eqE ltE rOrd)
    (hord : LawfulMapOrd OI eqE ltE) (key : k.denote S) (val : v.denote S)
    {t : MapAVL (k.denote S) (v.denote S)} (ht : MapAVL.Valid OI ltE t) (hcap : t.numNodes ≤ cap)
    {h0 : ℕ} (x₂ : Data (42 + rOrd)) (hx₂0 : 1 ≤ x₂.regs 0) (hx₂5 : x₂.regs 5 = 0)
    (hx₂6 : x₂.regs 6 = 1) (hfitCap : Fits w cap) (hkFits : k.Fits S W key)
    (hkeys : ∀ p ∈ t.toList, k.Fits S W p.1)
    (hhBd : t.cachedHeight ≤ 2 * RAM.bitLength cap)
    (hx₂sp : x₂.regs 0 ≤ h0 + t.cachedHeight * (R.eqSpace + R.ltSpace + 3))
    (hSpace : Fits w (h0 + mSetSpaceBudget cap R.eqSpace R.ltSpace))
    (hkeyRep : ValRep BRep (x₂.regs 0) x₂.mem k key (x₂.regs 3))
    (hvalRep : ValRep BRep (x₂.regs 0) x₂.mem v val (x₂.regs 4))
    (htRep : MapRepAt BRep k v (x₂.regs 0) x₂.mem t (x₂.regs 2))
    (hp1 : (x₂.regs 10 = 1 ∧ ∃ k₀ v₀ h₀ l₀ r₀ stack',
        MapAVL.ZipperValid OI ltE key stack' (.node (k₀, v₀) h₀ l₀ r₀) t ∧
        stack'.length ≤ t.cachedHeight ∧
        MapAVL.Valid OI ltE (.node (k₀, v₀) h₀ l₀ r₀) ∧
        eqE.eval OI (.cons k₀ (.cons key .nil)) = true ∧
        MapRepAt BRep k v (x₂.regs 0) x₂.mem (.node (k₀, v₀) h₀ l₀ r₀) (x₂.regs 11) ∧
        StackRepAt BRep k v (x₂.regs 0) x₂.mem stack' (.node (k₀, v₀) h₀ l₀ r₀) (x₂.regs 9)) ∨
      (x₂.regs 10 = 0 ∧ ∃ stack', MapAVL.ZipperValid OI ltE key stack' .nil t ∧
        stack'.length ≤ t.cachedHeight ∧
        StackRepAt BRep k v (x₂.regs 0) x₂.mem stack' .nil (x₂.regs 9))) :
    MSetFinishPost OI cap W BRep eqE ltE key val t x₂ h0 (t.cachedHeight * 193 + 28)
      (mSetSpaceBudget cap R.eqSpace R.ltSpace) := by
  have mkSt : ∀ {s : ℕ}, s ≤ t.cachedHeight → Fits w (x₂.regs 0 + 6 + s * 18) := fun {s} hs =>
    hSpace.of_le (by
      have := mSet_budget_le cap R.eqSpace R.ltSpace t.cachedHeight s 3 6 18 hhBd (hs.trans hhBd)
      simp only [mSetSpaceBudget, show R.eqSpace + R.ltSpace + 3 + 18 =
        R.eqSpace + R.ltSpace + 21 by omega] at this ⊢
      omega)
  rcases hp1 with ⟨h10, k₀, v₀, h₀, l₀, r₀, stack', hz', hlen, hv₀, heq', hrep₀, hstk₀⟩ |
      ⟨h10, stack', hz', hlen, hstk₀⟩
  · have hSt := mkSt hlen
    obtain ⟨x₃, hx₃, hext₃, hx₃sp, hnewRep, hstk₃⟩ :=
      mSetPhase2_found key val x₂ hx₂0 hx₂6 h10 (by fits) hkeyRep hvalRep hrep₀ hstk₀
    obtain ⟨hnewV, hget'⟩ := valid_replace_root_key hord val v₀ hv₀ heq'
    refine mSet_finish_mono R hhBd hlen hx₂sp
      (mSet_rebuild_and_loop hord key val ht x₂ x₃ hx₂0 hx₂5 hx₂6 hx₃ hext₃ hx₃sp hfitCap hkFits
        hkeys hSt hz' hnewV (δ := 0) (by simp [AVLTree.numNodes_node]) le_rfl
        (by simp [AVLTree.cachedHeight_node]) (fun q hq => by
          simp only [MapAVL.toList_node, List.mem_append, List.mem_cons] at hq
          rcases hq with hq | rfl | hq
          · exact Or.inr ⟨q, by simp [hq], rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨q, by simp [hq], rfl⟩)
        hget' (Or.inl ((isSome_mapLookup OI eqE t.toList key).2
          ⟨(k₀, v₀), zipper_hole_subset hz' _ (by simp), heq'⟩)) (by omega) hnewRep hstk₃)
  · have hSt := mkSt hlen
    obtain ⟨x₃, hx₃, hext₃, hx₃sp, hres2⟩ := mSetPhase2_notFound hord key val x₂ hx₂0 hx₂5 hx₂6 h10
      (by fits) hfitCap hcap hz' hkeyRep hvalRep htRep hstk₀
    refine mSet_finish_mono R hhBd hlen hx₂sp ?_
    rcases hres2 with ⟨hroom, hnewRep, hstk₃⟩ | ⟨hfull, hy9, hy1, hnone⟩
    · have hnewV : MapAVL.Valid OI ltE (.node (key, val) 1 .nil .nil) :=
        ⟨⟨trivial, trivial, fun _ h => by simp at h, fun _ h => by simp at h⟩,
          ⟨rfl, trivial, trivial⟩, ⟨by simp, by simp, trivial, trivial⟩⟩
      exact mSet_rebuild_and_loop hord key val ht x₂ x₃ hx₂0 hx₂5 hx₂6 hx₃ hext₃ hx₃sp hfitCap
        hkFits hkeys hSt hz' hnewV (δ := 1) rfl (by simp) (by simp)
        (fun q hq => by simp only [MapAVL.toList_node, MapAVL.toList_nil, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; exact Or.inl rfl)
        (fun z => by simp only [MapAVL.get]; rw [hord.eq_symm z key]; split <;> simp)
        (Or.inr hroom) (by omega) hnewRep hstk₃
    · have hdone : ¬Cond.Holds (.lt (mSetZeroReg rOrd) (mSetStack rOrd)) x₃ := by
        simp [Cond.Holds, mSetZeroReg_eq, mSetStack_eq,
          (hx₃.regs_eq (mSetPhase2_preserves cap rOrd (by fin_set))).trans hx₂5, hy9]
      have heqv : MapEquiv OI eqE t.toList (mSetVal OI cap eqE t.toList key val) := fun z => by
        rw [mapLookup_mSetVal hord.toLawfulMapEq (t.numNodes_eq_length_toList ▸ hcap)]
        have hl0 := (MapAVL.Ordered.get_eq_mapLookup hord key ht.1).symm.trans hnone
        by_cases hzk : eqE.eval OI (.cons z (.cons key .nil)) = true
        · simp only [hzk, ↓reduceIte, hl0, Option.isSome_none, Bool.false_eq_true,
            ← t.numNodes_eq_length_toList, hfull, lt_self_iff_false, or_self]
          exact (mapLookup_congr hord.toLawfulMapEq hzk t.toList).trans hl0
        · simp [hzk]
      exact ⟨x₃, t, (hx₃.seq (ExecWithin.loop_exit hdone)).mono (by omega), hext₃, by omega,
        ht, hcap, hkeys, heqv, MapAVL.Rep.frame_eq hext₃ hy1 htRep⟩

/-- Execute `mSetCode cap R.toOrdCode` within `mSetTimeBudget cap R.eqTime R.ltTime` instructions
and `mSetSpaceBudget cap R.eqSpace R.ltSpace` arena words, producing a `Valid` `MapAVL` `t'` within
capacity `cap` whose in-order list satisfies `MapEquiv` with `mSetVal`, represented both as
`MapAVL.Rep` and as `ValRep (.map cap k v)`. -/
theorem mSet_execWithin (R : OrdRealization OI BRep eqE ltE rOrd)
    (hord : LawfulMapOrd OI eqE ltE) (key : k.denote S) (val : v.denote S)
    {t : MapAVL (k.denote S) (v.denote S)} (ht : MapAVL.Valid OI ltE t) (hcap : t.numNodes ≤ cap)
    (x : Data (42 + rOrd))
    (hpos : 1 ≤ x.regs (mSetHpReg rOrd)) (hzero : x.regs (mSetZeroReg rOrd) = 0)
    (hone : x.regs (mSetOneReg rOrd) = 1) (hW : max (eqE.staticWidth W) (ltE.staticWidth W) ≤ w)
    (hfitCap : Fits w cap) (hkFits : k.Fits S W key) (hkeys : ∀ p ∈ t.toList, k.Fits S W p.1)
    (hSpace : Fits w (x.regs (mSetHpReg rOrd) + mSetSpaceBudget cap R.eqSpace R.ltSpace))
    (hkeyRep : ValRep BRep (x.regs (mSetHpReg rOrd)) x.mem k key (x.regs (mSetKeyReg rOrd)))
    (hvalRep : ValRep BRep (x.regs (mSetHpReg rOrd)) x.mem v val (x.regs (mSetValReg rOrd)))
    (htRep : MapAVL.Rep w (x.regs (mSetHpReg rOrd)) x.mem
      (ValRep BRep (x.regs (mSetHpReg rOrd)) x.mem k)
      (ValRep BRep (x.regs (mSetHpReg rOrd)) x.mem v) t (x.regs (mSetRootReg rOrd))) :
    ∃ (y : Data (42 + rOrd)) (t' : MapAVL (k.denote S) (v.denote S)),
      ExecWithin w (mSetCode cap R.toOrdCode) x y (mSetTimeBudget cap R.eqTime R.ltTime) ∧
      PrefixFrame (x.regs (mSetHpReg rOrd)) (x.regs (mSetHpReg rOrd)) (y.regs (mSetHpReg rOrd))
        x.mem y.mem ∧
      y.regs (mSetHpReg rOrd) ≤ x.regs (mSetHpReg rOrd) + mSetSpaceBudget cap R.eqSpace R.ltSpace ∧
      MapAVL.Valid OI ltE t' ∧ t'.numNodes ≤ cap ∧ (∀ p ∈ t'.toList, k.Fits S W p.1) ∧
      MapEquiv OI eqE t'.toList (mSetVal OI cap eqE t.toList key val) ∧
      MapAVL.Rep w (y.regs (mSetHpReg rOrd)) y.mem
        (ValRep BRep (y.regs (mSetHpReg rOrd)) y.mem k)
        (ValRep BRep (y.regs (mSetHpReg rOrd)) y.mem v) t' (y.regs (mSetResReg rOrd)) ∧
      ValRep BRep (y.regs (mSetHpReg rOrd)) y.mem (.map cap k v) t'.toList
        (y.regs (mSetResReg rOrd)) := by
  rw [mSetHpReg_eq] at hpos hSpace hkeyRep hvalRep htRep
  rw [mSetZeroReg_eq] at hzero
  rw [mSetOneReg_eq] at hone
  rw [mSetKeyReg_eq] at hkeyRep
  rw [mSetValReg_eq] at hvalRep
  rw [mSetRootReg_eq] at htRep
  have hhBd := MapAVL.height_le_two_mul_bitLength ht.2.1 ht.2.2 hcap
  have hmain : ∃ y, ExecWithin w (mSetCode cap R.toOrdCode) x y
        (mSetTimeBudget cap R.eqTime R.ltTime) ∧
      ∃ t', PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
        y.regs 0 ≤ x.regs 0 + mSetSpaceBudget cap R.eqSpace R.ltSpace ∧
        MapAVL.Valid OI ltE t' ∧ t'.numNodes ≤ cap ∧ (∀ p ∈ t'.toList, k.Fits S W p.1) ∧
        MapEquiv OI eqE t'.toList (mSetVal OI cap eqE t.toList key val) ∧
        MapRepAt BRep k v (y.regs 0) y.mem t' (y.regs 1) := by
    apply WP.exists_execWithin
    dsimp only [mSetCode]
    wram_exec [hzero, mSetZeroReg_eq, mSetRootReg_eq, mSetCurPtr_eq, mSetStack_eq, mSetFound_eq,
      mSetFoundNode_eq]
    have hSp1 : Fits w (x.regs 0 + t.cachedHeight * (R.eqSpace + R.ltSpace + 3)) := hSpace.of_le (by
      have := mSet_budget_le cap R.eqSpace R.ltSpace t.cachedHeight 0 3 6 18 hhBd (Nat.zero_le _)
      simp only [mSetSpaceBudget, show R.eqSpace + R.ltSpace + 3 + 18 =
        R.eqSpace + R.ltSpace + 21 by omega] at this ⊢
      omega)
    wram_call (mSetPhase1_loop R hord key t (stack := []) _
      (by set_simp using hpos) (by set_simp using hzero) (by set_simp using hone)
      (by set_simp) hW hkFits hkeys rfl ht (by set_simp using hSp1)
      (by set_simp using hkeyRep) (by set_simp using htRep) (by set_simp using .nil t))
      with x₂ ⟨hext₂, hx₂sp, hp1⟩
    rename_i hx₂exec
    have h0init : ((((x.set (mSetCurPtr rOrd) (x.regs 2)).set (mSetStack rOrd) 0).set
        (mSetFound rOrd) 0).set (mSetFoundNode rOrd) 0).regs 0 = x.regs 0 := by set_simp
    have hx₂p : ∀ {j : Fin (42 + rOrd)}, 2 ≤ j.val ∧ j.val ≤ 6 → x₂.regs j = x.regs j :=
      fun {j} hj => (hx₂exec.regs_eq (mSetPhase1_preserves R.toOrdCode hj)).trans
        (by wram_simp [show j ≠ mSetCurPtr rOrd by fin_set, show j ≠ mSetStack rOrd by fin_set,
          show j ≠ mSetFound rOrd by fin_set, show j ≠ mSetFoundNode rOrd by fin_set])
    simp only [h0init, Data.set_mem] at hext₂ hx₂sp
    obtain ⟨y, t', hy, hext₃, hysp, ht'V, ht'Cap, ht'Keys, ht'Eq, hyrep⟩ :=
      mSet_finish R hord key val ht hcap x₂ (hext₂.le.trans' hpos)
        ((hx₂p (by fin_set)).trans hzero) ((hx₂p (by fin_set)).trans hone) hfitCap hkFits hkeys
        hhBd hx₂sp hSpace (ValRep.frame_eq hext₂ (hx₂p (by fin_set)) hkeyRep)
        (ValRep.frame_eq hext₂ (hx₂p (by fin_set)) hvalRep)
        (MapAVL.Rep.frame_eq hext₂ (hx₂p (by fin_set)) htRep)
        (by simpa only [List.length_nil, Nat.add_zero] using hp1)
    have htB :=
      (mSet_budget_le cap R.eqTime R.ltTime t.cachedHeight t.cachedHeight 35 34 193 hhBd hhBd).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left (2 * RAM.bitLength cap)
          (show R.eqTime + R.ltTime + 35 + 193 ≤ R.eqTime + R.ltTime + 230 by omega)) 34)
    simp only [mSetTimeBudget] at htB ⊢
    exact WP.of_execWithin hy ⟨by omega, t', hext₂.trans_frontier hext₃, hysp, ht'V, ht'Cap,
      ht'Keys, ht'Eq, hyrep⟩
  obtain ⟨y, hy, t', hext, hsp, ht'V, ht'Cap, ht'Keys, ht'Eq, hyrep⟩ := hmain
  rw [mSetHpReg_eq, mSetResReg_eq]
  exact ⟨y, t', hy, hext, hsp, ht'V, ht'Cap, ht'Keys, ht'Eq, hyrep,
    hyrep.to_valRep hord ht'V.1 ht'Cap⟩

end TopLevel

end MapSet

end Cslib.Computability.CostedIR
