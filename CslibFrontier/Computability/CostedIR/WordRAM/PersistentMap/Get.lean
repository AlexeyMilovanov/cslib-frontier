/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.AVL
import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Descend
import CslibFrontier.Computability.WordRAM.Sequence
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.UpdateSimp

/-!
# Persistent AVL map lookup for `CostedIR` on the word RAM

Implements and verifies `mGetCode`, the logarithmic-depth persistent BST lookup over `MapAVL.Rep`
in the append-only bump arena (`PersistentMap.AVL`), taking an `OrdCode` comparator bundle
(unindexed by physical word width `w`; width-insensitivity `¬ReadsWidth` belongs to
`OrdRealization` and `mGet_not_readsWidth`, as `OrdCode.eqCode` and `OrdCode.ltCode` may contain
`Op.width`) for code generation and an `OrdRealization` for `(eqE, ltE)` satisfying `LawfulMapOrd`
in `mGet_execWithin`. Follow-up balanced path-copying rebalancing, persistent `Set`, and `Expr`
compilation are tracked under #2205.

## Main definitions

- `mGetHpReg`, `mGetResReg`, `mGetRootReg`, `mGetKeyReg`, `mGetZeroReg`, `mGetOneReg`: caller
  register indices of `mGetCode` on `Fin (11 + rOrd)`.
- `mGetTimeBudget`: instruction upper bound `(2 * RAM.bitLength cap) * (eqTime + ltTime + 22) + 4`.
- `mGetSpaceBudget`: upper bound `(2 * RAM.bitLength cap) * (eqSpace + ltSpace) + 1` on arena
  frontier growth (comparator `eqSpace` and `ltSpace` bound frontier growth; `PrefixFrame`
  preserves addresses `< oldFrontier` and leaves writes at or above it unconstrained by that
  predicate).
- `mGetCode`: compiled Word-RAM persistent AVL lookup routine on `Fin (11 + rOrd)`.

## Main results

- `mGet_preserves`, `mGet_not_readsWidth`, `mGet_isRandFree`: register-preservation, width
  independence, and randomness-freeness of `mGetCode`.
- `mGet_execWithin`: execution certificate showing `mGetCode` terminates within `mGetTimeBudget`
  instructions and `mGetSpaceBudget` arena-frontier growth, extends memory via `PrefixFrame`, and
  returns `ValRep (.opt v)` for `mapLookup OI eqE t.toList key`.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.WordRAM
open Cslib.DataStructure (AVLTree)

/-! ## 1. Persistent AVL Lookup (`mGetCode`) -/

section MapGet

/-- `mGetCode` frontier register index. -/
@[expose] def mGetHpReg (rOrd : ℕ) : Fin (11 + rOrd) := ⟨0, by omega⟩
/-- `mGetCode` output register index (receives `.opt v` pointer). -/
@[expose] def mGetResReg (rOrd : ℕ) : Fin (11 + rOrd) := ⟨1, by omega⟩
/-- `mGetCode` input map-root register index. -/
@[expose] def mGetRootReg (rOrd : ℕ) : Fin (11 + rOrd) := ⟨2, by omega⟩
/-- `mGetCode` input key register index. -/
@[expose] def mGetKeyReg (rOrd : ℕ) : Fin (11 + rOrd) := ⟨3, by omega⟩
/-- `mGetCode` constant-`0` register index. -/
@[expose] def mGetZeroReg (rOrd : ℕ) : Fin (11 + rOrd) := ⟨4, by omega⟩
/-- `mGetCode` constant-`1` register index. -/
@[expose] def mGetOneReg (rOrd : ℕ) : Fin (11 + rOrd) := ⟨5, by omega⟩

/-- Internal `mGetCode` scratch cursor register index. -/
private abbrev mGetCur (rOrd : ℕ) : Fin (11 + rOrd) := ⟨6, by omega⟩
/-- Internal `mGetCode` current subtree pointer register index. -/
private abbrev mGetCurPtr (rOrd : ℕ) : Fin (11 + rOrd) := ⟨7, by omega⟩
/-- Internal `mGetCode` current node key register index. -/
private abbrev mGetNodeK (rOrd : ℕ) : Fin (11 + rOrd) := ⟨8, by omega⟩
/-- Internal `mGetCode` current node value register index. -/
private abbrev mGetNodeV (rOrd : ℕ) : Fin (11 + rOrd) := ⟨9, by omega⟩
/-- Internal `mGetCode` comparator result register index. -/
private abbrev mGetCmp (rOrd : ℕ) : Fin (11 + rOrd) := ⟨10, by omega⟩

local macro "fin_get" : tactic =>
  `(tactic| (try dsimp only [mGetHpReg, mGetResReg, mGetRootReg, mGetKeyReg, mGetZeroReg,
    mGetOneReg, mGetCur, mGetCurPtr, mGetNodeK, mGetNodeV, mGetCmp]) <;>
    (first | fin_index |
      (simp (discharger := omega) only [Fin.ext_iff, ne_eq, Fin.val_natAdd, Fin.val_mk,
        Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt] <;> omega)))

/-- Instruction upper bound for `mGetCode` at capacity `cap` and comparator times
`(eqTime, ltTime)`. -/
@[expose] def mGetTimeBudget (cap eqTime ltTime : ℕ) : ℕ :=
  (2 * RAM.bitLength cap) * (eqTime + ltTime + 22) + 4

/-- Upper bound on arena frontier growth for `mGetCode` at capacity `cap` and comparator
frontier-growth bounds `(eqSpace, ltSpace)` (`PrefixFrame` preserves addresses `< oldFrontier` and
leaves writes at or above it unconstrained by that predicate). -/
@[expose] def mGetSpaceBudget (cap eqSpace ltSpace : ℕ) : ℕ :=
  (2 * RAM.bitLength cap) * (eqSpace + ltSpace) + 1

/-- One binary-search iteration of `mGetCode`. -/
private def mGetLoopBody {rOrd : ℕ} (C : OrdCode rOrd) : Code .standard (11 + rOrd) :=
  let hp := mGetHpReg rOrd; let res := mGetResReg rOrd; let key := mGetKeyReg rOrd
  let zero := mGetZeroReg rOrd; let one := mGetOneReg rOrd; let cur := mGetCur rOrd
  let curPtr := mGetCurPtr rOrd; let nodeK := mGetNodeK rOrd; let nodeV := mGetNodeV rOrd
  let cmp := mGetCmp rOrd
  let eqTail : Code .standard (11 + rOrd) :=
    ram[
      if cmp = one then [
        ⟪readField nodeV curPtr cur 1⟫;
        ⟪allocWords hp res cur one ![nodeV]⟫;
        curPtr ← zero
      ] else [
        ⟪appendCode (C.callBank (base := 11) false hp one key nodeK cmp)
          (branchReadChild (.eq cmp one) curPtr cur)⟫
      ] ]
  appendCode (descendEqCheckCode C (base := 11) hp one key curPtr nodeK cmp) eqTail

/-- Compiled persistent AVL map lookup routine on `Fin (11 + rOrd)`. -/
def mGetCode {rOrd : ℕ} (C : OrdCode rOrd) : Code .standard (11 + rOrd) :=
  let res := mGetResReg rOrd; let root := mGetRootReg rOrd; let zero := mGetZeroReg rOrd
  let curPtr := mGetCurPtr rOrd
  ram[ res ← zero;
       curPtr ← root;
       while zero < curPtr do [ ⟪mGetLoopBody C⟫ ] ]

/-- `mGetCode C` preserves the caller input registers `(root, key, zero, one)`. -/
theorem mGet_preserves {rOrd : ℕ} (C : OrdCode rOrd) :
    (mGetCode C).Preserves (mGetRootReg rOrd) ∧
      (mGetCode C).Preserves (mGetKeyReg rOrd) ∧
      (mGetCode C).Preserves (mGetZeroReg rOrd) ∧
      (mGetCode C).Preserves (mGetOneReg rOrd) := by
  have hbody : ∀ j : Fin (11 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 →
      (mGetLoopBody C).Preserves j := by
    intro j hj
    have hlow : j.val < 11 := by
      rcases hj with rfl | rfl | rfl | rfl <;>
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by decide)
    have hneq : j ≠ mGetHpReg rOrd ∧ j ≠ mGetResReg rOrd ∧ j ≠ mGetCur rOrd ∧
        j ≠ mGetCurPtr rOrd ∧ j ≠ mGetNodeK rOrd ∧ j ≠ mGetNodeV rOrd ∧ j ≠ mGetCmp rOrd := by
      rcases hj with rfl | rfl | rfl | rfl <;>
        exact ⟨(by fin_get), (by fin_get), (by fin_get), (by fin_get),
          (by fin_get), (by fin_get), (by fin_get)⟩
    rcases hneq with ⟨j0, j1, j6, j7, j8, j9, j10⟩
    dsimp only [mGetLoopBody]
    refine Code.preserves_appendCode (descendEqCheck_preserves C _ _ _ _ _ _ hlow j0 j8 j10)
      ⟨⟨readField_preserves _ _ _ 1 j9 j6,
        allocWords_preserves _ _ _ _ ![_] j0 j1 j6,
        mt Option.some.inj j7.symm⟩,
       Code.preserves_appendCode
         (C.callBank_preserves false _ _ _ _ _ (Or.inl hlow) j0 j10)
         (branchReadChild_preserves _ _ _ j7 j6)⟩
  refine ⟨⟨mt Option.some.inj (by fin_get),
      mt Option.some.inj (by fin_get), hbody _ (Or.inl (by fin_get))⟩,
    ⟨mt Option.some.inj (by fin_get),
      mt Option.some.inj (by fin_get),
      hbody _ (Or.inr (Or.inl (by fin_get)))⟩,
    ⟨mt Option.some.inj (by fin_get),
      mt Option.some.inj (by fin_get),
      hbody _ (Or.inr (Or.inr (Or.inl (by fin_get))))⟩,
    ⟨mt Option.some.inj (by fin_get),
      mt Option.some.inj (by fin_get),
      hbody _ (Or.inr (Or.inr (Or.inr (by fin_get))))⟩⟩

/-- `mGetCode C` does not inspect the physical word width `w` when `C.eqCode` and `C.ltCode` do
not. -/
theorem mGet_not_readsWidth {rOrd : ℕ} (C : OrdCode rOrd)
    (heq : ¬C.eqCode.ReadsWidth) (hlt : ¬C.ltCode.ReadsWidth) :
    ¬(mGetCode C).ReadsWidth := by
  have heqB := descendEqCheck_not_readsWidth C (mGetHpReg rOrd) (mGetOneReg rOrd)
    (mGetKeyReg rOrd) (mGetCurPtr rOrd) (mGetNodeK rOrd) (mGetCmp rOrd) (base := 11) heq
  have hltB := C.callBank_not_readsWidth false (mGetHpReg rOrd) (mGetOneReg rOrd)
    (mGetKeyReg rOrd) (mGetNodeK rOrd) (mGetCmp rOrd) (base := 11) hlt
  simp only [mGetCode, mGetLoopBody, Code.ReadsWidth, Op.ReadsWidth, false_or]
  refine Code.not_readsWidth_appendCode heqB
    (not_or.mpr ⟨not_or.mpr ⟨?_, not_or.mpr ⟨?_, not_false⟩⟩,
      Code.not_readsWidth_appendCode hltB (branchReadChild_not_readsWidth _ _ _)⟩)
  · exact readField_not_readsWidth _ _ _ _
  · exact allocWords_not_readsWidth _ _ _ _ _

/-- `mGetCode C` is deterministic (`rand`-free) when `C.eqCode` and `C.ltCode` are. -/
theorem mGet_isRandFree {rOrd : ℕ} (C : OrdCode rOrd)
    (heq : C.eqCode.IsRandFree) (hlt : C.ltCode.IsRandFree) :
    (mGetCode C).IsRandFree :=
  ⟨trivial, trivial,
    Code.isRandFree_appendCode (descendEqCheck_isRandFree C _ _ _ _ _ _ (base := 11) heq)
      ⟨⟨readField_isRandFree .., allocWords_isRandFree .., trivial⟩,
       Code.isRandFree_appendCode (C.callBank_isRandFree false _ _ _ _ _ (base := 11) hlt)
         (branchReadChild_isRandFree _ _ _)⟩⟩

/-- Exact compiled instruction count of `mGetCode C` (linear in comparator sizes). -/
theorem mGetCode_size {rOrd : ℕ} (C : OrdCode rOrd) :
    (mGetCode C).size = C.eqCode.size + C.ltCode.size + 37 := by
  simp only [mGetCode, mGetLoopBody, Cslib.Program.Code.size, Code.size_appendCode,
    descendEqCheckCode_size, OrdCode.callBank_size, Bool.cond_false, branchReadChild_size,
    readField, readAt, allocWords, storeRecord, storeCursor]
  omega

private theorem mGetLoop_step_eq {B : Type} {S : SortInterp B} {w rOrd : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B}
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    (x₂ : Data (11 + rOrd)) (hpos : 1 ≤ x₂.regs 0) (hzero : x₂.regs 4 = 0)
    (hone : x₂.regs 5 = 1) (hSpace : Fits w (x₂.regs 0 + 1))
    (hcur₂ : MapAVL.Rep w (x₂.regs 0) x₂.mem (ValRep BRep (x₂.regs 0) x₂.mem k)
      (ValRep BRep (x₂.regs 0) x₂.mem v) (.node (k₀, v₀) h l r) (x₂.regs 7)) :
    let hp := mGetHpReg rOrd; let res := mGetResReg rOrd; let zero := mGetZeroReg rOrd
    let one := mGetOneReg rOrd; let cur := mGetCur rOrd; let curPtr := mGetCurPtr rOrd
    let nodeV := mGetNodeV rOrd
    let body : Code .standard (11 + rOrd) := ram[
      ⟪readField nodeV curPtr cur 1⟫;
      ⟪allocWords hp res cur one ![nodeV]⟫;
      curPtr ← zero ]
    ∃ y, Exec w body x₂ y 9 ∧ y.regs 0 = x₂.regs 0 + 1 ∧
      PrefixFrame (x₂.regs 0) (x₂.regs 0) (y.regs 0) x₂.mem y.mem ∧
      ValRep BRep (y.regs 0) y.mem (.opt v) (some v₀) (y.regs 1) ∧ y.regs 7 = 0 ∧
      ∀ j : Fin (11 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 → y.regs j = x₂.regs j := by
  cases hcur₂ with
  | node _ hbd _ _ _ _ hcell _ hv0 _ _ =>
    have hg0 : mGetHpReg rOrd = 0 := by fin_get
    have hg1 : mGetResReg rOrd = 1 := by fin_get
    have hg4 : mGetZeroReg rOrd = 4 := by fin_get
    have hg5 : mGetOneReg rOrd = 5 := by fin_get
    have hg7 : mGetCurPtr rOrd = 7 := by fin_get
    obtain ⟨x₃, hx₃, hx₃v, hx₃m, hx₃r⟩ := readField_exec (w := w) (mGetNodeV rOrd) (mGetCurPtr rOrd)
      (mGetCur rOrd) 1 x₂ (by fin_get) (by rw [hg7]; fits)
    have h0x₃ : x₃.regs 0 = x₂.regs 0 := hx₃r 0 (by fin_get) (by fin_get)
    have h5x₃ : x₃.regs 5 = 1 := (hx₃r 5 (by fin_get) (by fin_get)).trans hone
    have hcell1 := hcell 1
    simp only [Block.read, Fin.coe_ofNat_eq_mod, Nat.reduceMod] at hcell1
    obtain ⟨x₄, hx₄, hx₄hp, hext₄, hx₄opt, hx₄r⟩ :=
      ValRep.allocWords_some (mGetHpReg rOrd) (mGetResReg rOrd) (mGetCur rOrd) (mGetOneReg rOrd)
        (mGetNodeV rOrd) x₃ (h0x₃ ▸ hpos) (by fin_get) (by fin_get) (by fin_get) (by fin_get)
        (by fin_get) (by fin_get) (by rw [hg5]; exact h5x₃) (h0x₃ ▸ hSpace)
        (by rw [hg0, hx₃m, h0x₃, hx₃v, hg7, hcell1]; exact hv0)
    rw [hg0] at hx₄hp hext₄ hx₄opt
    rw [hg1] at hx₄opt
    set y := x₄.set (mGetCurPtr rOrd) (x₄.regs (mGetZeroReg rOrd))
    have hy_keep : ∀ j : Fin (11 + rOrd), j ≠ mGetCurPtr rOrd → y.regs j = x₄.regs j :=
      fun j hj => by simp [y, Function.update_of_ne hj]
    refine ⟨y, hx₃.seq (hx₄.seq Exec.copy), by simp [y, hx₄hp, h0x₃],
      by update_simp [y, mGetCurPtr] using h0x₃ ▸ hx₃m ▸ hext₄,
      by update_simp [y, mGetCurPtr] using hx₄opt,
      by simp [y, hg7, hg4, (hx₄r 4 (by fin_get) (by fin_get) (by fin_get)).trans
        ((hx₃r 4 (by fin_get) (by fin_get)).trans hzero)],
      fun j hj => ?_⟩
    rcases hj with rfl | rfl | rfl | rfl <;>
      exact (hy_keep _ (by fin_get)).trans
        ((hx₄r _ (by fin_get) (by fin_get) (by fin_get)).trans (hx₃r _ (by fin_get) (by fin_get)))

private theorem mGetLoop_step_ne {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    (key : k.denote S) (x₂ : Data (11 + rOrd))
    (hpos : 1 ≤ x₂.regs 0) (hone : x₂.regs 5 = 1)
    (hW : max (eqE.staticWidth W) (ltE.staticWidth W) ≤ w)
    (hkFits : k.Fits S W key) (hk0Fits : k.Fits S W k₀)
    (hSpace : Fits w (x₂.regs 0 + R.ltSpace))
    (hkeyRep : ValRep BRep (x₂.regs 0) x₂.mem k key (x₂.regs 3))
    (hk0Rep : ValRep BRep (x₂.regs 0) x₂.mem k k₀ (x₂.regs 8))
    (hcur₂ : MapAVL.Rep w (x₂.regs 0) x₂.mem (ValRep BRep (x₂.regs 0) x₂.mem k)
      (ValRep BRep (x₂.regs 0) x₂.mem v) (.node (k₀, v₀) h l r) (x₂.regs 7)) :
    let hp := mGetHpReg rOrd; let keyR := mGetKeyReg rOrd; let one := mGetOneReg rOrd
    let cur := mGetCur rOrd; let curPtr := mGetCurPtr rOrd; let nodeK := mGetNodeK rOrd
    let cmp := mGetCmp rOrd
    let body : Code .standard (11 + rOrd) :=
      appendCode (R.toOrdCode.callBank (base := 11) false hp one keyR nodeK cmp)
        (branchReadChild (.eq cmp one) curPtr cur)
    ∃ y, ExecWithin w body x₂ y (R.ltTime + 11) ∧
      PrefixFrame (x₂.regs 0) (x₂.regs 0) (y.regs 0) x₂.mem y.mem ∧
      y.regs 0 ≤ x₂.regs 0 + R.ltSpace ∧ y.regs 1 = x₂.regs 1 ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v)
        (if ltE.eval OI (.cons key (.cons k₀ .nil)) then l else r) (y.regs 7) ∧
      ∀ j : Fin (11 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 → y.regs j = x₂.regs j := by
  have hg0 : mGetHpReg rOrd = 0 := by fin_get
  have hg5 : mGetOneReg rOrd = 5 := by fin_get
  have hg7 : mGetCurPtr rOrd = 7 := by fin_get
  have hg10 : mGetCmp rOrd = 10 := by fin_get
  obtain ⟨x₃, hx₃, hext₃, hsp₃, hcmp₃, hcur₃, hx₃keep⟩ := descendLtCheck_execWithin R
    (mGetHpReg rOrd) (mGetOneReg rOrd) (mGetKeyReg rOrd) (mGetCurPtr rOrd) (mGetNodeK rOrd)
    (mGetCmp rOrd) key x₂ (by fin_get) (by fin_get) (by fin_get) (by fin_get) (by fin_get)
    (by fin_get) (by fin_get) (by fin_get) (hg0 ▸ hpos) (hg5 ▸ hone)
    ((le_max_right _ _).trans hW) hkFits hk0Fits (hg0 ▸ hSpace)
    ((show mGetKeyReg rOrd = 3 from by fin_get) ▸ hg0 ▸ hkeyRep)
    ((show mGetNodeK rOrd = 8 from by fin_get) ▸ hg0 ▸ hk0Rep) (hg0 ▸ hg7 ▸ hcur₂)
  rw [hg0] at hext₃ hsp₃ hcur₃
  rw [hg7] at hcur₃
  rw [hg10] at hcmp₃
  have hx₃_5 : x₃.regs 5 = 1 := (hx₃keep 5 (by fin_get) (by fin_get) (by fin_get)).trans hone
  have hcond : if ltE.eval OI (.cons key (.cons k₀ .nil)) then
      Cond.Holds (.eq (mGetCmp rOrd) (mGetOneReg rOrd)) x₃
    else ¬Cond.Holds (.eq (mGetCmp rOrd) (mGetOneReg rOrd)) x₃ := by
    cases hlt : ltE.eval OI (.cons key (.cons k₀ .nil)) <;>
      simp [Cond.Holds, hg10, hg5, hcmp₃, hlt, hx₃_5]
  obtain ⟨y, hy, hymem, hy0, hchild, hykeep⟩ := branchReadChild_execWithin
    (.eq (mGetCmp rOrd) (mGetOneReg rOrd)) (mGetHpReg rOrd) (mGetCurPtr rOrd) (mGetCur rOrd)
    (ltE.eval OI (.cons key (.cons k₀ .nil))) x₃ (by fin_get) (by fin_get) (by fin_get)
    (hg0 ▸ (by fits)) hcond (hg0 ▸ hg7 ▸ hcur₃)
  rw [hg0] at hy0 hchild
  rw [hg7] at hchild
  refine ⟨y, (execWithin_append hx₃ hy).mono (by omega), by simpa only [hy0, hymem] using hext₃,
    hy0 ▸ hsp₃,
    (hykeep 1 (by fin_get) (by fin_get)).trans (hx₃keep 1 (by fin_get) (by fin_get) (by fin_get)),
    hchild, fun j hj => (hykeep j (by rcases hj with rfl | rfl | rfl | rfl <;> fin_get)
      (by rcases hj with rfl | rfl | rfl | rfl <;> fin_get)).trans ?_⟩
  rcases hj with rfl | rfl | rfl | rfl <;> exact hx₃keep _ (by fin_get) (by fin_get) (by fin_get)

private theorem mGetLoop_step {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    (key : k.denote S) (x : Data (11 + rOrd))
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 4 = 0) (hone : x.regs 5 = 1)
    (hW : max (eqE.staticWidth W) (ltE.staticWidth W) ≤ w)
    (hkFits : k.Fits S W key) (hk0Fits : k.Fits S W k₀)
    (hSpace : Fits w (x.regs 0 + R.eqSpace + R.ltSpace + 1))
    (hkeyRep : ValRep BRep (x.regs 0) x.mem k key (x.regs 3))
    (hcur : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) (.node (k₀, v₀) h l r) (x.regs 7)) :
    (eqE.eval OI (.cons k₀ (.cons key .nil)) = true →
      ∃ y, ExecWithin w (mGetLoopBody R.toOrdCode) x y (R.eqTime + 18) ∧
        PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
        y.regs 0 ≤ x.regs 0 + R.eqSpace + 1 ∧
        ValRep BRep (y.regs 0) y.mem (.opt v) (some v₀) (y.regs 1) ∧ y.regs 7 = 0 ∧
        ∀ j : Fin (11 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 → y.regs j = x.regs j) ∧
    (eqE.eval OI (.cons k₀ (.cons key .nil)) = false →
      ∃ y, ExecWithin w (mGetLoopBody R.toOrdCode) x y (R.eqTime + R.ltTime + 20) ∧
        PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
        y.regs 0 ≤ x.regs 0 + R.eqSpace + R.ltSpace ∧ y.regs 1 = x.regs 1 ∧
        MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
          (ValRep BRep (y.regs 0) y.mem v)
          (if ltE.eval OI (.cons key (.cons k₀ .nil)) then l else r) (y.regs 7) ∧
        ∀ j : Fin (11 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 → y.regs j = x.regs j) := by
  have hg0 : mGetHpReg rOrd = 0 := by fin_get
  have hg3 : mGetKeyReg rOrd = 3 := by fin_get
  have hg5 : mGetOneReg rOrd = 5 := by fin_get
  have hg7 : mGetCurPtr rOrd = 7 := by fin_get
  have hg8 : mGetNodeK rOrd = 8 := by fin_get
  have hg10 : mGetCmp rOrd = 10 := by fin_get
  obtain ⟨x₂, hx₂, hext₂', hsp2', hcmp₂, hx₂k0, hcur₂, hx₂keep'⟩ :=
    descendEqCheck_execWithin R (mGetHpReg rOrd) (mGetOneReg rOrd) (mGetKeyReg rOrd)
      (mGetCurPtr rOrd) (mGetNodeK rOrd) (mGetCmp rOrd) key x (by fin_get) (by fin_get)
      (by fin_get) (by fin_get) (by fin_get) (by fin_get) (by fin_get) (by fin_get)
      (by fin_get) (by fin_get) (by fin_get) (by fin_get) (by fin_get)
      (hg0 ▸ hpos) (hg5 ▸ hone) ((le_max_left _ _).trans hW)
      hkFits hk0Fits (hg0 ▸ hSpace.of_le (by omega)) (hg0 ▸ hg3 ▸ hkeyRep) (hg0 ▸ hg7 ▸ hcur)
  rw [hg0] at hext₂' hsp2' hx₂k0 hcur₂
  rw [hg10] at hcmp₂
  rw [hg8] at hx₂k0
  rw [hg7] at hcur₂
  have h0_2 : 1 ≤ x₂.regs 0 := hext₂'.le.trans' hpos
  have h4_2 : x₂.regs 4 = 0 :=
    (hx₂keep' 4 (by fin_get) (by fin_get) (by fin_get) (by fin_get)).trans hzero
  have h5_2 : x₂.regs 5 = 1 :=
    (hx₂keep' 5 (by fin_get) (by fin_get) (by fin_get) (by fin_get)).trans hone
  have hkeep₂ : ∀ j : Fin (11 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 →
      x₂.regs j = x.regs j := fun j hj => by
    rcases hj with rfl | rfl | rfl | rfl <;>
      exact hx₂keep' _ (by fin_get) (by fin_get) (by fin_get) (by fin_get)
  constructor
  · intro heq
    have hcmpC : Cond.Holds (.eq (mGetCmp rOrd) (mGetOneReg rOrd)) x₂ := by
      simp [Cond.Holds, hg10, hg5, hcmp₂, heq, h5_2]
    obtain ⟨y, hy, hy0, hext, hopt, hy7, hykeep⟩ :=
      mGetLoop_step_eq x₂ h0_2 h4_2 h5_2 (by fits) hcur₂
    refine ⟨y, ?_, by simpa only [hy0] using hext₂'.trans_frontier hext, by omega, hopt, hy7,
      fun j hj => (hykeep j hj).trans (hkeep₂ j hj)⟩
    exact (execWithin_append hx₂ (ExecWithin.branch_pos hcmpC hy.within)).mono (by omega)
  · intro heqf
    have hcmpC : ¬Cond.Holds (.eq (mGetCmp rOrd) (mGetOneReg rOrd)) x₂ := by
      simp [Cond.Holds, hg10, hg5, hcmp₂, heqf, h5_2]
    obtain ⟨y, hy, hext, hsp, hy1, hchild, hykeep⟩ := mGetLoop_step_ne R key x₂ h0_2 h5_2
      hW hkFits hk0Fits (by fits)
      (ValRep.frame_eq hext₂' (hkeep₂ 3 (Or.inr (Or.inl rfl))) hkeyRep) hx₂k0 hcur₂
    refine ⟨y, ?_, hext₂'.trans_frontier hext, by omega,
      hy1.trans (hx₂keep' 1 (by fin_get) (by fin_get) (by fin_get) (by fin_get)), hchild,
      fun j hj => (hykeep j hj).trans (hkeep₂ j hj)⟩
    exact (execWithin_append hx₂ (ExecWithin.branch_neg hcmpC hy)).mono (by omega)

private def MGetLoopInv {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    (key : k.denote S) (cur : MapAVL (k.denote S) (v.denote S)) : Prop :=
  ∀ (x : Data (11 + rOrd)),
    1 ≤ x.regs 0 → x.regs 1 = 0 → x.regs 4 = 0 → x.regs 5 = 1 →
    max (eqE.staticWidth W) (ltE.staticWidth W) ≤ w → k.Fits S W key →
    (∀ p ∈ MapAVL.toList cur, k.Fits S W p.1) → cur.HeightConsistent →
    Fits w (x.regs 0 + cur.cachedHeight * (R.eqSpace + R.ltSpace) + 1) →
    ValRep BRep (x.regs 0) x.mem k key (x.regs 3) →
    MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) cur (x.regs 7) →
    ∃ y, ExecWithin w (.loop (.lt (mGetZeroReg rOrd) (mGetCurPtr rOrd)) (mGetLoopBody R.toOrdCode))
        x y (cur.cachedHeight * (R.eqTime + R.ltTime + 22) + 2) ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      y.regs 0 ≤ x.regs 0 + cur.cachedHeight * (R.eqSpace + R.ltSpace) + 1 ∧
      ValRep BRep (y.regs 0) y.mem (.opt v) (MapAVL.get OI eqE ltE key cur) (y.regs 1)

private theorem mGetLoop_descend {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    (key : k.denote S) {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ}
    {l r ch : MapAVL (k.denote S) (v.denote S)} {x y₁ : Data (11 + rOrd)}
    (hcond : Cond.Holds (.lt (mGetZeroReg rOrd) (mGetCurPtr rOrd)) x)
    (hy₁ : ExecWithin w (mGetLoopBody R.toOrdCode) x y₁ (R.eqTime + R.ltTime + 20))
    (hext₁ : PrefixFrame (x.regs 0) (x.regs 0) (y₁.regs 0) x.mem y₁.mem)
    (hsp₁ : y₁.regs 0 ≤ x.regs 0 + R.eqSpace + R.ltSpace)
    (hpos : 1 ≤ x.regs 0) (hres : x.regs 1 = 0) (hzero : x.regs 4 = 0) (hone : x.regs 5 = 1)
    (hy1 : y₁.regs 1 = x.regs 1)
    (hykeep : ∀ j : Fin (11 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 → y₁.regs j = x.regs j)
    (hW : max (eqE.staticWidth W) (ltE.staticWidth W) ≤ w) (hkFits : k.Fits S W key)
    (hSpace : Fits w (x.regs 0 +
      (max l.cachedHeight r.cachedHeight * (R.eqSpace + R.ltSpace) + (R.eqSpace + R.ltSpace)) + 1))
    (hkRep₁ : ValRep BRep (y₁.regs 0) y₁.mem k key (y₁.regs 3))
    (ih : MGetLoopInv (W := W) R key ch) (hm : ch.cachedHeight ≤ max l.cachedHeight r.cachedHeight)
    (hc : ch.HeightConsistent) (hchKeys : ∀ p ∈ MapAVL.toList ch, k.Fits S W p.1)
    (hchRep : MapAVL.Rep w (y₁.regs 0) y₁.mem (ValRep BRep (y₁.regs 0) y₁.mem k)
      (ValRep BRep (y₁.regs 0) y₁.mem v) ch (y₁.regs 7))
    (hgetEq : MapAVL.get OI eqE ltE key (.node (k₀, v₀) h l r) = MapAVL.get OI eqE ltE key ch) :
    ∃ y₂, ExecWithin w (.loop (.lt (mGetZeroReg rOrd) (mGetCurPtr rOrd)) (mGetLoopBody R.toOrdCode))
        x y₂
        (max l.cachedHeight r.cachedHeight * (R.eqTime + R.ltTime + 22) +
          (R.eqTime + R.ltTime + 22) + 2) ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y₂.regs 0) x.mem y₂.mem ∧
      y₂.regs 0 ≤ x.regs 0 +
        (max l.cachedHeight r.cachedHeight * (R.eqSpace + R.ltSpace) + (R.eqSpace + R.ltSpace)) +
        1 ∧
      ValRep BRep (y₂.regs 0) y₂.mem (.opt v)
        (MapAVL.get OI eqE ltE key (.node (k₀, v₀) h l r)) (y₂.regs 1) := by
  obtain ⟨y₂, hy₂, hext₂, hsp₂, hopt⟩ := ih y₁ (hext₁.le.trans' hpos) (hy1.trans hres)
    ((hykeep 4 (Or.inr (Or.inr (Or.inl rfl)))).trans hzero)
    ((hykeep 5 (Or.inr (Or.inr (Or.inr rfl)))).trans hone) hW hkFits hchKeys hc
    (hSpace.of_le (by stride_omega)) hkRep₁ hchRep
  have hy₂' :
      ExecWithin w (.loop (.lt (mGetZeroReg rOrd) (mGetCurPtr rOrd)) (mGetLoopBody R.toOrdCode))
        y₁ y₂ (max l.cachedHeight r.cachedHeight * (R.eqTime + R.ltTime + 22) + 2) :=
    hy₂.mono (by stride_omega)
  exact ⟨y₂, (ExecWithin.loop_iter hcond hy₁ hy₂').mono (by omega),
    hext₁.trans_frontier hext₂, by stride_omega, hgetEq ▸ hopt⟩

private theorem mGetLoop_execWithin {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    (key : k.denote S) (cur : MapAVL (k.denote S) (v.denote S)) :
    MGetLoopInv (W := W) R key cur := by
  have ⟨hg4, hg7⟩ : mGetZeroReg rOrd = 4 ∧ mGetCurPtr rOrd = 7 := ⟨by fin_get, by fin_get⟩
  induction cur with
  | nil =>
    intro x _ hres hzero _ _ _ _ _ _ _ hcur
    have hx7 : x.regs 7 = 0 := hcur.nil_ptr
    exact ⟨x, (ExecWithin.loop_exit (by simp [Cond.Holds, hg4, hg7, hzero, hx7])).mono
      (by omega), PrefixFrame.refl le_rfl, by omega, hres⟩
  | node kv h l r ihl ihr =>
    rcases kv with ⟨k₀, v₀⟩
    intro x hpos hres hzero hone hW hkFits hkeys ⟨hh, hcl, hcr⟩ hSpace hkeyRep hcur
    simp only [AVLTree.cachedHeight_node, hh, Nat.add_comm 1, Nat.succ_mul] at hSpace ⊢
    have h1 : 1 ≤ x.regs 7 := by
      generalize hp7 : x.regs 7 = ptr at hcur; cases hcur with | node h1 => exact hp7 ▸ h1
    have hcond : Cond.Holds (.lt (mGetZeroReg rOrd) (mGetCurPtr rOrd)) x := by
      simp only [Cond.Holds, hg4, hg7, hzero]; omega
    obtain ⟨hStepEq, hStepNe⟩ := mGetLoop_step R key x hpos hzero hone hW hkFits
      (hkeys (k₀, v₀) (by simp)) (by fits) hkeyRep hcur
    by_cases heq : eqE.eval OI (.cons k₀ (.cons key .nil)) = true
    · obtain ⟨y, hy, hext, hsp, hopt, hy7, hykeep⟩ := hStepEq heq
      have hdone : ¬Cond.Holds (.lt (mGetZeroReg rOrd) (mGetCurPtr rOrd)) y := by
        simp [Cond.Holds, hg4, hg7, (hykeep 4 (Or.inr (Or.inr (Or.inl rfl)))).trans hzero, hy7]
      exact ⟨y, (ExecWithin.loop_once hcond hy hdone).mono (by omega), hext, by omega,
        by simpa [MapAVL.get, heq] using hopt⟩
    · have heqf : eqE.eval OI (.cons k₀ (.cons key .nil)) = false := Bool.eq_false_iff.2 heq
      obtain ⟨y₁, hy₁, hext₁, hsp₁, hy1, hchild, hykeep⟩ := hStepNe heqf
      have hkRep₁ := ValRep.frame_eq hext₁ (hykeep 3 (Or.inr (Or.inl rfl))) hkeyRep
      cases hlt : ltE.eval OI (.cons key (.cons k₀ .nil)) <;>
        simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hchild
      · exact mGetLoop_descend R key hcond hy₁ hext₁ hsp₁ hpos hres hzero hone hy1 hykeep hW hkFits
          hSpace hkRep₁ ihr (le_max_right _ _) hcr (fun p hp => hkeys p (by simp [hp])) hchild
          (by simp [MapAVL.get, heqf, hlt])
      · exact mGetLoop_descend R key hcond hy₁ hext₁ hsp₁ hpos hres hzero hone hy1 hykeep hW hkFits
          hSpace hkRep₁ ihl (le_max_left _ _) hcl (fun p hp => hkeys p (by simp [hp])) hchild
          (by simp [MapAVL.get, heqf, hlt])

/-- Execute `mGetCode R.toOrdCode` within `mGetTimeBudget cap R.eqTime R.ltTime` instructions and
`mGetSpaceBudget cap R.eqSpace R.ltSpace` arena-frontier growth, returning `ValRep (.opt v)` for
`mapLookup OI eqE (MapAVL.toList t) key`. -/
theorem mGet_execWithin {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd cap W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    (hord : LawfulMapOrd OI eqE ltE) (key : k.denote S)
    {t : MapAVL (k.denote S) (v.denote S)} (ht : MapAVL.Valid OI ltE t) (hcap : t.numNodes ≤ cap)
    (x : Data (11 + rOrd))
    (hpos : 1 ≤ x.regs (mGetHpReg rOrd)) (hzero : x.regs (mGetZeroReg rOrd) = 0)
    (hone : x.regs (mGetOneReg rOrd) = 1) (hW : max (eqE.staticWidth W) (ltE.staticWidth W) ≤ w)
    (hkFits : k.Fits S W key) (hkeys : ∀ p ∈ MapAVL.toList t, k.Fits S W p.1)
    (hSpace : Fits w (x.regs (mGetHpReg rOrd) + mGetSpaceBudget cap R.eqSpace R.ltSpace))
    (hkeyRep : ValRep BRep (x.regs (mGetHpReg rOrd)) x.mem k key (x.regs (mGetKeyReg rOrd)))
    (htRep : MapAVL.Rep w (x.regs (mGetHpReg rOrd)) x.mem
      (ValRep BRep (x.regs (mGetHpReg rOrd)) x.mem k)
      (ValRep BRep (x.regs (mGetHpReg rOrd)) x.mem v) t (x.regs (mGetRootReg rOrd))) :
    ∃ y, ExecWithin w (mGetCode R.toOrdCode) x y (mGetTimeBudget cap R.eqTime R.ltTime) ∧
      PrefixFrame (x.regs (mGetHpReg rOrd)) (x.regs (mGetHpReg rOrd)) (y.regs (mGetHpReg rOrd))
        x.mem y.mem ∧
      y.regs (mGetHpReg rOrd) ≤ x.regs (mGetHpReg rOrd) + mGetSpaceBudget cap R.eqSpace R.ltSpace ∧
      ValRep BRep (y.regs (mGetHpReg rOrd)) y.mem (.opt v)
        (mapLookup OI eqE (MapAVL.toList t) key) (y.regs (mGetResReg rOrd)) := by
  have hg0 : mGetHpReg rOrd = 0 := by fin_get
  have hg1 : mGetResReg rOrd = 1 := by fin_get
  have hg2 : mGetRootReg rOrd = 2 := by fin_get
  have hg3 : mGetKeyReg rOrd = 3 := by fin_get
  have hg4 : mGetZeroReg rOrd = 4 := by fin_get
  have hg5 : mGetOneReg rOrd = 5 := by fin_get
  have hg7 : mGetCurPtr rOrd = 7 := by fin_get
  rw [hg0] at hpos hSpace hkeyRep htRep
  rw [hg4] at hzero
  rw [hg5] at hone
  rw [hg3] at hkeyRep
  rw [hg2] at htRep
  have hhBd : t.cachedHeight ≤ 2 * RAM.bitLength cap :=
    MapAVL.height_le_two_mul_bitLength ht.2.1 ht.2.2 hcap
  set x₁ := x.set (mGetResReg rOrd) (x.regs (mGetZeroReg rOrd))
  set x₂ := x₁.set (mGetCurPtr rOrd) (x₁.regs (mGetRootReg rOrd))
  have hpre : Exec w (Code.seq (B := .standard) (.op (.copy (mGetResReg rOrd) (mGetZeroReg rOrd)))
      (.op (.copy (mGetCurPtr rOrd) (mGetRootReg rOrd)))) x x₂ 2 := Exec.copy.seq Exec.copy
  have hx₂ : x₂ = (x.set 1 0).set 7 (x.regs 2) := by
    simp only [x₂, x₁, hg1, hg2, hg4, hg7, hzero]
    congr 1
    update_simp
  have hx₂m : x₂.mem = x.mem := rfl
  have hx₂0 : x₂.regs 0 = x.regs 0 := by update_simp [hx₂]
  have hx₂1 : x₂.regs 1 = 0 := by update_simp [hx₂]
  have hx₂3 : x₂.regs 3 = x.regs 3 := by update_simp [hx₂]
  have hx₂4 : x₂.regs 4 = 0 := (by update_simp [hx₂] : x₂.regs 4 = x.regs 4).trans hzero
  have hx₂5 : x₂.regs 5 = 1 := (by update_simp [hx₂] : x₂.regs 5 = x.regs 5).trans hone
  have hx₂7 : x₂.regs 7 = x.regs 2 := by update_simp [hx₂]
  have hSp' : Fits w (x₂.regs 0 + t.cachedHeight * (R.eqSpace + R.ltSpace) + 1) :=
    hSpace.of_le (by rw [hx₂0]; simp only [mGetSpaceBudget]; nlinarith)
  obtain ⟨y, hy, hext, hsp, hopt⟩ := mGetLoop_execWithin R key t x₂ (hx₂0 ▸ hpos) hx₂1 hx₂4 hx₂5
    hW hkFits hkeys ht.2.1 hSp' (by simpa [hx₂0, hx₂3, hx₂m] using hkeyRep)
    (by simpa [hx₂0, hx₂7, hx₂m] using htRep)
  rw [hg0, hg1]
  refine ⟨y, by simpa only [mGetCode, ExecWithin.seq_assoc] using
      (hpre.within.seq hy).mono (by simp only [mGetTimeBudget]; nlinarith),
    by simpa only [hx₂0, hx₂m] using hext, ?_, ?_⟩
  · simp only [mGetSpaceBudget]; rw [hx₂0] at hsp; nlinarith
  · rw [← MapAVL.Ordered.get_eq_mapLookup hord key ht.1]; exact hopt

end MapGet

end Cslib.Computability.CostedIR
