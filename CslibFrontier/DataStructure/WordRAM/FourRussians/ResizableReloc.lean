/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.FourRussians.ResizableLower
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp

/-!
# Zero-Base Relocated Lowering & Table-Initialization Prefix (`ResizableReloc`)

Provides the zero-base relocated embedding (`relocEmbRMixed`) and its projection/right-inverse API
(`unrelocRData`, `unrelocRData_relocEmbRMixed`, `relocEmbRMixed_unreloc`, `unrelocRData_bounded`,
`unreloc_mem_agree`), relocated compiler (`compileMixedRCodeReloc`), shared table-initialization
prefix (`wrapRInitPrefixBody`), width-blindness lemmas, relocated deterministic and distributional
lowering theorems (`compileMixedRCodeReloc_demonicExec`, `compileMixedRCodeReloc_execRCodeDist`),
and the initialization prefix demonic certificate (`wrapRInitPrefixBody_demonicExec`) on top of
`CslibFrontier.DataStructure.WordRAM.FourRussians.ResizableLower`.

## Main definitions

* `Cslib.DataStructure.WordRAM.FourRussians.relocEmbRMixed`: zero-base relocated `RData` embedding
  inserting `tabMem` in `[0, len)` and shifting `[0, frontier)` upward by `len`.
* `Cslib.DataStructure.WordRAM.FourRussians.unrelocRData`: project zero-base relocated `RData` back
  to caller registers and unshifted memory addresses by subtracting `len`.
* `Cslib.DataStructure.WordRAM.FourRussians.compileMixedRCodeReloc`: relocated uncapped `RCode`
  compiler shifting loads, stores, and `grow` offsets above `[0, len)`.
* `Cslib.DataStructure.WordRAM.FourRussians.wrapRInitPrefixBody`: shared initialization prefix
  computing `(tableWords, scrWords)`, growing zeroed workspace, building the lookup bank, shrinking
  scratch, and resetting auxiliary registers.

## Main results

* `Cslib.DataStructure.WordRAM.FourRussians.relocEmbRMixed_injective`,
  `Cslib.DataStructure.WordRAM.FourRussians.relocEmbRMixed_bounded`: injectivity and
  word-boundedness for `relocEmbRMixed`.
* `Cslib.DataStructure.WordRAM.FourRussians.unrelocRData_relocEmbRMixed`,
  `Cslib.DataStructure.WordRAM.FourRussians.relocEmbRMixed_unreloc`,
  `Cslib.DataStructure.WordRAM.FourRussians.unrelocRData_bounded`,
  `Cslib.DataStructure.WordRAM.FourRussians.unreloc_mem_agree`: left/right inverse, boundedness,
  and memory-agreement lifting for `unrelocRData` along `relocEmbRMixed`.
* `Cslib.DataStructure.WordRAM.FourRussians.compileMixedRCodeReloc_not_readsWidth`,
  `Cslib.DataStructure.WordRAM.FourRussians.wrapRInitPrefixBody_not_readsWidth`: width-blindness
  preservation for `compileMixedRCodeReloc` and `wrapRInitPrefixBody`.
* `Cslib.DataStructure.WordRAM.FourRussians.compileMixedRCodeReloc_demonicExec`,
  `Cslib.DataStructure.WordRAM.FourRussians.compileMixedRCodeReloc_execRCodeDist`: lower
  `RDemonicExec` and `ExecRCodeDist` along zero-base relocated compilation without write confinement
  hypotheses.
* `Cslib.DataStructure.WordRAM.FourRussians.wrapRInitPrefixBody_demonicExec`: full demonic
  execution certificate for `wrapRInitPrefixBody`.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.FourRussians Cslib.WordRAM.Resizable
open scoped ENNReal

section RelocEmbeddings

/-- Relocated zero-base `RData` embedding inserting `tabMem` into `[0, len)` and shifting `[0,
frontier)` upward by `len`. -/
@[expose] def relocEmbRMixed {qTab : ℕ} (B : BankSpec qTab) (r_ds mScr len w Lc Lf : ℕ)
    (tabMem : ℕ → ℕ) (x : RData r_ds) : RData (r_ds + subAuxCount qTab mScr) where
  regs := Fin.append x.regs (subAuxRegs B mScr 0 len w Lc Lf)
  mem := memInsert 0 len tabMem x.mem
  frontier := x.frontier + len

/-- `relocEmbRMixed` is injective. -/
theorem relocEmbRMixed_injective {qTab : ℕ} (B : BankSpec qTab)
    (r_ds mScr len w Lc Lf : ℕ) (tabMem : ℕ → ℕ) :
    Function.Injective (relocEmbRMixed B r_ds mScr len w Lc Lf tabMem) := fun _ _ h =>
  RData.ext (funext fun i => by
    simpa only [relocEmbRMixed, Fin.append_left] using
      congrFun (congrArg RData.regs h) (Fin.castAdd _ i))
    (memInsert_injective 0 len tabMem (congrArg RData.mem h))
    (Nat.add_right_cancel (congrArg RData.frontier h))

/-- `relocEmbRMixed` commutes with updating an original register. -/
theorem relocEmbRMixed_set {qTab : ℕ} (B : BankSpec qTab)
    (r_ds mScr len w Lc Lf : ℕ) (tabMem : ℕ → ℕ) (x : RData r_ds) (i : Fin r_ds) (v : ℕ) :
    relocEmbRMixed B r_ds mScr len w Lc Lf tabMem (x.set i v) =
      (relocEmbRMixed B r_ds mScr len w Lc Lf tabMem x).set (Fin.castAdd _ i) v :=
  RData.ext (congrArg Data.regs (embedData_set (subAuxRegs B mScr 0 len w Lc Lf) x.toData i v))
    rfl rfl

/-- Boundedness of `relocEmbRMixed` when `tabMem` fits on `[0, len)` and `x.frontier + len` fits. -/
theorem relocEmbRMixed_bounded {qTab : ℕ} (B : BankSpec qTab)
    {r_ds mScr len w Lc Lf : ℕ} (hok : (B.bank 0 w Lc Lf).Ok w) (hLc : Fits w Lc)
    (hLf : Fits w Lf) {tabMem : ℕ → ℕ}
    (htab_bd : ∀ a < len, Fits w (tabMem a)) {x : RData r_ds} (hx : x.Bounded w)
    (hfr : Fits w (x.frontier + len)) :
    (relocEmbRMixed B r_ds mScr len w Lc Lf tabMem x).Bounded w := by
  have hlen : Fits w len := by fits
  have hbd := subAuxRegs_bounded (r_ds := r_ds) (mScr := mScr) (tabBase := 0) (space' := len)
    hok hLc hLf (by simpa only [Nat.zero_add] using hlen) hx.1
  refine ⟨⟨hbd.1, fun a => ?_⟩, hfr, fun a ha => ?_⟩
  · dsimp only [RData.toData, relocEmbRMixed, memInsert]
    split_ifs with h0 hl
    · omega
    · exact htab_bd a (by omega)
    · exact hx.mem_fits (a - len)
  · simp only [relocEmbRMixed] at ha ⊢
    simp only [memInsert, show ¬(a < 0) by omega, show ¬(a < 0 + len) by omega, ↓reduceIte]
    exact hx.zero_above (by omega)

/-- Project zero-base relocated `RData` back to caller registers and unshifted memory. -/
@[expose] def unrelocRData (r_ds : ℕ) {nAux : ℕ} (len : ℕ) (x : RData (r_ds + nAux)) :
    RData r_ds where
  regs := x.regs ∘ Fin.castAdd nAux
  mem := fun a => x.mem (a + len)
  frontier := x.frontier - len

/-- Applying `unrelocRData` recovers the original `x` from `relocEmbRMixed`. -/
theorem unrelocRData_relocEmbRMixed {qTab r_ds mScr len w Lc Lf : ℕ}
    (B : BankSpec qTab) (tabMem : ℕ → ℕ) (x : RData r_ds) :
    unrelocRData r_ds len (relocEmbRMixed B r_ds mScr len w Lc Lf tabMem x) = x := by
  refine RData.ext (funext fun i => Fin.append_left _ _ i)
    (funext fun a => ?_) (Nat.add_sub_cancel _ _)
  dsimp only [unrelocRData, relocEmbRMixed]
  rw [← shiftAddr_ge (Nat.zero_le a), memInsert_shiftAddr]

/-- Re-embedding `unrelocRData r_ds len x` under `relocEmbRMixed` using `x.mem` recovers `x`. -/
theorem relocEmbRMixed_unreloc {qTab r_ds mScr len w Lc Lf : ℕ}
    (B : BankSpec qTab) {x : RData (r_ds + subAuxCount qTab mScr)} (hfr : len ≤ x.frontier)
    (haux : ∀ j, x.regs (Fin.natAdd r_ds j) = subAuxRegs B mScr 0 len w Lc Lf j) :
    relocEmbRMixed B r_ds mScr len w Lc Lf x.mem (unrelocRData r_ds len x) = x := by
  refine RData.ext (funext fun reg => Fin.addCases
      (fun i => by simp only [relocEmbRMixed, Fin.append_left, unrelocRData, Function.comp_apply])
      (fun j => by simp only [relocEmbRMixed, Fin.append_right, haux j]) reg) (funext fun a => ?_)
    (by
      dsimp only [relocEmbRMixed, unrelocRData]
      exact Nat.sub_add_cancel hfr)
  dsimp only [relocEmbRMixed, unrelocRData, memInsert]
  split_ifs with h0 hl
  · omega
  · rfl
  · exact congrArg x.mem (Nat.sub_add_cancel (by omega))

/-- `unrelocRData` preserves `RData.Bounded w`. -/
theorem unrelocRData_bounded {r_ds nAux len w : ℕ} {x : RData (r_ds + nAux)}
    (hx : x.Bounded w) : (unrelocRData r_ds len x).Bounded w :=
  ⟨⟨fun i => hx.regs_fits _, fun a => hx.mem_fits (a + len)⟩,
    show x.frontier - len < 2 ^ w by fits [hx.frontier_fits],
    fun a ha => hx.zero_above (a := a + len) (by
      simp only [unrelocRData] at ha
      omega)⟩

/-- Lift `0 ≤ a < x.frontier` memory preservation along `unrelocRData`. -/
theorem unreloc_mem_agree {r_ds nAux tabW : ℕ} {x x' : RData (r_ds + nAux)}
    (hm : ∀ a, 0 ≤ a → a < x.frontier → x'.mem a = x.mem a) :
    ∀ a, 0 ≤ a → a < (unrelocRData r_ds tabW x).frontier →
      (unrelocRData r_ds tabW x').mem a = (unrelocRData r_ds tabW x).mem a :=
  fun a _ ha => hm (a + tabW) (Nat.zero_le _) (by
    dsimp only [unrelocRData] at ha
    omega)

end RelocEmbeddings

section RelocWrappersAndWidth

private def compileMixedROpReloc {F : MixedOpFamily} {r_ds qTab nScr mScr : ℕ}
    {lc lf : Option ℕ} (hm : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (hm1 : 1 ≤ mScr) :
    Op (F.toBasis .standard lc lf) r_ds → Code .standard (r_ds + subAuxCount qTab mScr)
  | .load d a =>
    let rLen := subFrontierReg r_ds qTab mScr
    let s0 := subScrReg r_ds qTab mScr hm1 ⟨0, by omega⟩
    .seq (.op (.bin .add s0 (Fin.castAdd _ a) rLen))
      (.seq (.op (.load (Fin.castAdd _ d) s0)) (.op (.const s0 0)))
  | .store a s =>
    let rLen := subFrontierReg r_ds qTab mScr
    let s0 := subScrReg r_ds qTab mScr hm1 ⟨0, by omega⟩
    .seq (.op (.bin .add s0 (Fin.castAdd _ a) rLen))
      (.seq (.op (.store s0 (Fin.castAdd _ s))) (.op (.const s0 0)))
  | o => compileMixedSubOp hm emitOp o

/-- Compile uncapped `MixedOpFamily` `RCode` with zero-base relocation above `[0, len)` (storing
`len = tableWords` in `subFrontierReg`). -/
def compileMixedRCodeReloc {F : MixedOpFamily} {r_ds qTab nScr mScr : ℕ}
    (hm : nScr ≤ mScr) (hm1 : 1 ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (c : RCode (F.toBasis .standard none none) r_ds) :
    RCode .standard (r_ds + subAuxCount qTab mScr) :=
  let lift := Fin.castAdd (subAuxCount qTab mScr)
  let rLen := subFrontierReg r_ds qTab mScr
  expandRCodeWithGrow (fun o => RCode.ofCode (compileMixedROpReloc hm emitOp hm1 o))
    (fun d => .seq (.grow (lift d)) (.op (.bin .sub (lift d) (lift d) rLen))) lift c

/-- Shared `initCode` prefix: record `base = x₀.frontier` in `subBaseReg`, compute
`(tableWords, scrWords)`, grow zeroed `[base, base + extraWords)`, build the lookup table bank at
`base`, shrink away scratch `[base + tabW, base + extraWords)`, record `base + tabW` in
`subFrontierReg`, and zero all `mScr` scratch registers. -/
def wrapRInitPrefixBody (r_ds : ℕ) {qTab : ℕ} (B : BankSpec qTab) (mScr : ℕ)
    (hmB : B.buildScr ≤ mScr) :
    RCode .standard (r_ds + subAuxCount qTab mScr) :=
  let hm7 : 7 ≤ mScr := Nat.le_trans (by decide : 7 ≤ 16) ((Nat.le_add_left 16 _).trans hmB)
  let s0 := subScrReg r_ds qTab mScr hm7 ⟨0, by omega⟩
  let s1 := subScrReg r_ds qTab mScr hm7 ⟨1, by omega⟩
  let s2 := subScrReg r_ds qTab mScr hm7 ⟨2, by omega⟩
  let s3 := subScrReg r_ds qTab mScr hm7 ⟨3, by omega⟩
  let s4 := subScrReg r_ds qTab mScr hm7 ⟨4, by omega⟩
  let s5 := subScrReg r_ds qTab mScr hm7 ⟨5, by omega⟩
  let s6 := subScrReg r_ds qTab mScr hm7 ⟨6, by omega⟩
  let scr5 := fun j : Fin 5 => subScrReg r_ds qTab mScr hm7 ⟨j.val + 2, by omega⟩
  let rBase := subBaseReg r_ds qTab mScr
  let rFr := subFrontierReg r_ds qTab mScr
  let p1 := .seq (.seq (.grow rBase) .shrink)
    (RCode.ofCode (bankSpanCode B (subLcReg r_ds qTab mScr) (subLfReg r_ds qTab mScr)
      s0 rFr scr5))
  let p2 := .seq (.op (.bin .add s2 s0 rFr))
    ((growZeroCode s2 s0 s3 s4 s5 s6).mapSimulates Basis.Simulates.exactStandard)
  let p3 := .seq (RCode.ofCode (buildBankCode B (subEnvReg r_ds qTab mScr) rBase
      (subLcReg r_ds qTab mScr) (subLfReg r_ds qTab mScr) (subWReg r_ds qTab mScr)
      (subScrReg r_ds qTab mScr hmB)))
    ((shrinkCode rFr s0 s1 s2).mapSimulates Basis.Simulates.exactStandard)
  let p4 := .seq (.seq (.grow rFr) .shrink)
    (RCode.ofCode (clearRangeCode (r_ds + 5 + (4 * qTab + 1)) mScr (by
      dsimp only [subAuxCount]
      omega)))
  .seq p1 (.seq p2 (.seq p3 p4))

/-- Width-blindness preservation for `compileMixedRCodeReloc`. -/
theorem compileMixedRCodeReloc_not_readsWidth {F : MixedOpFamily}
    {r_ds qTab nScr mScr : ℕ} (hm : nScr ≤ mScr) (hm1 : 1 ≤ mScr)
    {emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r'}
    (hnw : ∀ {r'} env i rk rx dst scr, ¬(emitOp (r' := r') env i rk rx dst scr).ReadsWidth)
    {c : RCode (F.toBasis .standard none none) r_ds} (hc : ¬c.ReadsWidth) :
    ¬(compileMixedRCodeReloc hm hm1 emitOp c).ReadsWidth := by
  refine expandRCodeWithGrow_not_readsWidth (fun o ho => ?_) (fun _ => ?_) hc
  · cases o with
    | const | copy => exact id
    | load | store => rintro (h | h | h) <;> cases h
    | alu f _ _ =>
      cases f with
      | inl val =>
        exact fun h => ho (by
          change val = StandardOp.width at h
          exact h)
      | inr i =>
        rintro (h | h)
        · exact hnw _ i _ _ _ _ (by simpa only [RCode.readsWidth_ofCode] using h)
        · exact clearRangeCode_not_readsWidth _ _ _
            (by simpa only [RCode.readsWidth_ofCode] using h)
  · rintro (h | h) <;> cases h

/-- `wrapRInitPrefixBody` does not read the machine word width. -/
theorem wrapRInitPrefixBody_not_readsWidth {r_ds qTab : ℕ} (B : BankSpec qTab)
    (mScr : ℕ) (hmB : B.buildScr ≤ mScr) :
    ¬(wrapRInitPrefixBody r_ds B mScr hmB).ReadsWidth := by
  intro hr
  simp only [wrapRInitPrefixBody, RCode.ReadsWidth, RCode.readsWidth_ofCode] at hr
  rcases hr with ((h | h) | h) | (h | h) | (h | h) | ((h | h) | h)
  · cases h
  · cases h
  · exact bankSpanCode_not_readsWidth _ _ _ _ _ _ h
  · cases h
  · exact growZeroCode_not_readsWidth _ _ _ _ _ _ (RCode.readsWidth_of_mapSimulates _ h)
  · exact buildBankCode_not_readsWidth B _ _ _ _ _ _ h
  · exact shrinkCode_not_readsWidth _ _ _ _ (RCode.readsWidth_of_mapSimulates _ h)
  · cases h
  · cases h
  · exact clearRangeCode_not_readsWidth _ _ _ h

end RelocWrappersAndWidth

section RelocLowering

private theorem compileMixedRCodeReloc_cap_eq {F : MixedOpFamily} {r_ds qTab nScr mScr Lc Lf : ℕ}
    (hm : nScr ≤ mScr) (hm1 : 1 ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r') :
    ∀ c : RCode (F.toBasis .standard none none) r_ds,
      expandRCodeWithGrow
          (fun o => RCode.ofCode
            (compileMixedROpReloc (lc := some Lc) (lf := some Lf) hm emitOp hm1 o))
          (fun d => .seq (.grow (Fin.castAdd _ d))
            (.op (.bin .sub (Fin.castAdd _ d) (Fin.castAdd _ d) (subFrontierReg r_ds qTab mScr))))
          (Fin.castAdd _) (capMixedR Lc Lf c) =
        compileMixedRCodeReloc hm hm1 emitOp c
  | .skip | .grow _ | .shrink | .rand _ _ => rfl
  | .op (.const _ _) | .op (.copy _ _) | .op (.load _ _) | .op (.store _ _) => rfl
  | .op (.alu (.inl _) _ _) | .op (.alu (.inr _) _ _) => rfl
  | .seq c₁ c₂ =>
    congrArg₂ RCode.seq (compileMixedRCodeReloc_cap_eq hm hm1 emitOp c₁)
      (compileMixedRCodeReloc_cap_eq hm hm1 emitOp c₂)
  | .branch _ c₁ c₂ =>
    congrArg₂ (RCode.branch _) (compileMixedRCodeReloc_cap_eq hm hm1 emitOp c₁)
      (compileMixedRCodeReloc_cap_eq hm hm1 emitOp c₂)
  | .loop _ body => congrArg (RCode.loop _) (compileMixedRCodeReloc_cap_eq hm hm1 emitOp body)
  | .loopUntil _ body =>
    congrArg (RCode.loopUntil _) (compileMixedRCodeReloc_cap_eq hm hm1 emitOp body)

private theorem subRReloc_addr_bracket {qTab K nScr r_ds mScr w Lc Lf len L_peak : ℕ}
    (B : BankSpec qTab) (hm1 : 1 ≤ mScr) (tabMem : ℕ → ℕ) (x y : RData r_ds)
    (hx_fr : x.frontier ≤ L_peak) (hfit_pk : Fits w (L_peak + len)) (a : Fin r_ds)
    (ha : x.regs a < x.frontier) (hy_fr : y.frontier = x.frontier)
    (op2 : Code .standard (r_ds + subAuxCount qTab mScr))
    (h2 : ExecBounded (B := .standard) w (x.frontier + len) op2
      ((relocEmbRMixed B r_ds mScr len w Lc Lf tabMem x).toData.set
        (subScrReg r_ds qTab mScr hm1 ⟨0, by omega⟩) (x.regs a + len))
      ((relocEmbRMixed B r_ds mScr len w Lc Lf tabMem y).toData.set
        (subScrReg r_ds qTab mScr hm1 ⟨0, by omega⟩) (x.regs a + len)) 1) :
    RDemonicExec (B := .standard) w (L_peak + len)
      (RCode.ofCode (.seq (.op (.bin .add (subScrReg r_ds qTab mScr hm1 ⟨0, by omega⟩)
          (Fin.castAdd _ a) (subFrontierReg r_ds qTab mScr)))
        (.seq op2 (.op (.const (subScrReg r_ds qTab mScr hm1 ⟨0, by omega⟩) 0)))))
      (relocEmbRMixed B r_ds mScr len w Lc Lf tabMem x) (max 3 (K + nScr))
      (· = relocEmbRMixed B r_ds mScr len w Lc Lf tabMem y) := by
  let s0 := subScrReg r_ds qTab mScr hm1 ⟨0, by omega⟩
  let emb := relocEmbRMixed B r_ds mScr len w Lc Lf tabMem
  have hs0_fr : (emb x).regs (subFrontierReg r_ds qTab mScr) = len :=
    (congrArg (Fin.append x.regs (subAuxRegs B mScr 0 len w Lc Lf))
      (Fin.ext rfl : subFrontierReg r_ds qTab mScr = Fin.natAdd r_ds ⟨4, by
        dsimp only [subAuxCount]
        omega⟩)).trans ((Fin.append_right _ _ _).trans (Nat.zero_add len))
  have hfit_a : Fits w (x.regs a + len) := by fits
  have e1 : ExecBounded (B := .standard) w (x.frontier + len)
      (.op (.bin .add s0 (Fin.castAdd _ a) (subFrontierReg r_ds qTab mScr)))
      (emb x).toData ((emb x).toData.set s0 (x.regs a + len)) 1 :=
    ExecBounded.op trivial (by
      change (some ((emb x).regs (Fin.castAdd _ a) + (emb x).regs (subFrontierReg r_ds qTab mScr))
        >>= Data.put w (emb x).toData s0) = _
      rw [show (emb x).regs (Fin.castAdd _ a) = x.regs a from Fin.append_left _ _ _, hs0_fr]
      simp only [Bind.bind, Option.bind, Data.put, hfit_a, ↓reduceIte])
  have hs0_y : (emb y).toData.regs s0 = 0 :=
    (congrArg (Fin.append y.regs (subAuxRegs B mScr 0 len w Lc Lf))
      (Fin.ext (Nat.add_assoc r_ds 5 (4 * qTab + 1)) :
        s0 = Fin.natAdd r_ds ⟨5 + (4 * qTab + 1), by
          dsimp only [subAuxCount]
          omega⟩)).trans ((Fin.append_right _ _ _).trans (subAuxRegs_of_ge B le_rfl))
  have heq : ((emb y).toData.set s0 (x.regs a + len)).set s0 0 = (emb y).toData := by
    rw [Data.set_set, ← hs0_y, Data.set_eq_self]
  have e3 : ExecBounded (B := .standard) w (x.frontier + len) (.op (.const s0 0))
      ((emb y).toData.set s0 (x.regs a + len)) (emb y).toData 1 := by
    have e3' := ExecBounded.const (B := .standard) (w := w) (L := x.frontier + len)
      (x := (emb y).toData.set s0 (x.regs a + len)) (d := s0) (fits_zero w)
    rwa [heq] at e3'
  exact (RDemonicExec.of_execBounded (Nat.add_le_add_right hx_fr len) le_rfl
    (e1.seq (h2.seq e3))).mono (by omega)
    fun _ h => h.trans (RData.ext rfl rfl (congrArg (· + len) hy_fr.symm))

private theorem subRReloc_load_demonic {qTab K nScr r_ds mScr w Lc Lf len L_peak : ℕ}
    (B : BankSpec qTab) (hm1 : 1 ≤ mScr) (tabMem : ℕ → ℕ) (x : RData r_ds)
    (hx_fr : x.frontier ≤ L_peak) (hfit_pk : Fits w (L_peak + len)) (d a : Fin r_ds)
    (ha : x.regs a < x.frontier) :
    RDemonicExec (B := .standard) w (L_peak + len)
      (RCode.ofCode (.seq (.op (.bin .add (subScrReg r_ds qTab mScr hm1 ⟨0, by omega⟩)
          (Fin.castAdd _ a) (subFrontierReg r_ds qTab mScr)))
        (.seq (.op (.load (Fin.castAdd _ d) (subScrReg r_ds qTab mScr hm1 ⟨0, by omega⟩)))
          (.op (.const (subScrReg r_ds qTab mScr hm1 ⟨0, by omega⟩) 0)))))
      (relocEmbRMixed B r_ds mScr len w Lc Lf tabMem x) (max 3 (K + nScr))
      (· = relocEmbRMixed B r_ds mScr len w Lc Lf tabMem (x.set d (x.mem (x.regs a)))) := by
  let emb := relocEmbRMixed B r_ds mScr len w Lc Lf tabMem
  let s0 := subScrReg r_ds qTab mScr hm1 ⟨0, by omega⟩
  refine subRReloc_addr_bracket (K := K) (nScr := nScr) B hm1 tabMem x
    (x.set d (x.mem (x.regs a))) hx_fr hfit_pk a ha rfl _ ?_
  have hld : ((emb x).toData.set s0 (x.regs a + len)).mem
      (((emb x).toData.set s0 (x.regs a + len)).regs s0) = x.mem (x.regs a) := by
    simp only [Data.set_regs, Function.update_self, Data.set_mem, emb, relocEmbRMixed]
    exact (congrArg (memInsert 0 len tabMem x.mem) (shiftAddr_ge (Nat.zero_le _)).symm).trans
      (memInsert_shiftAddr 0 len tabMem x.mem (x.regs a))
  have hcomm : ((emb x).toData.set s0 (x.regs a + len)).set (Fin.castAdd _ d) (x.mem (x.regs a)) =
      (emb (x.set d (x.mem (x.regs a)))).toData.set s0 (x.regs a + len) := by
    rw [show (emb (x.set d (x.mem (x.regs a)))).toData =
        (emb x).toData.set (Fin.castAdd _ d) (x.mem (x.regs a)) from
        congrArg RData.toData (relocEmbRMixed_set B r_ds mScr len w Lc Lf tabMem x d _)]
    exact Data.ext (Function.update_comm (subScr_ne_left hm1 ⟨0, by omega⟩ d) _ _ _) rfl
  exact hcomm ▸ hld ▸ ExecBounded.load (by
    rw [Data.set_regs, Function.update_self]
    omega)

private theorem subRReloc_store_demonic {qTab K nScr r_ds mScr w Lc Lf len L_peak : ℕ}
    (B : BankSpec qTab) (hm1 : 1 ≤ mScr) (tabMem : ℕ → ℕ) (x : RData r_ds)
    (hx_fr : x.frontier ≤ L_peak) (hfit_pk : Fits w (L_peak + len)) (a s : Fin r_ds)
    (ha : x.regs a < x.frontier) :
    RDemonicExec (B := .standard) w (L_peak + len)
      (RCode.ofCode (.seq (.op (.bin .add (subScrReg r_ds qTab mScr hm1 ⟨0, by omega⟩)
          (Fin.castAdd _ a) (subFrontierReg r_ds qTab mScr)))
        (.seq (.op (.store (subScrReg r_ds qTab mScr hm1 ⟨0, by omega⟩) (Fin.castAdd _ s)))
          (.op (.const (subScrReg r_ds qTab mScr hm1 ⟨0, by omega⟩) 0)))))
      (relocEmbRMixed B r_ds mScr len w Lc Lf tabMem x) (max 3 (K + nScr))
      (· = relocEmbRMixed B r_ds mScr len w Lc Lf tabMem
        ⟨x.regs, Function.update x.mem (x.regs a) (x.regs s), x.frontier⟩) := by
  let emb := relocEmbRMixed B r_ds mScr len w Lc Lf tabMem
  let s0 := subScrReg r_ds qTab mScr hm1 ⟨0, by omega⟩
  refine subRReloc_addr_bracket (K := K) (nScr := nScr) B hm1 tabMem x
    ⟨x.regs, Function.update x.mem (x.regs a) (x.regs s), x.frontier⟩ hx_fr hfit_pk a ha rfl _ ?_
  have hs_eq : ((emb x).toData.set s0 (x.regs a + len)).regs (Fin.castAdd _ s) = x.regs s := by
    dsimp only [Data.set_regs, emb, relocEmbRMixed, RData.toData]
    rw [Function.update_of_ne (subScr_ne_left hm1 ⟨0, by omega⟩ s).symm, Fin.append_left]
  have ha_eq : ((emb x).toData.set s0 (x.regs a + len)).regs s0 = x.regs a + len :=
    Function.update_self _ _ _
  have hwr : ((emb x).toData.set s0 (x.regs a + len)).write (x.regs a + len) (x.regs s) =
      (emb ⟨x.regs, Function.update x.mem (x.regs a) (x.regs s), x.frontier⟩).toData.set s0
        (x.regs a + len) := by
    refine Data.ext rfl ?_
    dsimp only [Data.write_mem, Data.set_mem, emb, relocEmbRMixed, RData.toData]
    rw [← shiftAddr_ge (Nat.zero_le (x.regs a)), memInsert_update_shiftAddr]
  rw [← hwr]
  simpa only [ha_eq, hs_eq] using ExecBounded.store (w := w) (L := x.frontier + len)
    (x := (emb x).toData.set s0 (x.regs a + len)) (a := s0) (s := Fin.castAdd _ s) (by
      rw [ha_eq]
      omega)

private theorem relocEmbRMixed_rep {qTab r_ds mScr len w Lc Lf : ℕ} (B : BankSpec qTab)
    {tabMem : ℕ → ℕ} (x : RData r_ds) (hrep : (B.bank 0 w Lc Lf).Rep tabMem)
    (hlen_ge : B.tableWords Lc Lf ≤ len) :
    (B.bank 0 w Lc Lf).Rep (relocEmbRMixed B r_ds mScr len w Lc Lf tabMem x).mem := by
  intro t k arg hk
  dsimp only [BankSpec.bank] at hk
  have hlt := prefixIndex_lt hk arg.isLt
  have ha2 : 0 + B.tableOffset Lc Lf t + prefixIndex k arg.val < len := by
    have h1 := B.tableOffset_add_le Lc Lf t
    have h2 : prefixIndex k arg.val < 2 ^ (B.cap Lc Lf t + 1) := hlt
    omega
  have hmem : (relocEmbRMixed B r_ds mScr len w Lc Lf tabMem x).mem
      (0 + B.tableOffset Lc Lf t + prefixIndex k arg.val) =
      tabMem (0 + B.tableOffset Lc Lf t + prefixIndex k arg.val) :=
    memInsert_tab tabMem x.mem (Nat.zero_le _) (ha2.trans_eq (Nat.zero_add len).symm)
  simpa only [BankSpec.bank, TableBank.Rep, StorageBackend.wordAligned_read, hmem] using
    hrep t k arg hk

private theorem subRRelocStep_demonic {F : MixedOpFamily} {qTab nScr K aMax w₀ r_ds w
    Lc Lf len L_peak : ℕ} (L : MixedSubLower F qTab nScr K aMax w₀) {mScr : ℕ}
    (hm : nScr ≤ mScr) (hm1 : 1 ≤ mScr) (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank 0 w Lc Lf).Ok w) (hflc : Fits w Lc)
    (hflf : Fits w Lf) {tabMem : ℕ → ℕ} (hrep : (L.B.bank 0 w Lc Lf).Rep tabMem)
    (htab_bd : ∀ a < len, Fits w (tabMem a)) (hlen_ge : L.B.tableWords Lc Lf ≤ len)
    (hfit_pk : Fits w (L_peak + len))
    {o : Op (F.toBasis .standard (some Lc) (some Lf)) r_ds} {x y : RData r_ds}
    (hx_fr : x.frontier ≤ L_peak) (hx : x.Bounded w) (ho : evalResizable w o x = some y) :
    y.Bounded w ∧ RDemonicExec w (L_peak + len)
      (RCode.ofCode (compileMixedROpReloc hm L.emitOp hm1 o))
      (relocEmbRMixed L.B r_ds mScr len w Lc Lf tabMem x) (max 3 (K + nScr))
      (· = relocEmbRMixed L.B r_ds mScr len w Lc Lf tabMem y) := by
  let emb := relocEmbRMixed L.B r_ds mScr len w Lc Lf tabMem
  have hfr_pk : (emb x).frontier ≤ L_peak + len := Nat.add_le_add_right hx_fr len
  have hx_bd := relocEmbRMixed_bounded (mScr := mScr) L.B hok hflc hflf htab_bd hx
    (hfit_pk.of_le hfr_pk)
  refine ⟨hx.evalResizable ho, ?_⟩
  cases o with
  | const d v =>
    rcases Option.ite_none_right_eq_some.mp ho with ⟨hf, ⟨⟩⟩
    exact (RDemonicExec.op (y := emb (x.set d v)) hfr_pk (by
      simp only [evalResizable, RData.put, hf, ↓reduceIte, emb, relocEmbRMixed_set]) rfl).mono
      (by omega) fun _ h => h.symm
  | copy d s =>
    obtain rfl := Option.some.inj ho
    exact (RDemonicExec.op (y := emb (x.set d (x.regs s))) hfr_pk (by
      simp only [evalResizable, emb, relocEmbRMixed, Fin.append_left, relocEmbRMixed_set])
      rfl).mono (by omega) fun _ h => h.symm
  | load d a =>
    rcases Option.ite_none_right_eq_some.mp ho with ⟨ha, ⟨⟩⟩
    exact subRReloc_load_demonic L.B hm1 tabMem x hx_fr hfit_pk d a ha
  | store a s =>
    rcases Option.ite_none_right_eq_some.mp ho with ⟨ha, ⟨⟩⟩
    exact subRReloc_store_demonic L.B hm1 tabMem x hx_fr hfit_pk a s ha
  | alu f d args =>
    obtain ⟨v, hfv, hput⟩ := Option.bind_eq_some_iff.mp ho
    rcases Option.ite_none_right_eq_some.mp hput with ⟨hf, ⟨⟩⟩
    cases f with
    | inl f =>
      exact (RDemonicExec.op (y := emb (x.set d v)) hfr_pk (alu_inl_eval_embed
        (subAuxRegs L.B mScr 0 len w Lc Lf) hfv hf) rfl).mono (by omega) fun _ h => h.symm
    | inr i =>
      exact (subRStep_alu_inr hm haw hok i d args x (emb x) rfl
        (relocEmbRMixed_rep L.B x hrep hlen_ge) hx_bd.1
        (Nat.zero_add _ ▸ hlen_ge.trans (Nat.le_add_left len x.frontier)) hfr_pk hfv).mono
        (by omega) fun _ h => h.trans (RData.ext rfl rfl rfl)

private theorem subRRelocGrow_demonic {qTab K nScr r_ds mScr w Lc Lf len L_peak : ℕ}
    (B : BankSpec qTab) (tabMem : ℕ → ℕ) (hfit_pk : Fits w (L_peak + len)) (dst : Fin r_ds)
    (x : RData r_ds) (hx_fr : x.frontier + 1 ≤ L_peak) (hfit : Fits w (x.frontier + 1))
    (hx : x.Bounded w) :
    RDemonicExec (B := .standard) w (L_peak + len)
      (.seq (.grow (Fin.castAdd _ dst))
        (.op (.bin .sub (Fin.castAdd _ dst) (Fin.castAdd _ dst) (subFrontierReg r_ds qTab mScr))))
      (relocEmbRMixed B r_ds mScr len w Lc Lf tabMem x) (max 3 (K + nScr)) fun y' => ∃ mem₀,
        DemonicGrow w x.frontier 1 x.mem mem₀ ∧
        y' = relocEmbRMixed B r_ds mScr len w Lc Lf tabMem
          ⟨Function.update x.regs dst x.frontier, mem₀, x.frontier + 1⟩ ∧
        (⟨Function.update x.regs dst x.frontier, mem₀, x.frontier + 1⟩ : RData r_ds).Bounded w := by
  let emb := relocEmbRMixed B r_ds mScr len w Lc Lf tabMem
  let lift : Fin r_ds → Fin (r_ds + subAuxCount qTab mScr) := Fin.castAdd _
  let rLen := subFrontierReg r_ds qTab mScr
  have hfr' : (emb x).frontier + 1 ≤ L_peak + len := by
    dsimp only [emb, relocEmbRMixed]
    omega
  refine (RDemonicExec.seq (RDemonicExec.grow hfr' (hfr'.trans_lt hfit_pk) fun mem'' hg => by
    obtain ⟨mem₀, hg₀, rfl⟩ := demonicGrow_memInsert (Nat.zero_le x.frontier)
      (by simpa only [emb, relocEmbRMixed, shiftAddr_ge (Nat.zero_le x.frontier)] using hg)
    let x1 : RData (r_ds + subAuxCount qTab mScr) :=
      ⟨Function.update (emb x).regs (lift dst) (x.frontier + len),
        memInsert 0 len tabMem mem₀, x.frontier + len + 1⟩
    have hne : lift dst ≠ rLen := Fin.castAdd_ne_natAdd dst ⟨4, by
      dsimp only [subAuxCount]
      omega⟩
    have hlen_r : x1.regs rLen = len := by
      dsimp only [x1, emb, relocEmbRMixed]
      rw [Function.update_of_ne hne.symm, show rLen = Fin.natAdd r_ds ⟨4, by
        dsimp only [subAuxCount]
        omega⟩ from rfl, Fin.append_right]
      exact Nat.zero_add len
    have hx1_eq : x1.set (lift dst) x.frontier =
        emb ⟨Function.update x.regs dst x.frontier, mem₀, x.frontier + 1⟩ := by
      have h1 : x1.set (lift dst) x.frontier =
          (emb ⟨x.regs, mem₀, x.frontier + 1⟩).set (lift dst) x.frontier := by
        refine RData.ext ?_ rfl (by
          dsimp only [x1, emb, relocEmbRMixed, RData.set]
          omega)
        dsimp only [x1, emb, relocEmbRMixed, RData.set]
        exact Function.update_idem _ _ _
      exact h1.trans (relocEmbRMixed_set B r_ds mScr len w Lc Lf tabMem
        ⟨x.regs, mem₀, x.frontier + 1⟩ dst x.frontier).symm
    have hsub : evalResizable (B := .standard) w (.alu (.bin .sub) (lift dst) ![lift dst, rLen])
        x1 = some (x1.set (lift dst) x.frontier) := by
      change (some (x1.regs (lift dst) - x1.regs rLen) >>= RData.put w x1 (lift dst)) = _
      rw [show x1.regs (lift dst) = x.frontier + len from Function.update_self _ _ _, hlen_r,
        Nat.add_sub_cancel]
      simp only [Bind.bind, Option.bind, RData.put, hx.frontier_fits, ↓reduceIte]
    exact RDemonicExec.op hfr' (hsub.trans (congrArg some hx1_eq))
      ⟨mem₀, hg₀, rfl, hx.grow hfit hg₀⟩) fun _ => id).mono (by omega) fun _ => id

private theorem relocEmbRMixed_shrink_step {qTab r_ds mScr len w Lc Lf : ℕ} (B : BankSpec qTab)
    (tabMem : ℕ → ℕ) {z : RData r_ds} (h1 : 1 ≤ z.frontier) (hz : z.Bounded w) :
    1 ≤ (relocEmbRMixed B r_ds mScr len w Lc Lf tabMem z).frontier ∧
      ⟨(relocEmbRMixed B r_ds mScr len w Lc Lf tabMem z).regs,
        clear (relocEmbRMixed B r_ds mScr len w Lc Lf tabMem z).mem
          ((relocEmbRMixed B r_ds mScr len w Lc Lf tabMem z).frontier - 1) 1,
        (relocEmbRMixed B r_ds mScr len w Lc Lf tabMem z).frontier - 1⟩ =
        relocEmbRMixed B r_ds mScr len w Lc Lf tabMem
          ⟨z.regs, clear z.mem (z.frontier - 1) 1, z.frontier - 1⟩ ∧
      (⟨z.regs, clear z.mem (z.frontier - 1) 1, z.frontier - 1⟩ : RData r_ds).Bounded w :=
  ⟨Nat.le_add_right_of_le h1, RData.ext rfl (by
    dsimp only [relocEmbRMixed]
    rw [← shiftAddr_ge (Nat.zero_le _), memInsert_clear_top tabMem z.mem h1])
    (Nat.sub_add_comm h1), hz.shrink h1⟩

/-- Relocated zero-base compilation lowers `RDemonicExec` without write confinement hypotheses
because every load and store is shifted upward above `[0, len)`. -/
theorem compileMixedRCodeReloc_demonicExec {F : MixedOpFamily} {qTab nScr K aMax w₀
    r_ds w Lc Lf len L_peak : ℕ} (L : MixedSubLower F qTab nScr K aMax w₀) {mScr : ℕ}
    (hm : nScr ≤ mScr) (hm1 : 1 ≤ mScr) (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank 0 w Lc Lf).Ok w) (hflc : Fits w Lc)
    (hflf : Fits w Lf) {tabMem : ℕ → ℕ}
    (hrep : (L.B.bank 0 w Lc Lf).Rep tabMem) (htab_bd : ∀ a < len, Fits w (tabMem a))
    (hlen_ge : L.B.tableWords Lc Lf ≤ len) (hfit_pk : Fits w (L_peak + len))
    {c : RCode (F.toBasis .standard none none) r_ds} {x : RData r_ds} {T : ℕ}
    {P : RData r_ds → Prop} (hx : x.Bounded w)
    (h : RDemonicExec w L_peak (capMixedR Lc Lf c) x T P) :
    RDemonicExec w (L_peak + len) (compileMixedRCodeReloc hm hm1 L.emitOp c)
      (relocEmbRMixed L.B r_ds mScr len w Lc Lf tabMem x) (max 3 (K + nScr) * T) fun y' =>
        ∃ y, y' = relocEmbRMixed L.B r_ds mScr len w Lc Lf tabMem y ∧ P y ∧ y.Bounded w := by
  rw [← compileMixedRCodeReloc_cap_eq hm hm1 L.emitOp c]
  exact expandRCodeWithGrow_demonicExec_if (relocEmbRMixed L.B r_ds mScr len w Lc Lf tabMem)
    (fun z => z.Bounded w) (fun _ => True) True (by omega : 1 ≤ max 3 (K + nScr))
    (fun _ hle => Nat.add_le_add_right hle len)
    (fun t z => by
      cases t <;>
        simp only [Cond.rename, Cond.Holds, relocEmbRMixed, RData.toData, Fin.append_left])
    (fun _ _ _ _ hfr hz ho => subRRelocStep_demonic L hm hm1 haw hok hflc hflf hrep
      htab_bd hlen_ge hfit_pk hfr hz ho)
    (subRRelocGrow_demonic L.B tabMem hfit_pk)
    (fun _ _ _ h1 hz => relocEmbRMixed_shrink_step L.B tabMem h1 hz)
    (RCode.allOps_true _) (Or.inl trivial) h hx

/-- Relocated zero-base compilation lowers `ExecRCodeDist` without write confinement hypotheses
because every load and store is shifted upward above `[0, len)`. -/
theorem compileMixedRCodeReloc_execRCodeDist {F : MixedOpFamily} {qTab nScr K aMax w₀
    r_ds w Lc Lf len L_peak : ℕ} (L : MixedSubLower F qTab nScr K aMax w₀) {mScr : ℕ}
    (hm : nScr ≤ mScr) (hm1 : 1 ≤ mScr) (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank 0 w Lc Lf).Ok w) (hflc : Fits w Lc)
    (hflf : Fits w Lf) {tabMem : ℕ → ℕ}
    (hrep : (L.B.bank 0 w Lc Lf).Rep tabMem) (htab_bd : ∀ a < len, Fits w (tabMem a))
    (hlen_ge : L.B.tableWords Lc Lf ≤ len) (hfit_pk : Fits w (L_peak + len))
    {c : RCode (F.toBasis .standard none none) r_ds} {x : RData r_ds} {μ : PMF (RData r_ds)}
    {T : ℝ≥0∞} (hx : x.Bounded w)
    (h : ExecRCodeDist w (capMixedR Lc Lf c) x μ T L_peak) :
    ExecRCodeDist w (compileMixedRCodeReloc hm hm1 L.emitOp c)
        (relocEmbRMixed L.B r_ds mScr len w Lc Lf tabMem x)
        (μ.map (relocEmbRMixed L.B r_ds mScr len w Lc Lf tabMem))
        ((max 3 (K + nScr) : ℕ) * T) (L_peak + len) ∧ ∀ y ∈ μ.support, y.Bounded w := by
  rw [← compileMixedRCodeReloc_cap_eq hm hm1 L.emitOp c]
  exact expandRCodeWithGrow_execRCodeDist_if (L_peak' := L_peak + len)
    (relocEmbRMixed L.B r_ds mScr len w Lc Lf tabMem)
    (relocEmbRMixed_injective L.B r_ds mScr len w Lc Lf tabMem)
    (fun z => z.Bounded w) (fun _ => True) True (by omega : 1 ≤ max 3 (K + nScr))
    (fun _ hle => Nat.add_le_add_right hle len)
    (relocEmbRMixed_set L.B r_ds mScr len w Lc Lf tabMem)
    (fun _ _ _ _ hz hv => hz.set (Fits.of_le (hz.regs_fits _) hv))
    (fun _ _ _ _ hfr hz ho => subRRelocStep_demonic L hm hm1 haw hok hflc hflf hrep
      htab_bd hlen_ge hfit_pk hfr hz ho)
    (subRRelocGrow_demonic L.B tabMem hfit_pk)
    (fun _ _ _ h1 hz => relocEmbRMixed_shrink_step L.B tabMem h1 hz)
    (RCode.allOps_true _) (Or.inl trivial) h hx

end RelocLowering

section WrapRInit

private structure WrapInitMid {r_ds qTab : ℕ} (mScr w base Lc Lf : ℕ)
    (initRegs : Fin r_ds → ℕ) (x : RData (r_ds + subAuxCount qTab mScr)) : Prop where
  bounded : x.Bounded w
  baseEq : x.regs (subBaseReg r_ds qTab mScr) = base
  lcEq : x.regs (subLcReg r_ds qTab mScr) = Lc
  lfEq : x.regs (subLfReg r_ds qTab mScr) = Lf
  wEq : x.regs (subWReg r_ds qTab mScr) = w
  leftEq : ∀ i : Fin r_ds, x.regs (Fin.castAdd (subAuxCount qTab mScr) i) = initRegs i

private theorem wrap_mid_pres {r_ds qTab mScr w base Lc Lf : ℕ}
    {initRegs : Fin r_ds → ℕ} {x y : RData (r_ds + subAuxCount qTab mScr)}
    (hy_bd : y.Bounded w) (hm : WrapInitMid mScr w base Lc Lf initRegs x)
    (hpres : ∀ reg : Fin (r_ds + subAuxCount qTab mScr),
      reg.val < r_ds + 4 → y.regs reg = x.regs reg) :
    WrapInitMid mScr w base Lc Lf initRegs y :=
  ⟨hy_bd, (hpres _ (Nat.add_lt_add_left (by decide) r_ds)).trans hm.baseEq,
    (hpres _ (Nat.lt_add_of_pos_right (by decide))).trans hm.lcEq,
    (hpres _ (Nat.add_lt_add_left (by decide) r_ds)).trans hm.lfEq,
    (hpres _ (Nat.add_lt_add_left (by decide) r_ds)).trans hm.wEq,
    fun i => (hpres _ (Nat.lt_add_right 4 i.isLt)).trans (hm.leftEq i)⟩

private theorem rdemonic_post_bounded {B : Basis} {r w L_peak T : ℕ} {c : RCode B r}
    {x : RData r} {P : RData r → Prop} (h : RDemonicExec w L_peak c x T P) :
    x.Bounded w → RDemonicExec w L_peak c x T fun y => P y ∧ y.Bounded w := by
  induction h with
  | skip hL hp => exact fun hx => .skip hL ⟨hp, hx⟩
  | op hL he hp => exact fun hx => .op hL he ⟨hp, hx.evalResizable he⟩
  | grow hL hf hp => exact fun hx => .grow hL hf fun m hm => ⟨hp m hm, hx.grow hf hm⟩
  | shrink hL hk hp => exact fun hx => .shrink hL hk ⟨hp, hx.shrink hk⟩
  | seq _ _ ih₁ ih₂ => exact fun hx => (ih₁ hx).seq fun y ⟨hy, hyb⟩ => ih₂ y hy hyb
  | branch_pos hc _ ih => exact fun hx => .branch_pos hc (ih hx)
  | branch_neg hc _ ih => exact fun hx => .branch_neg hc (ih hx)
  | loop_exit hL hc hp => exact fun hx => .loop_exit hL hc ⟨hp, hx⟩
  | loop_iter hc _ _ ihb ihl =>
    exact fun hx => .loop_iter hc (ihb hx) fun y ⟨hy, hyb⟩ => ihl y hy hyb
  | loopUntil_exit hL hc hp => exact fun hx => .loopUntil_exit hL hc ⟨hp, hx⟩
  | loopUntil_iter hc _ _ ihb ihl =>
    exact fun hx => .loopUntil_iter hc (ihb hx) fun y ⟨hy, hyb⟩ => ihl y hy hyb
  | mono _ hT hPQ ih => exact fun hx => .mono (ih hx) hT fun y ⟨hp, hb⟩ => ⟨hPQ y hp, hb⟩

private theorem rdemonic_bounded_of_eq {B : Basis} {r w L_peak T : ℕ} {c : RCode B r}
    {x y : RData r} (hx : x.Bounded w) (h : RDemonicExec w L_peak c x T (· = y)) :
    y.Bounded w :=
  let ⟨_, ⟨rfl, hb⟩, _⟩ := (rdemonic_post_bounded h hx).exists_post_frontier_le
  hb

private theorem demonicExec_grow_shrink_set {r w L_peak : ℕ} (dst : Fin r) {x : RData r}
    (hL : x.frontier + 1 ≤ L_peak) (hfit : Fits w (x.frontier + 1)) (hx : x.Bounded w) :
    RDemonicExec (B := .standard) w L_peak (.seq (.grow dst) .shrink) x 2
      (· = ⟨Function.update x.regs dst x.frontier, x.mem, x.frontier⟩) :=
  RDemonicExec.seq (B := .standard) (T₁ := 1) (T₂ := 1)
    (Q := fun y => ∃ mem₁, DemonicGrow w x.frontier 1 x.mem mem₁ ∧
      y = ⟨Function.update x.regs dst x.frontier, mem₁, x.frontier + 1⟩)
    (RDemonicExec.grow hL hfit fun mem₁ hg => ⟨mem₁, hg, rfl⟩)
    fun _ ⟨_, hg, hy⟩ => hy ▸
      RDemonicExec.shrink hL (Nat.succ_pos _) ((clear_demonicGrow_eq hx hg).symm ▸ rfl)

private theorem bankSpec_tableWords_add_one_le {qTab : ℕ} (B : BankSpec qTab) (Lc Lf : ℕ) :
    B.tableWords Lc Lf + 1 ≤ max 1 (B.extraWords Lc Lf) := by
  by_cases hq : qTab = 0
  · subst hq
    simp only [BankSpec.tableWords, Fin.sum_univ_zero, Nat.zero_add, le_max_iff, le_rfl, true_or]
  · have hscr1 : 1 ≤ B.scrWords Lc Lf :=
      Nat.one_le_two_pow.trans (Finset.le_sup (f := fun t : Fin qTab =>
        2 ^ (B.cMax * (B.cap Lc Lf t + 1))) (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hq⟩))
    exact le_trans (Nat.add_le_add_left hscr1 _) (le_max_right _ _)

private theorem wrapRInit_step1_span {r_ds qTab mScr w base Lc Lf L_peak : ℕ}
    (B : BankSpec qTab) (hm7 : 7 ≤ mScr) {initRegs : Fin r_ds → ℕ}
    {x₀ : RData (r_ds + subAuxCount qTab mScr)}
    (hw0 : B.w₀ ≤ w) (hcap : ∀ t, B.cMax * (B.cap Lc Lf t + 1) < w)
    (hfit_tw : Fits w (B.tableWords Lc Lf)) (hL_pk1 : base + 1 ≤ L_peak)
    (hfit1 : Fits w (base + 1))
    (hm0 : WrapInitMid mScr w (x₀.regs (subBaseReg r_ds qTab mScr)) Lc Lf initRegs x₀)
    (hFr : x₀.frontier = base) :
    let rBase := subBaseReg r_ds qTab mScr
    let rFr := subFrontierReg r_ds qTab mScr
    let s0 := subScrReg r_ds qTab mScr hm7 ⟨0, by omega⟩
    let scr5 := fun j : Fin 5 => subScrReg r_ds qTab mScr hm7 ⟨j.val + 2, by omega⟩
    ∃ x₂, RDemonicExec (B := .standard) w L_peak
        (.seq (.seq (.grow rBase) .shrink)
          (RCode.ofCode (bankSpanCode B (subLcReg r_ds qTab mScr) (subLfReg r_ds qTab mScr)
            s0 rFr scr5))) x₀ (bankSpanTime qTab + 2) (· = x₂) ∧
      x₂.frontier = base ∧ x₂.mem = x₀.mem ∧ x₂.regs s0 = B.tableWords Lc Lf ∧
      x₂.regs rFr = B.scrWords Lc Lf ∧ WrapInitMid mScr w base Lc Lf initRegs x₂ := by
  intro rBase rFr s0 scr5
  let x₁ : RData (r_ds + subAuxCount qTab mScr) :=
    ⟨Function.update x₀.regs rBase base, x₀.mem, base⟩
  have h10 : RDemonicExec (B := .standard) w L_peak (.seq (.grow rBase) .shrink) x₀ 2 (· = x₁) := by
    simpa only [x₁, hFr] using demonicExec_grow_shrink_set rBase (hFr ▸ hL_pk1) (hFr ▸ hfit1)
      hm0.bounded
  have hx₁_bd : x₁.Bounded w := rdemonic_bounded_of_eq hm0.bounded h10
  have hne_b {reg : Fin (r_ds + subAuxCount qTab mScr)} (hv : reg.val ≠ r_ds + 2) :
      x₁.regs reg = x₀.regs reg := Function.update_of_ne (Fin.ne_of_val_ne hv) _ _
  have hx₁ : WrapInitMid mScr w base Lc Lf initRegs x₁ :=
    ⟨hx₁_bd, Function.update_self _ _ _,
      (hne_b (Nat.ne_of_lt (Nat.lt_add_of_pos_right two_pos))).trans hm0.lcEq,
      (hne_b (Nat.ne_of_lt (Nat.add_lt_add_left (by decide) r_ds))).trans hm0.lfEq,
      (hne_b (Nat.ne_of_gt (Nat.add_lt_add_left (by decide) r_ds))).trans hm0.wEq,
      fun j => (hne_b (Nat.ne_of_lt (Nat.lt_add_right 2 j.isLt))).trans (hm0.leftEq j)⟩
  obtain ⟨y, hy, hym, hyT, hyS, hyp⟩ := bankSpanCode_execWithin B (subLcReg r_ds qTab mScr)
    (subLfReg r_ds qTab mScr) s0 rFr scr5 (bankSpan_regs_inj hm7 _ (Or.inl rfl)) (x := x₁.toData)
    hx₁.lcEq hx₁.lfEq hw0 hcap hfit_tw
  let x₂ : RData (r_ds + subAuxCount qTab mScr) := ⟨y.regs, x₀.mem, base⟩
  have h2 : RDemonicExec (B := .standard) w L_peak
      (RCode.ofCode (bankSpanCode B (subLcReg r_ds qTab mScr) (subLfReg r_ds qTab mScr)
        s0 rFr scr5)) x₁ (bankSpanTime qTab) (· = x₂) :=
    (RData.ext rfl hym rfl : (⟨y.regs, y.mem, x₁.frontier⟩ : RData _) = x₂) ▸
      RDemonicExec.of_execBounded (x := x₁) (Nat.le_of_succ_le hL_pk1) (Nat.zero_le _)
        (ExecBounded.of_execWithin_regOnly (bankSpanCode_isRegOnly B _ _ _ _ _) hy)
  have hx₂_bd : x₂.Bounded w := rdemonic_bounded_of_eq hx₁_bd h2
  refine ⟨x₂, (h10.seq_eq h2).mono (Nat.add_comm _ _).le fun _ => id, rfl, rfl, hyT, hyS,
    wrap_mid_pres hx₂_bd hx₁ fun reg hlt => hyp reg
      (sub_lt5_ne_scr hm7 (Nat.lt_succ_of_lt hlt) _)
      (Fin.ne_of_val_ne (by
        rw [show rFr.val = r_ds + 4 from rfl]
        omega))
      fun k => (sub_lt5_ne_scr hm7 (Nat.lt_succ_of_lt hlt) ⟨k.val + 2, by omega⟩).symm⟩

private theorem wrapRInit_growZero {r_ds qTab mScr w base Lc Lf L_peak : ℕ}
    (B : BankSpec qTab) (hm7 : 7 ≤ mScr) {initRegs : Fin r_ds → ℕ}
    {x₂ : RData (r_ds + subAuxCount qTab mScr)}
    (h1 : Fits w 1) (hL_pk : base + B.extraWords Lc Lf ≤ L_peak)
    (hfit_ext : Fits w (base + B.extraWords Lc Lf))
    (hm2 : WrapInitMid mScr w base Lc Lf initRegs x₂) (hFr : x₂.frontier = base)
    (hS0 : x₂.regs (subScrReg r_ds qTab mScr hm7 ⟨0, by omega⟩) = B.tableWords Lc Lf)
    (hrFr : x₂.regs (subFrontierReg r_ds qTab mScr) = B.scrWords Lc Lf) :
    let s0 := subScrReg r_ds qTab mScr hm7 ⟨0, by omega⟩
    let s2 := subScrReg r_ds qTab mScr hm7 ⟨2, by omega⟩
    let s3 := subScrReg r_ds qTab mScr hm7 ⟨3, by omega⟩
    let s4 := subScrReg r_ds qTab mScr hm7 ⟨4, by omega⟩
    let s5 := subScrReg r_ds qTab mScr hm7 ⟨5, by omega⟩
    let s6 := subScrReg r_ds qTab mScr hm7 ⟨6, by omega⟩
    let rFr := subFrontierReg r_ds qTab mScr
    ∃ x₄, RDemonicExec (B := .standard) w L_peak (.seq (.op (.bin .add s2 s0 rFr))
        ((growZeroCode s2 s0 s3 s4 s5 s6).mapSimulates Basis.Simulates.exactStandard))
        x₂ (5 * B.extraWords Lc Lf + 7) (· = x₄) ∧
      x₄.frontier = base + B.extraWords Lc Lf ∧ x₄.mem = x₂.mem ∧
      x₄.regs rFr = B.scrWords Lc Lf ∧ WrapInitMid mScr w base Lc Lf initRegs x₄ := by
  intro s0 s2 s3 s4 s5 s6 rFr
  have hex_fit : Fits w (B.extraWords Lc Lf) := by fits
  let x₃ := x₂.set s2 (B.extraWords Lc Lf)
  have e3 : RDemonicExec (B := .standard) w L_peak (.op (.bin .add s2 s0 rFr)) x₂ 1 (· = x₃) :=
    .op (hFr ▸ (Nat.le_add_right base _).trans hL_pk) (by
      change (some (x₂.regs s0 + x₂.regs rFr) >>= RData.put w x₂ s2) = some x₃
      rw [hS0, hrFr, show B.tableWords Lc Lf + B.scrWords Lc Lf = B.extraWords Lc Lf from rfl]
      simp only [Bind.bind, Option.bind, RData.put, hex_fit, ↓reduceIte, x₃]) rfl
  have hd_gz : [s2, s0, s3, s4, s5, s6].Nodup :=
    (by decide : ([2, 0, 3, 4, 5, 6] : List (Fin 7)).Nodup).map (subScrReg_inj hm7)
  let x₄ := growZeroPost s2 s0 s3 s4 s5 s6 x₃
  have hx₃_s2 : x₃.regs s2 = B.extraWords Lc Lf := Function.update_self _ _ _
  have e4' : RDemonicExec (B := .standard) w L_peak
      ((growZeroCode s2 s0 s3 s4 s5 s6).mapSimulates Basis.Simulates.exactStandard) x₃
      (5 * B.extraWords Lc Lf + 6) (· = x₄) :=
    hx₃_s2 ▸ (growZeroCode_exec (L_peak := L_peak) (x := x₃) (hm2.bounded.set hex_fit) hd_gz h1
      (by simpa only [x₃, RData.set, Function.update_self, hFr] using hL_pk)
      (by simpa only [x₃, RData.set, Function.update_self, hFr] using hfit_ext)).mapSimulates
      Basis.Simulates.exactStandard
  have e34 : RDemonicExec (B := .standard) w L_peak (.seq (.op (.bin .add s2 s0 rFr))
      ((growZeroCode s2 s0 s3 s4 s5 s6).mapSimulates Basis.Simulates.exactStandard))
      x₂ (5 * B.extraWords Lc Lf + 7) (· = x₄) :=
    (e3.seq_eq e4').mono (by omega) fun _ => id
  have hpres_gz {reg : Fin (r_ds + subAuxCount qTab mScr)} (hlt : reg.val < r_ds + 5) :
      x₄.regs reg = x₂.regs reg := by
    have hn (k : Fin 7) : reg ≠ subScrReg r_ds qTab mScr hm7 k := sub_lt5_ne_scr hm7 hlt k
    dsimp only [x₄, growZeroPost, x₃, RData.set]
    update_simp [hn]
  refine ⟨x₄, e34, by simp only [x₄, growZeroPost, x₃, RData.set, Function.update_self, hFr], rfl,
    (hpres_gz (Nat.add_lt_add_left (by decide) r_ds)).trans hrFr,
    wrap_mid_pres (rdemonic_bounded_of_eq hm2.bounded e34) hm2
      fun _ hlt => hpres_gz (Nat.lt_succ_of_lt hlt)⟩

private theorem wrapRInit_build_shrink {r_ds qTab mScr w base Lc Lf L_peak : ℕ}
    (B : BankSpec qTab) (hm7 : 7 ≤ mScr) (hmB : B.buildScr ≤ mScr) {initRegs : Fin r_ds → ℕ}
    {x₄ : RData (r_ds + subAuxCount qTab mScr)}
    (h1 : Fits w 1) (hw0 : B.w₀ ≤ w) (hprog : ∀ t, (B.prog t).length ≤ 2 ^ w)
    (hL_pk : base + B.extraWords Lc Lf ≤ L_peak) (hfit_ext : Fits w (base + B.extraWords Lc Lf))
    (hm4 : WrapInitMid mScr w base Lc Lf initRegs x₄)
    (hFr : x₄.frontier = base + B.extraWords Lc Lf)
    (hrFr : x₄.regs (subFrontierReg r_ds qTab mScr) = B.scrWords Lc Lf)
    (hzero : ∀ a, base + B.tableWords Lc Lf ≤ a → a < base + B.extraWords Lc Lf →
      x₄.mem a = 0) :
    let s0 := subScrReg r_ds qTab mScr hm7 ⟨0, by omega⟩
    let s1 := subScrReg r_ds qTab mScr hm7 ⟨1, by omega⟩
    let s2 := subScrReg r_ds qTab mScr hm7 ⟨2, by omega⟩
    let rFr := subFrontierReg r_ds qTab mScr
    ∃ x₆, RDemonicExec (B := .standard) w L_peak
        (.seq (RCode.ofCode (buildBankCode B (subEnvReg r_ds qTab mScr) (subBaseReg r_ds qTab mScr)
            (subLcReg r_ds qTab mScr) (subLfReg r_ds qTab mScr) (subWReg r_ds qTab mScr)
            (subScrReg r_ds qTab mScr hmB)))
          ((shrinkCode rFr s0 s1 s2).mapSimulates Basis.Simulates.exactStandard))
        x₄ (B.buildTime Lc Lf + 4 * B.scrWords Lc Lf + 5) (· = x₆) ∧
      x₆.frontier = base + B.tableWords Lc Lf ∧ (B.bank base w Lc Lf).Rep x₆.mem ∧
      (∀ a < base, x₆.mem a = x₄.mem a) ∧ (∀ a ≥ base + B.tableWords Lc Lf, x₆.mem a = 0) ∧
      x₆.regs ∘ subEnvReg r_ds qTab mScr = (B.bank base w Lc Lf).env ∧
      WrapInitMid mScr w base Lc Lf initRegs x₆ := by
  intro s0 s1 s2 rFr
  have hlt (k : ℕ) (hk : k < 5 := by decide) : r_ds + k < r_ds + 5 := Nat.add_lt_add_left hk r_ds
  obtain ⟨y₅, hy₅, hy₅e, hy₅r, hy₅z, hy₅o, _, _, _, _, hy₅p⟩ :=
    buildBankCode_execBounded B (subEnvReg r_ds qTab mScr) (subBaseReg r_ds qTab mScr)
      (subLcReg r_ds qTab mScr) (subLfReg r_ds qTab mScr) (subWReg r_ds qTab mScr)
      (subScrReg r_ds qTab mScr hmB) hw0 hfit_ext hprog
      (fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))) (subScrReg_inj hmB)
      (fun _ j => (subScr_ne_env hmB j _).symm)
      (fun u => ⟨(sub_lt5_ne_env (hlt 2) u).symm, (sub_lt5_ne_env (hlt 0) u).symm,
        (sub_lt5_ne_env (hlt 1) u).symm, (sub_lt5_ne_env (hlt 3) u).symm⟩)
      (fun j => ⟨(sub_lt5_ne_scr hmB (hlt 2) j).symm, (sub_lt5_ne_scr hmB (hlt 0) j).symm,
        (sub_lt5_ne_scr hmB (hlt 1) j).symm, (sub_lt5_ne_scr hmB (hlt 3) j).symm⟩)
      (x := x₄.toData) hm4.baseEq hm4.lcEq hm4.lfEq hm4.wEq hzero
  let x₅ : RData (r_ds + subAuxCount qTab mScr) := ⟨y₅.regs, y₅.mem, base + B.extraWords Lc Lf⟩
  have hx₅_bd : x₅.Bounded w := ⟨hy₅.bounded hm4.bounded.1, hfit_ext,
    fun a ha => (hy₅o a (Or.inr ha)).trans (hm4.bounded.zero_above (hFr ▸ ha))⟩
  have hd_sh : [rFr, s0, s1, s2].Nodup := List.nodup_cons.mpr ⟨by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h) <;> exact sub_lt5_ne_scr hm7 (hlt 4) _ h,
    (by decide : ([0, 1, 2] : List (Fin 7)).Nodup).map (subScrReg_inj hm7)⟩
  have hx₅_rFr : x₅.regs rFr = B.scrWords Lc Lf :=
    (hy₅p rFr (fun u => (sub_lt5_ne_env (hlt 4) u).symm)
      (fun j => (sub_lt5_ne_scr hmB (hlt 4) j).symm)).trans hrFr
  let x₆ := shrinkPost rFr s0 s1 s2 x₅
  have e6 : RDemonicExec (B := .standard) w L_peak
      ((shrinkCode rFr s0 s1 s2).mapSimulates Basis.Simulates.exactStandard) x₅
      (4 * B.scrWords Lc Lf + 5) (· = x₆) :=
    hx₅_rFr ▸ (shrinkCode_exec hx₅_bd hd_sh h1 hL_pk
      (hx₅_rFr.symm ▸ (Nat.le_add_left _ _).trans (Nat.add_assoc base _ _).le)).mapSimulates
      Basis.Simulates.exactStandard
  have hfr6 : x₆.frontier = base + B.tableWords Lc Lf := by
    dsimp only [x₆, shrinkPost, x₅, BankSpec.extraWords]
    rw [show y₅.regs rFr = B.scrWords Lc Lf from hx₅_rFr]
    omega
  have hx₆_bd : x₆.Bounded w := rdemonic_bounded_of_eq hx₅_bd e6
  have hm₆ : WrapInitMid mScr w base Lc Lf initRegs x₆ :=
    wrap_mid_pres hx₆_bd hm4 fun reg hlt' => by
      dsimp only [x₆, shrinkPost, x₅]
      update_simp [fun k => sub_lt5_ne_scr hm7 (Nat.lt_succ_of_lt hlt') k]
      exact hy₅p reg (fun u => (sub_lt5_ne_env (Nat.lt_succ_of_lt hlt') u).symm)
        fun k => (sub_lt5_ne_scr hmB (Nat.lt_succ_of_lt hlt') k).symm
  have hx₆_mem_lt : ∀ a < base + B.tableWords Lc Lf, x₆.mem a = y₅.mem a := fun a ha => by
    dsimp only [x₆, shrinkPost, clear, x₅]
    rw [show y₅.regs rFr = _ from hx₅_rFr]
    exact ite_eq_right_iff.mpr fun h => by
      dsimp only [BankSpec.extraWords] at h
      omega
  refine ⟨x₆, ((RDemonicExec.of_execBounded (x := x₄) (hFr ▸ hL_pk) hFr.ge hy₅).seq_eq
      ((RData.ext rfl rfl hFr : (⟨y₅.regs, y₅.mem, x₄.frontier⟩ : RData _) = x₅) ▸ e6)).mono
      (by omega) fun _ => id, hfr6,
    bank_rep_preserves_outside hy₅r fun a _ ha2 => hx₆_mem_lt a ha2,
    fun a ha => (hx₆_mem_lt a (Nat.lt_add_right _ ha)).trans (hy₅o a (Or.inl ha)),
    fun _ ha => hx₆_bd.zero_above (hfr6 ▸ ha), funext fun u => by
      have hn (k : Fin 7) : subEnvReg r_ds qTab mScr u ≠ subScrReg r_ds qTab mScr hm7 k :=
        (subScr_ne_env hm7 k u).symm
      dsimp only [x₆, shrinkPost, x₅, Function.comp_apply]
      update_simp [hn] using congrFun hy₅e u, hm₆⟩

private theorem wrapRInit_clear_aux {r_ds qTab mScr w base Lc Lf L_peak : ℕ}
    (B : BankSpec qTab) {initRegs : Fin r_ds → ℕ}
    {x₆ : RData (r_ds + subAuxCount qTab mScr)}
    (hL_pk1 : base + B.tableWords Lc Lf + 1 ≤ L_peak)
    (hfit1 : Fits w (base + B.tableWords Lc Lf + 1))
    (hm₆ : WrapInitMid mScr w base Lc Lf initRegs x₆)
    (hx₆_fr : x₆.frontier = base + B.tableWords Lc Lf)
    (hx₆_e : x₆.regs ∘ subEnvReg r_ds qTab mScr = (B.bank base w Lc Lf).env) :
    let rFr := subFrontierReg r_ds qTab mScr
    ∃ x₈, RDemonicExec (B := .standard) w L_peak
        (.seq (.seq (.grow rFr) .shrink)
          (RCode.ofCode (clearRangeCode (r_ds + 5 + (4 * qTab + 1)) mScr (by
            dsimp only [subAuxCount]
            omega)))) x₆ (mScr + 2) (· = x₈) ∧
      x₈.frontier = base + B.tableWords Lc Lf ∧ x₈.mem = x₆.mem ∧
      (∀ j, x₈.regs (Fin.natAdd r_ds j) =
        subAuxRegs B mScr base (B.tableWords Lc Lf) w Lc Lf j) ∧
      ∀ i : Fin r_ds, x₈.regs (Fin.castAdd (subAuxCount qTab mScr) i) = initRegs i := by
  intro rFr
  let x₇ : RData (r_ds + subAuxCount qTab mScr) :=
    ⟨Function.update x₆.regs rFr (base + B.tableWords Lc Lf), x₆.mem, base + B.tableWords Lc Lf⟩
  have e7 : RDemonicExec (B := .standard) w L_peak (.seq (.grow rFr) .shrink) x₆ 2 (· = x₇) := by
    simpa only [x₇, hx₆_fr] using demonicExec_grow_shrink_set rFr
      (hx₆_fr.symm ▸ hL_pk1) (hx₆_fr.symm ▸ hfit1) hm₆.bounded
  obtain ⟨y₈, hy₈, hy₈_m, hy₈_p, hy₈_z⟩ := clearRangeCode_execBounded (B := .standard) (w := w)
    (L := 0) (r_ds + 5 + (4 * qTab + 1)) mScr (by
      dsimp only [subAuxCount]
      omega) x₇.toData
  let x₈ : RData (r_ds + subAuxCount qTab mScr) := ⟨y₈.regs, x₇.mem, x₇.frontier⟩
  have e8 : RDemonicExec (B := .standard) w L_peak
      (RCode.ofCode (clearRangeCode (r_ds + 5 + (4 * qTab + 1)) mScr (by
        dsimp only [subAuxCount]
        omega))) x₇ mScr (· = x₈) :=
    (RData.ext rfl hy₈_m rfl : (⟨y₈.regs, y₈.mem, x₇.frontier⟩ : RData _) = x₈) ▸
      RDemonicExec.of_execBounded (x := x₇) (by
        dsimp only [x₇]
        omega) (Nat.zero_le _) hy₈
  have hpres_lt4 {reg : Fin (r_ds + subAuxCount qTab mScr)} (hlt : reg.val < r_ds + 4) :
      x₈.regs reg = x₆.regs reg :=
    (hy₈_p _ (Or.inl (by omega))).trans (Function.update_of_ne (Fin.ne_of_val_ne (by
      rw [show rFr.val = r_ds + 4 from rfl]
      omega)) _ _)
  have haux₈ : ∀ j, x₈.regs (Fin.natAdd r_ds j) =
      subAuxRegs B mScr base (B.tableWords Lc Lf) w Lc Lf j :=
    subAuxRegs_eq_of B
      ((hpres_lt4 (Nat.lt_add_of_pos_right (by decide))).trans hm₆.lcEq)
      ((hpres_lt4 (Nat.add_lt_add_left (by decide) r_ds)).trans hm₆.lfEq)
      ((hpres_lt4 (Nat.add_lt_add_left (by decide) r_ds)).trans hm₆.baseEq)
      ((hpres_lt4 (Nat.add_lt_add_left (by decide) r_ds)).trans hm₆.wEq)
      ((hy₈_p _ (Or.inl (by
        rw [show rFr.val = r_ds + 4 from rfl]
        omega))).trans (Function.update_self _ _ _))
      (funext fun u => (hy₈_p _ (Or.inl (by
        rw [show (subEnvReg r_ds qTab mScr u).val = r_ds + 5 + u.val from rfl]
        omega))).trans ((Function.update_of_ne (Fin.ne_of_val_ne (by
          rw [show (subEnvReg r_ds qTab mScr u).val = r_ds + 5 + u.val from rfl,
            show rFr.val = r_ds + 4 from rfl]
          omega)) _ _).trans (congrFun hx₆_e u)))
      fun j hj => hy₈_z _ (by
        rw [Fin.val_natAdd]
        omega) (by
        have := j.isLt
        dsimp only [subAuxCount] at this
        rw [Fin.val_natAdd]
        omega)
  exact ⟨x₈, (e7.seq_eq e8).mono (by omega) fun _ => id, rfl, rfl, haux₈,
    fun i => (hpres_lt4 (Nat.lt_add_right 4 i.isLt)).trans (hm₆.leftEq i)⟩

/-- Full demonic execution certificate for `wrapRInitPrefixBody`, growing
`[base, base + extraWords)`, building `B.bank`, shrinking scratch, and resetting aux registers. -/
theorem wrapRInitPrefixBody_demonicExec {r_ds qTab mScr w base Lc Lf L_peak : ℕ}
    (B : BankSpec qTab) (hmB : B.buildScr ≤ mScr)
    {x₀ : RData (r_ds + subAuxCount qTab mScr)}
    (hw0 : B.w₀ ≤ w) (hprog : ∀ t, (B.prog t).length ≤ 2 ^ w)
    (hL_pk : base + max 1 (B.extraWords Lc Lf) ≤ L_peak)
    (hfit_ext : Fits w (base + max 1 (B.extraWords Lc Lf))) (hx₀ : x₀.Bounded w)
    (hFr : x₀.frontier = base) (hLc : x₀.regs (subLcReg r_ds qTab mScr) = Lc)
    (hLf : x₀.regs (subLfReg r_ds qTab mScr) = Lf)
    (hW : x₀.regs (subWReg r_ds qTab mScr) = w) :
    ∃ x_fin, RDemonicExec (B := .standard) w L_peak (wrapRInitPrefixBody r_ds B mScr hmB) x₀
        (B.buildTime Lc Lf + 9 * B.extraWords Lc Lf + bankSpanTime qTab + mScr + 16)
        (· = x_fin) ∧
      x_fin.Bounded w ∧ x_fin.frontier = base + B.tableWords Lc Lf ∧
      (B.bank base w Lc Lf).Rep x_fin.mem ∧ (∀ a < base, x_fin.mem a = x₀.mem a) ∧
      (∀ j, x_fin.regs (Fin.natAdd r_ds j) =
        subAuxRegs B mScr base (B.tableWords Lc Lf) w Lc Lf j) ∧
      ∀ i : Fin r_ds,
        x_fin.regs (Fin.castAdd (subAuxCount qTab mScr) i) =
          x₀.regs (Fin.castAdd (subAuxCount qTab mScr) i) := by
  let hm7 : 7 ≤ mScr := Nat.le_trans (by decide : 7 ≤ 16) ((Nat.le_add_left 16 _).trans hmB)
  have h1 : Fits w 1 := by fits
  have htw_ex : B.tableWords Lc Lf ≤ B.extraWords Lc Lf := Nat.le_add_right _ _
  have hL_pk_ex : base + B.extraWords Lc Lf ≤ L_peak :=
    (Nat.add_le_add_left (le_max_right _ _) _).trans hL_pk
  have hfit_ex' : Fits w (base + B.extraWords Lc Lf) := by fits
  have htw1 := bankSpec_tableWords_add_one_le B Lc Lf
  have hcap : ∀ t, B.cMax * (B.cap Lc Lf t + 1) < w :=
    B.cMax_mul_cap_add_one_lt_of_fits_scr
      (hfit_ex'.of_le ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
  obtain ⟨x₂, e12, hx₂_fr, hx₂_m, hx₂_s0, hx₂_rf, hm₂⟩ :=
    wrapRInit_step1_span (base := base) (L_peak := L_peak) B hm7 hw0 hcap (by fits)
      (by omega) (by fits) ⟨hx₀, rfl, hLc, hLf, hW, fun _ => rfl⟩ hFr
  obtain ⟨x₄, e34, hx₄_fr, hx₄_m, hx₄_rf, hm₄⟩ :=
    wrapRInit_growZero B hm7 h1 hL_pk_ex hfit_ex' hm₂ hx₂_fr hx₂_s0 hx₂_rf
  obtain ⟨x₆, e56, hx₆_fr, hx₆_r, hx₆_m, _, hx₆_e, hm₆⟩ :=
    wrapRInit_build_shrink B hm7 hmB h1 hw0 hprog hL_pk_ex hfit_ex' hm₄ hx₄_fr hx₄_rf
      fun a ha _ => hx₄_m ▸ hx₂_m ▸ hx₀.zero_above (hFr ▸ Nat.le_trans (Nat.le_add_right _ _) ha)
  obtain ⟨x₈, e78, hx₈_fr, hx₈_m, haux₈, hleft₈⟩ :=
    wrapRInit_clear_aux B ((Nat.add_le_add_left htw1 base).trans hL_pk)
      (hfit_ext.of_le (Nat.add_le_add_left htw1 base)) hm₆ hx₆_fr hx₆_e
  have hscr_le : B.scrWords Lc Lf ≤ B.extraWords Lc Lf := Nat.le_add_left _ _
  have e18 : RDemonicExec (B := .standard) w L_peak (wrapRInitPrefixBody r_ds B mScr hmB) x₀
      (B.buildTime Lc Lf + 9 * B.extraWords Lc Lf + bankSpanTime qTab + mScr + 16) (· = x₈) :=
    (e12.seq_eq (e34.seq_eq (e56.seq_eq e78))).mono (by omega) fun _ => id
  exact ⟨x₈, e18, rdemonic_bounded_of_eq hx₀ e18, hx₈_fr, hx₈_m ▸ hx₆_r,
    fun a ha => (hx₈_m ▸ hx₆_m a ha).trans (hx₄_m ▸ hx₂_m ▸ rfl), haux₈, hleft₈⟩

end WrapRInit

section NonVacuity

private def relocTestOp : BitOp := fun _ x => x.val + 1

private def relocTestProg : Program .standard 2 :=
  [.op (.const 0 2), .op (.load 0 0), .op (.const 1 1), .op (.bin .add 0 0 1), .halt 0]

private theorem relocTestProg_not_readsWidth : ¬relocTestProg.ReadsWidth := by
  rintro ⟨_, hw, hr⟩
  simp only [relocTestProg, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> cases hr

private theorem relocTestProg_eval (k : ℕ) (x : Fin (2 ^ k)) :
    ∃ t ≤ 2 ^ (3 * (k + 1)),
      WordRAM.Executes (3 * (k + 1)) relocTestProg (.init [k, x.val]) (relocTestOp k x) t := by
  have h2f : Fits (3 * (k + 1)) 2 :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 3) (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have h1f : Fits (3 * (k + 1)) 1 := by fits
  have hlt : Fits (3 * (k + 1)) (x.val + 1) :=
    Nat.lt_of_le_of_lt x.isLt (Nat.pow_lt_pow_right Nat.one_lt_two (by omega : k < 3 * (k + 1)))
  let d1 := (Data.init (r := 2) [k, x.val]).set 0 2
  let d2 := d1.set 0 x.val
  let d3 := d2.set 1 1
  have hr0 : d3.regs 0 = x.val := by
    dsimp only [d3, d2, Data.set_regs]
    update_simp
  have hr1 : d3.regs 1 = 1 := by simp only [d3, Data.set_regs, Function.update_self]
  have hs0 : step (3 * (k + 1)) relocTestProg ⟨0, .init [k, x.val]⟩ = .next ⟨1, d1⟩ := by
    dsimp only [step, relocTestProg, List.getElem?_cons_zero, Op.eval, Data.put]
    simp only [h2f, ↓reduceIte]
    rfl
  have hs1 : step (3 * (k + 1)) relocTestProg ⟨1, d1⟩ = .next ⟨2, d2⟩ := by
    dsimp only [step, relocTestProg, List.getElem?_cons_zero, List.getElem?_cons_succ, Op.eval]
    rw [show d1.regs 0 = 2 from by simp only [d1, Data.set_regs, Function.update_self]]
    rfl
  have hs2 : step (3 * (k + 1)) relocTestProg ⟨2, d2⟩ = .next ⟨3, d3⟩ := by
    dsimp only [step, relocTestProg, List.getElem?_cons_zero, List.getElem?_cons_succ, Op.eval,
      Data.put]
    simp only [h1f, ↓reduceIte]
    rfl
  have hs3 : step (3 * (k + 1)) relocTestProg ⟨3, d3⟩ = .next ⟨4, d3.set 0 (x.val + 1)⟩ := by
    dsimp only [step, relocTestProg, List.getElem?_cons_zero, List.getElem?_cons_succ, Op.eval,
      Op.bin, StandardOp.eval, BinOp.eval, Function.comp_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Data.put, Bind.bind, Option.bind]
    simp only [hr0, hr1, hlt, ↓reduceIte]
  have hr : WordRAM.run (3 * (k + 1)) relocTestProg 5 (State.init [k, x.val]) =
      some (relocTestOp k x, 5) := by
    dsimp only [run, State.init]
    rw [hs0]
    dsimp only
    rw [hs1]
    dsimp only
    rw [hs2]
    dsimp only
    rw [hs3]
    dsimp only
    rfl
  exact ⟨5, le_trans (by decide : 5 ≤ 8)
    (Nat.pow_le_pow_right Nat.two_pos (by omega : 3 ≤ 3 * (k + 1))),
    WordRAM.Executes.of_run hr⟩

private abbrev relocTestFamily : MixedOpFamily where
  qCompat := 1
  qFriendly := 0
  compat := ![relocTestOp]
  friendly := Fin.elim0
  compat_ok := Fin.forall_fin_one.mpr ⟨3, by decide, 2, relocTestProg, relocTestProg_not_readsWidth,
    relocTestProg_eval⟩
  friendly_ok := fun j => j.elim0

private abbrev relocTestBank : BankSpec 1 where
  cMax := 3
  hc2 := by decide
  rSplit := 1
  w₀ := 2
  hr1 := le_rfl
  hrw := by decide
  isCompat := ![true]
  slack := ![0]
  hsl := Fin.forall_fin_one.mpr (by decide)
  subOps := fun _ => relocTestOp
  nRegs := fun _ => 2
  prog := fun _ => relocTestProg
  hnw _ := relocTestProg_not_readsWidth
  hrun _ := relocTestProg_eval

private theorem relocTestLower_hstep {r' w' Lc' Lf' : ℕ}
    (bank : TableBank StorageBackend.wordAligned 1) (env : Fin (4 * 1 + 1) → Fin r')
    (i : Fin (relocTestFamily.qCompat + relocTestFamily.qFriendly)) (rk rx dst : Fin r')
    (scr : Fin LookupEmitter.wordAligned.nScr → Fin r') (d : Data r') (v : ℕ)
    (hops : bank.ops = relocTestBank.subOps) (hcaps : bank.caps = relocTestBank.cap Lc' Lf')
    (hok : bank.Ok w') (hrep : bank.Rep d.mem) (hscr_inj : Function.Injective scr)
    (hscr_disj : ∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u)
    (hd : d.Bounded w') (henv : d.regs ∘ env = bank.env)
    (hv : (relocTestFamily.toBasis .standard (some Lc') (some Lf')).interp w' (.inr i)
        ![d.regs rk, d.regs rx] = some v) :
    ∃ y, ExecBounded w' bank.tableEnd (LookupEmitter.wordAligned.emit
        (fun j => env (Fin.castAdd 1 ⟨j.val, by omega⟩)) (env (Fin.natAdd 4 0)) rk rx dst scr) d
        y 5 ∧ y.mem = d.mem ∧ y.regs dst = v ∧
      ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg := by
  fin_cases i
  dsimp only [relocTestFamily, MixedOpFamily.toBasis, extendBitOps] at hv
  split_ifs at hv with hkx
  obtain ⟨hk_le, hx_lt⟩ := hkx
  change Option.all (fun x => decide (d.regs rk ≤ x))
      (Fin.addCases (fun x => some Lc') (fun x => some Lf') (Fin.castAdd 0 0)) = true at hk_le
  rw [Fin.addCases_left] at hk_le
  simp only [Option.all_some, decide_eq_true_eq] at hk_le
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx_lt
  have hv_eq : relocTestOp (d.regs rk) ⟨d.regs rx, hx_lt⟩ = v := Option.some.inj hv
  have hcap0 : bank.caps 0 = _ := congrFun hcaps 0
  dsimp only [relocTestBank, BankSpec.cap] at hcap0
  obtain ⟨hw, hok0, hnum0, hlt0⟩ := hok.2 0
  have hfr_eq : d.regs (env (Fin.natAdd 4 0)) = bank.tableEnd :=
    (congrFun henv (Fin.natAdd 4 0)).trans (TableBank.env_end bank)
  have hlay : d.regs ∘ (fun j => env (Fin.castAdd 1 ⟨j.val, by omega⟩)) =
      tableLayoutWords (bank.layouts 0) :=
    funext fun j => by
      change d.regs (env (Fin.castAdd 1 ⟨j.val, by omega⟩)) = tableLayoutWords (bank.layouts 0) j
      simpa only [Function.comp_apply, Fin.val_zero, mul_zero, zero_add] using
        (congrFun henv (Fin.castAdd 1 ⟨4 * (0 : Fin 1).val + j.val, by omega⟩)).trans
          (TableBank.env_layout bank 0 j)
  have hkc : d.regs rk ≤ bank.caps 0 := by
    rw [hcap0]
    exact hk_le
  obtain ⟨y, hy, hm, hdst, hpres⟩ := LookupEmitter.wordAligned.execBounded
    (fun j => env (Fin.castAdd 1 ⟨j.val, by omega⟩)) (env (Fin.natAdd 4 0)) rk rx dst scr
    (bank.layouts 0) _ (d.regs rk) ⟨d.regs rx, hx_lt⟩ d hscr_inj
    (fun j => by
      obtain ⟨hjrk, hjrx, hjd, hjenv⟩ := hscr_disj j
      exact ⟨hjenv _, hjrk, hjrx, hjd, fun u => hjenv _⟩)
    hd hlay hw (hfr_eq.symm ▸ hok0) (hcap0 ▸ hnum0) (hcap0 ▸ hlt0) (hcap0 ▸ hkc) rfl rfl
  refine ⟨y, hfr_eq ▸ (LookupEmitter.wordAligned_cost ▸ hy), hm, ?_, hpres⟩
  rw [hdst, hrep 0 (d.regs rk) ⟨d.regs rx, hx_lt⟩ hkc, hops]
  exact hv_eq

private abbrev relocTestLower :
    MixedSubLower relocTestFamily 1 LookupEmitter.wordAligned.nScr 5 0 2 where
  B := relocTestBank
  emitOp env _ rk rx dst scr := LookupEmitter.wordAligned.emit
    (fun j => env (Fin.castAdd 1 ⟨j.val, by omega⟩)) (env (Fin.natAdd 4 0)) rk rx dst scr
  hnw _ _ rk rx dst scr := LookupEmitter.wordAligned.not_readsWidth _ _ rk rx dst scr
  hstoreFree _ _ rk rx dst scr := LookupEmitter.wordAligned_storeFree _ _ rk rx dst scr
  hstep bank env i rk rx dst scr d v hops hcaps hok hrep _ hscr_inj hscr_disj hd henv hv :=
    relocTestLower_hstep bank env i rk rx dst scr d v hops hcaps hok hrep hscr_inj hscr_disj hd henv
      hv

private def relocTestMem (a : ℕ) : ℕ :=
  if a = 1 then 1 else if a = 2 then 1 else if a = 3 then 2 else 0

private theorem relocTestBank_ok : (relocTestBank.bank 0 8 1 0).Ok 8 :=
  relocTestBank.bank_ok 0 8 1 0 (by
    change Fits 8 (∑ t : Fin 1, 2 ^ (relocTestBank.cap 1 0 t + 1))
    decide) (Fin.forall_fin_one.mpr (by
      dsimp only [relocTestBank, BankSpec.cap]
      decide))

private theorem relocTestBank_rep : (relocTestBank.bank 0 8 1 0).Rep relocTestMem := by
  intro t k x hk
  fin_cases t
  have hk1 : k ≤ 1 := hk
  simp only [BankSpec.bank, StorageBackend.wordAligned_read, BankSpec.tableOffset,
    Fin.sum_univ_one, Fin.val_zero, lt_self_iff_false, ↓reduceIte, Nat.zero_add, prefixIndex,
    relocTestBank, BankSpec.cap] at hk1 ⊢
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
  · obtain ⟨xv, hx⟩ := x
    obtain rfl : xv = 0 := Nat.lt_one_iff.mp hx
    rfl
  · obtain ⟨xv, hx⟩ := x
    rcases (by omega : xv = 0 ∨ xv = 1) with rfl | rfl <;> rfl

private theorem relocTest_eval {r : ℕ} (k : ℕ) (hk : k ≤ 1) (x : Fin (2 ^ k)) (dst rk rx : Fin r)
    (d : RData r) (hrk : d.regs rk = k) (hrx : d.regs rx = x.val) (hfit : Fits 8 (x.val + 1)) :
    evalResizable (B := relocTestFamily.toBasis .standard (some 1) (some 0)) 8
      (capMixedOp 1 0 (.alu (B := relocTestFamily.toBasis .standard none none)
        (.inr (0 : Fin 1)) dst ![rk, rx])) d = some (d.set dst (x.val + 1)) := by
  have hi : (relocTestFamily.toBasis .standard (some 1) (some 0)).interp 8
      (.inr (0 : Fin 1)) (d.regs ∘ ![rk, rx]) = some (x.val + 1) := by
    dsimp only [relocTestFamily, MixedOpFamily.toBasis, extendBitOps]
    split_ifs with h
    · simp only [Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, hrx]
      rfl
    · exfalso
      apply h
      simp only [Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, hrk, hrx]
      exact ⟨decide_eq_true hk, x.isLt⟩
  change (_ >>= RData.put 8 d dst) = _
  rw [hi]
  simp only [Bind.bind, Option.bind, RData.put, hfit, ↓reduceIte]

private example :
    let x0 : RData 2 := ⟨![1, 1], fun _ => 0, 0⟩
    let c : RCode (relocTestFamily.toBasis .standard none none) 2 :=
      .seq (.op (.alu (.inr (0 : Fin 1)) 1 ![0, 1])) (.seq (.grow 0) (.op (.store 0 1)))
    ¬(compileMixedRCodeReloc LookupEmitter.wordAligned_nScr.le le_rfl
        relocTestLower.emitOp c).ReadsWidth ∧
      RDemonicExec 8 5 (compileMixedRCodeReloc LookupEmitter.wordAligned_nScr.le
          le_rfl relocTestLower.emitOp c)
        (relocEmbRMixed relocTestBank 2 1 4 8 1 0 relocTestMem x0) 18 fun y' =>
          y'.regs (Fin.castAdd _ 1) = 2 ∧ y'.mem 4 = 2 ∧ y'.mem 4 ≠ 0 ∧ y'.mem 3 = 2 ∧
          y'.frontier = 5 := by
  intro x0 c
  have hnw : ¬(compileMixedRCodeReloc LookupEmitter.wordAligned_nScr.le le_rfl
      relocTestLower.emitOp c).ReadsWidth :=
    compileMixedRCodeReloc_not_readsWidth _ _ relocTestLower.hnw (by
      rintro (h | h | h) <;> cases h)
  have hres : RDemonicExec 8 1 (capMixedR 1 0 c) x0 3
      fun y => y.regs 1 = 2 ∧ y.mem 0 = 2 ∧ y.frontier = 1 := by
    dsimp only [c, capMixedR]
    have hstep1 : RDemonicExec 8 1
        (.op (capMixedOp 1 0 (Op.alu (B := relocTestFamily.toBasis .standard none none)
          (.inr (0 : Fin 1)) 1 ![0, 1]))) x0 1 (· = x0.set 1 2) :=
      .op (Nat.zero_le 1) (relocTest_eval 1 le_rfl ⟨1, by decide⟩ 1 0 1 x0 rfl rfl (by decide))
        rfl
    refine RDemonicExec.seq_eq hstep1 (RDemonicExec.grow_seq (x := x0.set 1 2)
      (by decide) (by decide) fun m' _ => .op (y := ⟨Function.update (x0.set 1 2).regs 0 0,
        Function.update m' 0 ((Function.update (x0.set 1 2).regs 0 0) 1), 1⟩) le_rfl (by
          simp only [capMixedOp, evalResizable, x0, RData.set, Function.update_self,
            show (0 : ℕ) < 0 + 1 by decide, ↓reduceIte, RData.write]) ⟨by
          dsimp only [RData.set]
          update_simp, by
          dsimp only [RData.set]
          update_simp, rfl⟩)
  have hx0 : x0.Bounded 8 :=
    ⟨⟨fun i => by fin_cases i <;> decide, fun _ => show Fits 8 0 by decide⟩,
      show Fits 8 0 by decide, fun _ _ => rfl⟩
  have hcomp := compileMixedRCodeReloc_demonicExec relocTestLower (mScr := 1) (len := 4)
    (L_peak := 1) (tabMem := relocTestMem) LookupEmitter.wordAligned_nScr.le le_rfl (by decide)
    relocTestBank_ok (by decide) (by decide) relocTestBank_rep (fun a ha => by
      dsimp only [relocTestMem]
      split_ifs <;> decide) (by decide) (by decide) hx0 hres
  refine ⟨hnw, hcomp.mono (by
      simp only [LookupEmitter.wordAligned_nScr]
      decide) ?_⟩
  rintro _ ⟨y, hy, ⟨hr1, hm0, hf1⟩, _⟩
  subst hy
  have hr : (relocEmbRMixed relocTestBank 2 1 4 8 1 0 relocTestMem y).regs (Fin.castAdd _ 1) = 2 :=
    (Fin.append_left y.regs (subAuxRegs relocTestBank 1 0 4 8 1 0) 1).trans hr1
  exact ⟨hr, hm0, fun h => absurd (hm0.symm.trans h) (by decide), rfl, congrArg (· + 4) hf1⟩

private example :
    let x0 : RData 2 := ⟨![1, 0], fun _ => 0, 0⟩
    let emb := relocEmbRMixed relocTestBank 2 1 4 8 1 0 relocTestMem
    let c : RCode (relocTestFamily.toBasis .standard none none) 2 :=
      .seq (.rand 1 0) (.op (.alu (.inr (0 : Fin 1)) 0 ![0, 1]))
    ∃ μ : PMF (RData 2),
      ExecRCodeDist 8 (compileMixedRCodeReloc LookupEmitter.wordAligned_nScr.le
        le_rfl relocTestLower.emitOp c) (emb x0) (μ.map emb) 12 4 ∧
      ∀ y ∈ μ.support, 1 ≤ y.regs 0 ∧ y.regs 0 ≤ 2 ∧ y.Bounded 8 ∧ (emb y).mem 3 = 2 := by
  intro x0 emb c
  have hx0 : x0.Bounded 8 :=
    ⟨⟨fun i => by fin_cases i <;> decide, fun _ => show Fits 8 0 by decide⟩,
      show Fits 8 0 by decide, fun _ _ => rfl⟩
  let μ₁ := (ProbComp.unifFin (x0.regs 0)).eval.map fun k => x0.set 1 k.val
  have hstep : ∀ y ∈ μ₁.support, RDemonicExec 8 0
      (capMixedR 1 0 (.op (B := relocTestFamily.toBasis .standard none none)
        (.alu (.inr (0 : Fin 1)) 0 ![0, 1]))) y 1 (· = y.set 0 (y.regs 1 + 1)) := by
    intro y hy
    rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨k, _, rfl⟩
    have hkv : k.val ≤ 1 := Nat.lt_succ_iff.mp k.isLt
    have hfit : Fits 8 (k.val + 1) := by fits
    exact .op (o := capMixedOp 1 0 (Op.alu (B := relocTestFamily.toBasis .standard none none)
        (.inr (0 : Fin 1)) 0 ![0, 1])) le_rfl
      (relocTest_eval 1 le_rfl ⟨k.val, Nat.lt_succ_of_le hkv⟩ 0 0 1 (x0.set 1 k.val)
        (by
          dsimp only [RData.set]
          exact Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) _ _)
        (by
          dsimp only [RData.set]
          exact Function.update_self _ _ _) hfit)
      (by
        dsimp only [RData.set]
        rw [Function.update_self])
  have hdist : ExecRCodeDist 8 (capMixedR 1 0 c) x0
      (μ₁.bind fun y => PMF.pure (y.set 0 (y.regs 1 + 1))) 2 0 :=
    ((ExecRCodeDist.rand (L_peak := 0) le_rfl (by decide)).seq_const
      (fun y hy => ExecRCodeDist.of_demonicExec (hstep y hy)) (fun _ _ => le_rfl)).mono
      (by norm_num)
  have hcomp := compileMixedRCodeReloc_execRCodeDist relocTestLower (mScr := 1) (len := 4)
    (L_peak := 0) (tabMem := relocTestMem) LookupEmitter.wordAligned_nScr.le le_rfl (by decide)
    relocTestBank_ok (by decide) (by decide) relocTestBank_rep (fun a _ => by
      dsimp only [relocTestMem]
      split_ifs <;> decide) (by decide) (by decide) hx0 hdist
  refine ⟨_, hcomp.1.mono (by
      simp only [LookupEmitter.wordAligned_nScr, show max 3 (5 + 1) = 6 from rfl, Nat.cast_ofNat]
      norm_num),
    fun y hy => ?_⟩
  rcases (PMF.mem_support_bind_iff _ _ _).mp hy with ⟨z, hz, hyz⟩
  rcases (PMF.mem_support_map_iff _ _ _).mp hz with ⟨k, _, rfl⟩
  have hy_bd := hcomp.2 y hy
  have hy_eq := (PMF.mem_support_pure_iff _ _).mp hyz
  have hkv : k.val ≤ 1 := Nat.lt_succ_iff.mp k.isLt
  rw [hy_eq] at hy_bd ⊢
  dsimp only [RData.set]
  update_simp
  exact ⟨by omega, by omega, hy_bd, rfl⟩

private example :
    let initMem : ℕ → ℕ := fun a => if a < 2 then a + 10 else 0
    let x0 : RData (1 + subAuxCount 1 18) :=
      ⟨Fin.append ![42] (subAuxRegs relocTestBank 18 0 0 8 1 0), initMem, 2⟩
    ¬(wrapRInitPrefixBody 1 relocTestBank 18 le_rfl).ReadsWidth ∧
      ∃ x_fin, RDemonicExec (B := .standard) 8 70
          (wrapRInitPrefixBody 1 relocTestBank 18 le_rfl)
          x0 (relocTestBank.buildTime 1 0 + 9 * relocTestBank.extraWords 1 0 +
            bankSpanTime 1 + 18 + 16) (· = x_fin) ∧
        x_fin.frontier = 6 ∧ (relocTestBank.bank 2 8 1 0).Rep x_fin.mem ∧
        x_fin.mem 4 = 1 ∧ x_fin.mem 5 = 2 ∧ x_fin.mem 0 = 10 ∧
        x_fin.regs (Fin.castAdd (subAuxCount 1 18) 0) = 42 ∧
        x_fin.regs (subBaseReg 1 1 18) = 2 ∧
        x_fin.regs (subBaseReg 1 1 18) ≠ x0.regs (subBaseReg 1 1 18) := by
  intro initMem x0
  have hok : (relocTestBank.bank 0 8 1 0).Ok 8 := relocTestBank_ok
  have hbd := subAuxRegs_bounded (r_ds := 1) (mScr := 18) (tabBase := 0) (space' := 0)
    (w := 8) (Lc := 1) (Lf := 0) hok (by decide) (by decide) (show Fits 8 0 by decide)
    (x := ⟨![42], initMem⟩) ⟨Fin.forall_fin_one.mpr (by decide), fun a => by
      dsimp only [initMem]
      split_ifs
      · exact Nat.lt_of_lt_of_le (by omega) (by decide : 12 ≤ 2 ^ 8)
      · exact show Fits 8 0 by decide⟩
  have hx0 : x0.Bounded 8 := ⟨hbd, by decide, fun _ ha => ite_eq_right_iff.mpr fun h => by
    dsimp only [x0] at ha
    omega⟩
  have hxr (j : Fin (subAuxCount 1 18)) :
      x0.regs (Fin.natAdd 1 j) = subAuxRegs relocTestBank 18 0 0 8 1 0 j :=
    Fin.append_right (![42] : Fin 1 → ℕ) (subAuxRegs relocTestBank 18 0 0 8 1 0) j
  have hl0 : x0.regs (Fin.castAdd (subAuxCount 1 18) 0) = 42 :=
    Fin.append_left (![42] : Fin 1 → ℕ) (subAuxRegs relocTestBank 18 0 0 8 1 0) 0
  obtain ⟨x_fin, he, _, hfr, hrep, hmem, haux, hleft⟩ := wrapRInitPrefixBody_demonicExec
    (r_ds := 1) (mScr := 18) (w := 8) (base := 2) (Lc := 1) (Lf := 0) (L_peak := 70) relocTestBank
    le_rfl (by decide) (fun t => by
      fin_cases t
      dsimp only [relocTestBank, relocTestProg]
      decide) (by decide) (by decide) hx0 rfl
    (by
      rw [show subLcReg 1 1 18 = Fin.natAdd 1 ⟨0, by decide⟩ from rfl, hxr]
      rfl)
    (by
      rw [show subLfReg 1 1 18 = Fin.natAdd 1 ⟨1, by decide⟩ from rfl, hxr]
      rfl)
    (by
      rw [show subWReg 1 1 18 = Fin.natAdd 1 ⟨3, by decide⟩ from rfl, hxr]
      rfl)
  have htab (v : Fin 2) : x_fin.mem (4 + v.val) = v.val + 1 := by
    have hv := hrep 0 1 v (by
      dsimp only [BankSpec.bank, BankSpec.cap, relocTestBank]
      decide)
    simp only [BankSpec.bank, StorageBackend.wordAligned_read, BankSpec.tableOffset,
      Fin.sum_univ_one, Fin.val_zero, lt_self_iff_false, ↓reduceIte, Nat.add_zero, prefixIndex,
      relocTestBank, relocTestOp] at hv
    simpa only [show 2 + (2 ^ 1 + v.val) = 4 + v.val from by
      rw [Nat.pow_one]
      omega] using hv
  have hb2 : x_fin.regs (subBaseReg 1 1 18) = 2 := haux ⟨2, by decide⟩
  have hb0 : x0.regs (subBaseReg 1 1 18) = 0 := by
    rw [show subBaseReg 1 1 18 = Fin.natAdd 1 ⟨2, by decide⟩ from rfl, hxr]
    rfl
  exact ⟨wrapRInitPrefixBody_not_readsWidth relocTestBank 18 le_rfl, x_fin, he, hfr, hrep,
    htab 0, htab 1, hmem 0 (by decide), (hleft 0).trans hl0, hb2,
    fun h => absurd (hb2.symm.trans (h.trans hb0)) (by decide)⟩

end NonVacuity

end Cslib.DataStructure.WordRAM.FourRussians
