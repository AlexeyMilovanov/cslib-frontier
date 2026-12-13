/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.FourRussians.ResizableLower
public import CslibFrontier.DataStructure.WordRAM.Resizable.StateTransition
import CslibFrontier.Computability.WordRAM.FourRussians.BankLowering
import CslibFrontier.DataStructure.WordRAM.FourRussians.ResizableReloc
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp

/-!
# Deterministic Resizable Four-Russians Elimination for `StateTransitionImpl`

Compiles deterministic resizable data-structure implementations (`Resizable.StateTransitionImpl`)
over `MixedOpFamily` into plain `Basis.standard` implementations in two regimes:

1. **Arbitrary `base` (`elimMixed_resizableStateTransition`):** compiles directly above
   `[base, base + tabW Lc Lf)` assuming `initCode` and `code` satisfy mid-operation
   write/shrink confinement (`ResizableDetInitAbove`, `ResizableDetStepAbove` for
   `RDemonicExecAbove`), guaranteeing every `.store` stays `≥ base + tabW Lc Lf` and every
   `.shrink` stays strictly above `base + tabW Lc Lf`.
2. **Zero-base relocated (`elimMixed_resizableStateTransition_reloc_zero`):** when `base = 0`,
   relocates every `.load`/`.store`/`.grow` above `[0, tabW Lc Lf)` via `compileMixedRCodeReloc`,
   eliminating caller write/shrink confinement hypotheses.

In both regimes, tables are built once in `initCode` (reclaiming build scratch via `shrinkCode`),
`spaceBound' s = C.spaceBound s + extra Lc Lf`,
`peakSpaceBound' s o = tabW Lc Lf + C.peakSpaceBound s o`,
`C'.rep` bounds `x.frontier ≤ base + tabW Lc Lf + C.spaceBound s`, and `(C_bd, extra, build)` bounds
hold independently of `Fits`, with `initTime ≤ K * C.initTime + build Lc Lf + K_init * extra Lc Lf`.

## Main definitions

* `Cslib.DataStructure.WordRAM.FourRussians.capRSubroutine`: tag a resizable `SubroutineCode`
  over `F.toBasis B none none` with concrete table-width caps `(Lc, Lf)`.
* `Cslib.DataStructure.WordRAM.FourRussians.ResizableDetInitAbove`: write/shrink-confined
  deterministic initialization specification (`RDemonicExecAbove`).
* `Cslib.DataStructure.WordRAM.FourRussians.ResizableDetStepAbove`: write/shrink-confined
  deterministic step specification (`RDemonicExecAbove`).

## Main results

* `Cslib.DataStructure.WordRAM.FourRussians.elimMixed_resizableStateTransition`: unshifted
  deterministic Four-Russians elimination under `ResizableDetInitAbove` / `ResizableDetStepAbove`.
* `Cslib.DataStructure.WordRAM.FourRussians.elimMixed_resizableStateTransition_reloc_zero`:
  zero-base relocated deterministic Four-Russians elimination.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.FourRussians Cslib.WordRAM.Resizable

universe u v z

/-! ## §0. Resizable Subroutine Wrappers -/

section SubroutineWrappers

/-- Tag a resizable `SubroutineCode` over `F.toBasis B none none` with `(Lc, Lf)`. -/
@[expose] def capRSubroutine {F : MixedOpFamily} {B : Basis} {r_ds k_init : ℕ} (Lc Lf : ℕ)
    (P : Resizable.SubroutineCode (F.toBasis B none none) r_ds k_init) :
    Resizable.SubroutineCode (F.toBasis B (some Lc) (some Lf)) r_ds k_init where
  baseReg := P.baseReg
  initParams := P.initParams
  input := P.input
  input_baseReg_false := P.input_baseReg_false
  initCode := capMixedR Lc Lf P.initCode
  code := capMixedR Lc Lf P.code

private theorem subAuxInit_val (r_ds qTab mScr : ℕ) (j : Fin 3) :
    (![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr, subWReg r_ds qTab mScr] j).val =
      r_ds + if j.val = 2 then 3 else j.val := by
  fin_cases j <;> rfl

private theorem wrapInitParams_inj (r_ds qTab mScr : ℕ) {k_init : ℕ}
    (initP : Fin k_init ↪ Fin r_ds) :
    Function.Injective (Fin.addCases (fun j => Fin.castAdd (subAuxCount qTab mScr) (initP j))
      ![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr, subWReg r_ds qTab mScr]) := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp only at hv
  cases a using Fin.addCases with
  | left i =>
    cases b using Fin.addCases with
    | left j =>
      simp only [Fin.addCases_left, Fin.val_castAdd] at hv
      exact congrArg (Fin.castAdd 3) (initP.injective (Fin.ext hv))
    | right j =>
      simp only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, subAuxInit_val] at hv
      omega
  | right i =>
    cases b using Fin.addCases with
    | left j =>
      simp only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, subAuxInit_val] at hv
      omega
    | right j =>
      simp only [Fin.addCases_right, subAuxInit_val] at hv
      split_ifs at hv <;> exact congrArg (Fin.natAdd k_init) (Fin.ext (by omega))

private def wrapInitParams (r_ds qTab mScr : ℕ) {k_init : ℕ}
    (initP : Fin k_init ↪ Fin r_ds) :
    Fin (k_init + 3) ↪ Fin (r_ds + subAuxCount qTab mScr) where
  toFun := Fin.addCases (fun j => Fin.castAdd _ (initP j))
    ![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr, subWReg r_ds qTab mScr]
  inj' := wrapInitParams_inj r_ds qTab mScr initP

private theorem wrapInitParams_castAdd (r_ds qTab mScr : ℕ) {k_init : ℕ}
    (initP : Fin k_init ↪ Fin r_ds) (i : Fin k_init) :
    wrapInitParams r_ds qTab mScr initP (Fin.castAdd 3 i) =
      Fin.castAdd (subAuxCount qTab mScr) (initP i) := by
  rw [show wrapInitParams r_ds qTab mScr initP (Fin.castAdd 3 i) =
    Fin.addCases (fun j => Fin.castAdd (subAuxCount qTab mScr) (initP j))
      ![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr, subWReg r_ds qTab mScr]
      (Fin.castAdd 3 i) from rfl]
  exact Fin.addCases_left i

private theorem wrapInitParams_natAdd (r_ds qTab mScr : ℕ) {k_init : ℕ}
    (initP : Fin k_init ↪ Fin r_ds) (b : Fin 3) :
    wrapInitParams r_ds qTab mScr initP (Fin.natAdd k_init b) =
      ![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr, subWReg r_ds qTab mScr] b := by
  rw [show wrapInitParams r_ds qTab mScr initP (Fin.natAdd k_init b) =
    Fin.addCases (fun j => Fin.castAdd (subAuxCount qTab mScr) (initP j))
      ![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr, subWReg r_ds qTab mScr]
      (Fin.natAdd k_init b) from rfl]
  exact Fin.addCases_right b

private theorem wrapRSubroutine_input_baseReg_false {r_ds qTab mScr : ℕ}
    (P_in : Fin r_ds → Bool) :
    Fin.addCases P_in (fun _ : Fin (subAuxCount qTab mScr) => false)
      (subBaseReg r_ds qTab mScr) = false := by
  rw [show subBaseReg r_ds qTab mScr = Fin.natAdd r_ds ⟨2, by
    dsimp only [subAuxCount]
    omega⟩ from Fin.ext rfl, Fin.addCases_right]

private def wrapRSubroutine {F : MixedOpFamily} {qTab nScr r_ds k_init : ℕ}
    (B : BankSpec qTab) (mScr : ℕ) (hmB : B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init) :
    Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) (k_init + 3) where
  baseReg := subBaseReg r_ds qTab mScr
  initParams := wrapInitParams r_ds qTab mScr P.initParams
  input := Fin.addCases P.input (fun _ => false)
  input_baseReg_false := wrapRSubroutine_input_baseReg_false P.input
  initCode := .seq (wrapRInitPrefixBody r_ds B mScr hmB) (compileMixedRCode hmS emitOp P.initCode)
  code := compileMixedRCode hmS emitOp P.code

private def wrapRSubroutineReloc {F : MixedOpFamily} {qTab nScr r_ds k_init : ℕ}
    (B : BankSpec qTab) (mScr : ℕ) (hmB : B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init) :
    Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) (k_init + 3) :=
  let hm1 : 1 ≤ mScr :=
    Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 15)) ((Nat.le_add_left 16 _).trans hmB)
  { wrapRSubroutine B mScr hmB hmS emitOp P with
    initCode := .seq (wrapRInitPrefixBody r_ds B mScr hmB)
      (compileMixedRCodeReloc hmS hm1 emitOp P.initCode)
    code := compileMixedRCodeReloc hmS hm1 emitOp P.code }

private theorem wrapRSubroutine_initParams_ne_baseReg {F : MixedOpFamily}
    {qTab nScr r_ds k_init : ℕ} (B : BankSpec qTab) (mScr : ℕ) (hmB : B.buildScr ≤ mScr)
    (hmS : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init) :
    ∀ j, (wrapRSubroutine B mScr hmB hmS emitOp P).initParams j ≠
      (wrapRSubroutine B mScr hmB hmS emitOp P).baseReg := by
  intro j
  refine Fin.ne_of_val_ne ?_
  have hb : ((wrapRSubroutine B mScr hmB hmS emitOp P).baseReg).val = r_ds + 2 := rfl
  change ((wrapInitParams r_ds qTab mScr P.initParams) j).val ≠ _
  rw [hb]
  cases j using Fin.addCases with
  | left i =>
    have hi : (P.initParams i).val < r_ds := (P.initParams i).isLt
    rw [wrapInitParams_castAdd, Fin.val_castAdd]
    omega
  | right b =>
    rw [wrapInitParams_natAdd, subAuxInit_val]
    split_ifs <;> omega

private theorem wrapRSubroutine_init_not_readsWidth {F : MixedOpFamily}
    {qTab nScr mScr r_ds k_init : ℕ} {B : BankSpec qTab}
    (hmB : B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    {emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r'}
    (hnw : ∀ {r'} env i rk rx dst scr, ¬(emitOp (r' := r') env i rk rx dst scr).ReadsWidth)
    {P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init}
    (h : ¬P.initCode.ReadsWidth) :
    ¬(wrapRSubroutine B mScr hmB hmS emitOp P).initCode.ReadsWidth := by
  rintro (hr | hr)
  · exact wrapRInitPrefixBody_not_readsWidth B mScr hmB hr
  · exact (compileMixedRCode_not_readsWidth hmS hnw h) hr

end SubroutineWrappers

/-! ## §1. Deterministic Caller Confinement Predicates -/

section CallerConfinement

variable {B : Basis} {r_ds k_init w : ℕ}
  {P : Resizable.SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
  {params : Fin k_init → ℕ} {s₀ : D.State}

/-- Deterministic `initCode` executes via `RDemonicExecAbove base'`. -/
@[expose] def ResizableDetInitAbove (base' : ℕ)
    (C : Resizable.StateTransitionImpl P D w base' params s₀) : Prop :=
  ∀ {x₀ : RData r_ds},
    x₀.Bounded w → x₀.frontier = base' → (∀ j, x₀.regs (P.initParams j) = params j) →
    Fits w (base' + C.spaceBound s₀) →
    ∃ y : RData r_ds,
      RDemonicExecAbove base' w (base' + C.spaceBound s₀) P.initCode x₀ C.initTime (· = y) ∧
      C.rep s₀ y ∧ C.potential y ≤ C.initPotential

/-- Deterministic `code` steps execute via `RDemonicExecAbove base'`. -/
@[expose] def ResizableDetStepAbove (base' : ℕ)
    (C : Resizable.StateTransitionImpl P D w base' params s₀) : Prop :=
  ∀ {s : D.State} {x : RData r_ds} (o : D.Op),
    C.rep s x → D.valid s o → C.argMatch o x.regs → Fits w (base' + C.peakSpaceBound s o) →
    ∃ (y : RData r_ds) (s' : D.State) (a : D.Result o) (n : ℕ),
      RDemonicExecAbove base' w (base' + C.peakSpaceBound s o) P.code x n (· = y) ∧
      D.step s o s' a ∧ C.decode o y.regs = some a ∧ C.rep s' y ∧
      n + C.potential y ≤ C.charge s o + C.potential x

end CallerConfinement

/-! ## §2. Shared Compilation Infrastructure & Deterministic Elimination -/

section SharedInfrastructure

private theorem exists_mixed_resiz_ctx (F : MixedOpFamily) {ε : ℝ} (hε : 0 < ε) :
    ∃ (qTab nScr K₀ aMax cMax w₀ : ℕ) (L : MixedSubLower F qTab nScr K₀ aMax w₀)
      (mScr C_bd wMin : ℕ) (_ : L.B.buildScr ≤ mScr) (_ : nScr ≤ mScr),
      (∀ Lc Lf, L.B.tableWords Lc Lf ≤ max 1 (L.B.extraWords Lc Lf) ∧
        ((max 1 (L.B.extraWords Lc Lf) : ℕ) : ℝ) ≤
          (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 16 : ℕ) : ℝ) ≤
          (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {w Lf : ℕ}, max (aMax * Lf) wMin ≤ w →
        max (aMax * Lf) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧
          (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ Fits w Lf := by
  obtain ⟨L₀⟩ := F.exists_lowering StorageBackend.wordAligned hε
  obtain ⟨C_sum, hsum⟩ := L₀.size_bound
  let B := mixedBankSpec L₀
  let mScr := max B.buildScr L₀.nScr
  let hmB : B.buildScr ≤ mScr := le_max_left _ _
  let L : MixedSubLower F L₀.qTab L₀.nScr L₀.K L₀.aMax L₀.w₀ := ⟨B, L₀.emitOp,
    L₀.not_readsWidth, fun bank env i rk rx dst scr d v ho hc hok hrep haw =>
      L₀.execBounded bank env i rk rx dst scr d v ho (by
        rw [hc]
        funext t
        exact (L₀.subCap_eq _ _ t).symm) hok hrep haw⟩
  let extraBuild := bankSpanTime L₀.qTab + mScr + 16
  let C₀ := 2 * C_sum + B.buildCostConst * (C_sum + 1) + extraBuild
  refine ⟨L₀.qTab, L₀.nScr, L₀.K, L₀.aMax, L₀.cMax, L₀.w₀, L, mScr, C₀, mixedWMin L₀, hmB,
    le_max_right _ _, fun Lc Lf => ?_, fun {w Lf} haw => ?_⟩
  · obtain ⟨hex, hb⟩ := sum_pow_bound_extra_build L₀ hsum extraBuild Lc Lf
    let X : ℝ := (2 : ℝ) ^ ((L₀.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)
    have ha : (1 : ℝ) ≤ (2 : ℝ) ^ ((L₀.cMax + 1) * Lc) := one_le_pow₀ (by norm_num)
    have h1le : (1 : ℝ) ≤ X := le_add_of_le_of_nonneg ha (by positivity)
    have hc1 : (1 : ℝ) ≤ (C₀ : ℝ) := by
      exact_mod_cast (show 1 ≤ C₀ by
        dsimp only [C₀, extraBuild]
        omega)
    have hext1 : ((max 1 (B.extraWords Lc Lf) : ℕ) : ℝ) ≤ (C₀ : ℝ) * X := by
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (one_le_mul_of_one_le_of_one_le hc1 h1le) hex
    exact ⟨(Nat.le_add_right _ _).trans (le_max_right 1 _), hext1, by
      simpa only [extraBuild, Nat.add_assoc, C₀, L, B] using hb⟩
  · obtain ⟨hw0, hw0B, _, hprog⟩ := mixedWMin_bounds L₀ ((le_max_right _ _).trans haw)
    exact ⟨max_le ((le_max_left _ _).trans haw) hw0, hw0B, hprog,
      ((Nat.le_mul_of_pos_left Lf L₀.one_le_aMax).trans
        ((le_max_left _ _).trans haw)).trans_lt Nat.lt_two_pow_self⟩

private theorem fits_lc_of_aux {qTab mScr r_ds w tabBase space' Lc Lf : ℕ}
    {B : BankSpec qTab} {x : RData (r_ds + subAuxCount qTab mScr)} (hx : x.Bounded w)
    (haux : ∀ j, x.regs (Fin.natAdd r_ds j) = subAuxRegs B mScr tabBase space' w Lc Lf j) :
    Fits w Lc := by
  have h : x.regs (Fin.natAdd r_ds ⟨0, by
    dsimp only [subAuxCount]
    omega⟩) = Lc := haux _
  exact h ▸ hx.regs_fits _

private theorem fits_lc_of_wrapInit {r_ds qTab mScr k_init w Lc Lf : ℕ}
    {initP : Fin k_init ↪ Fin r_ds} {params : Fin k_init → ℕ}
    {x₀ : RData (r_ds + subAuxCount qTab mScr)} (hx₀ : x₀.Bounded w)
    (hpar : ∀ j, x₀.regs (wrapInitParams r_ds qTab mScr initP j) =
      Fin.append params ![Lc, Lf, w] j) : Fits w Lc := by
  have h := hpar (Fin.natAdd k_init 0)
  rw [wrapInitParams_natAdd, Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_zero] at h
  exact h ▸ hx₀.regs_fits _

private theorem lifted_arguments_fit {r_ds rAux w : ℕ} {D : StateTransitionSpec.{u, v, z}}
    {in_p : Fin r_ds → Bool} {in_p' : Fin (r_ds + rAux) → Bool}
    (hin_eq : in_p' = Fin.addCases in_p (fun _ => false)) {enc : D.Op → Fin r_ds → ℕ}
    (hfit : ∀ {s} (o : D.Op), D.valid s o → ∀ i, in_p i = true → Fits w (enc o i))
    {s : D.State} (o : D.Op) (hv : D.valid s o) (i : Fin (r_ds + rAux)) (hi : in_p' i = true) :
    Fits w (Fin.addCases (enc o) (fun _ => 0) i) := by
  induction i using Fin.addCases with
  | left a =>
    simpa only [Fin.addCases_left] using
      hfit o hv a (by simpa only [hin_eq, Fin.addCases_left] using hi)
  | right b =>
    simp only [hin_eq, Fin.addCases_right, Bool.false_eq_true] at hi

private theorem lifted_encode_matches {r_ds rAux : ℕ} {D : StateTransitionSpec.{u, v, z}}
    {in_p : Fin r_ds → Bool} {in_p' : Fin (r_ds + rAux) → Bool}
    (hin_eq : in_p' = Fin.addCases in_p (fun _ => false)) {enc : D.Op → Fin r_ds → ℕ}
    {am : D.Op → (Fin r_ds → ℕ) → Prop}
    (henc : ∀ (o : D.Op) (regs : Fin r_ds → ℕ), am o (fun i => if in_p i then enc o i else regs i))
    (o : D.Op) (regs : Fin (r_ds + rAux) → ℕ) :
    am o ((fun i => if in_p' i then Fin.addCases (enc o) (fun _ => 0) i else regs i) ∘
      Fin.castAdd rAux) := by
  have h : (fun i => if in_p' (Fin.castAdd rAux i) then
      Fin.addCases (enc o) (fun _ => 0) (Fin.castAdd rAux i) else regs (Fin.castAdd rAux i)) =
      fun i => if in_p i then enc o i else regs (Fin.castAdd rAux i) := by
    funext i
    simp only [hin_eq, Fin.addCases_left]
  rw [Function.comp_def, h]
  exact henc o (regs ∘ Fin.castAdd rAux)

private theorem lifted_frontier_le {qTab mScr r_ds w base' tabW Lc Lf sb extra : ℕ}
    {B : BankSpec qTab} {baseReg' : Fin (r_ds + subAuxCount qTab mScr)}
    (hb_eq : baseReg' = subBaseReg r_ds qTab mScr)
    (htab : tabW ≤ extra) {x : RData (r_ds + subAuxCount qTab mScr)}
    (haux : ∀ j, x.regs (Fin.natAdd r_ds j) = subAuxRegs B mScr base' tabW w Lc Lf j)
    (hfl : x.frontier ≤ base' + tabW + sb) (hbas : base' ≤ x.frontier) :
    base' ≤ x.frontier ∧ x.frontier ≤ base' + (sb + extra) ∧ x.regs baseReg' = base' := by
  refine ⟨hbas, by omega, ?_⟩
  rw [hb_eq, show subBaseReg r_ds qTab mScr = Fin.natAdd r_ds ⟨2, by
    dsimp only [subAuxCount]
    omega⟩ from Fin.ext rfl, haux]
  rfl

private theorem lifted_proj_noninput_eq {r_ds rAux : ℕ} {in_p : Fin r_ds → Bool}
    {in_p' : Fin (r_ds + rAux) → Bool} (hin_eq : in_p' = Fin.addCases in_p (fun _ => false))
    {proj : RData (r_ds + rAux) → RData r_ds}
    (hproj : ∀ x : RData (r_ds + rAux), (proj x).regs = x.regs ∘ Fin.castAdd rAux)
    {x x' : RData (r_ds + rAux)} (hreg : ∀ i, in_p' i = false → x'.regs i = x.regs i) :
    ∀ i, in_p i = false → (proj x').regs i = (proj x).regs i := fun i hi => by
  rw [hproj x', hproj x]
  exact hreg (Fin.castAdd rAux i) (by simpa only [hin_eq, Fin.addCases_left] using hi)

private theorem lifted_rep_supported {qTab mScr r_ds w base' Lc Lf : ℕ}
    {B : BankSpec qTab} {in_p : Fin r_ds → Bool}
    {in_p' : Fin (r_ds + subAuxCount qTab mScr) → Bool}
    (hin_eq : in_p' = Fin.addCases in_p (fun _ => false))
    {x x' : RData (r_ds + subAuxCount qTab mScr)}
    (hreg : ∀ i, in_p' i = false → x'.regs i = x.regs i)
    (hfr : x'.frontier = x.frontier)
    (hmem : ∀ a, base' ≤ a → a < x.frontier → x'.mem a = x.mem a)
    (hx' : x'.Bounded w) (hfrx : base' + B.tableWords Lc Lf ≤ x.frontier)
    (hrepx : (B.bank base' w Lc Lf).Rep x.mem)
    (haux : ∀ j, x.regs (Fin.natAdd r_ds j) =
      subAuxRegs B mScr base' (B.tableWords Lc Lf) w Lc Lf j) :
    x'.Bounded w ∧ base' + B.tableWords Lc Lf ≤ x'.frontier ∧
      (B.bank base' w Lc Lf).Rep x'.mem ∧
      ∀ j, x'.regs (Fin.natAdd r_ds j) =
        subAuxRegs B mScr base' (B.tableWords Lc Lf) w Lc Lf j :=
  ⟨hx', hfr ▸ hfrx, bank_rep_preserves_outside hrepx fun a ha1 ha2 =>
      hmem a ha1 (ha2.trans_le hfrx),
    fun j => (hreg (Fin.natAdd r_ds j) (by simp only [hin_eq, Fin.addCases_right])).trans (haux j)⟩

private theorem unshifted_rep_of_embed {qTab mScr r_ds w base Lc Lf : ℕ} {B : BankSpec qTab}
    (hok : (B.bank base w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    (hfsp : Fits w (base + B.tableWords Lc Lf))
    {y : RData r_ds} (hyb : y.Bounded w) (hyf : base + B.tableWords Lc Lf ≤ y.frontier)
    (hyr : (B.bank base w Lc Lf).Rep y.mem) {C_rep : RData r_ds → Prop} (hyc : C_rep y) :
    let aux := subAuxRegs B mScr base (B.tableWords Lc Lf) w Lc Lf
    (embedRData aux y).Bounded w ∧ base + B.tableWords Lc Lf ≤ (embedRData aux y).frontier ∧
      (B.bank base w Lc Lf).Rep (embedRData aux y).mem ∧
      (∀ j, (embedRData aux y).regs (Fin.natAdd r_ds j) = aux j) ∧
      C_rep ((embedRData aux y).comap (Fin.castAdd (subAuxCount qTab mScr))) :=
  ⟨subAuxRegs_rBounded hok hflc hflf hfsp hyb, hyf, hyr,
    fun j => Fin.append_right _ _ j, (comap_embedRData _ y).symm ▸ hyc⟩

private theorem reloc_rep_of_emb {qTab mScr r_ds w Lc Lf bd : ℕ} {B : BankSpec qTab}
    (hok : (B.bank 0 w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    {tabMem : ℕ → ℕ}
    (hrepB : (B.bank 0 w Lc Lf).Rep tabMem) (htb : ∀ a < B.tableWords Lc Lf, Fits w (tabMem a))
    {y : RData r_ds} (hyb : y.Bounded w) (hfl : y.frontier ≤ 0 + bd)
    (hfit_bd : Fits w (bd + B.tableWords Lc Lf)) {C_rep : RData r_ds → Prop} (hyc : C_rep y) :
    let tabW := B.tableWords Lc Lf
    let aux := subAuxRegs B mScr 0 tabW w Lc Lf
    let x' := relocEmbRMixed B r_ds mScr tabW w Lc Lf tabMem y
    x'.Bounded w ∧ 0 + tabW ≤ x'.frontier ∧ (B.bank 0 w Lc Lf).Rep x'.mem ∧
      (∀ j, x'.regs (Fin.natAdd r_ds j) = aux j) ∧ C_rep (unrelocRData r_ds tabW x') :=
  ⟨relocEmbRMixed_bounded B hok hflc hflf htb hyb (by fits),
    (Nat.zero_add _).symm ▸ Nat.le_add_left _ _,
    bank_rep_preserves_outside hrepB fun a _ ha2 => memInsert_tab tabMem y.mem (Nat.zero_le _) ha2,
    fun j => Fin.append_right _ _ j,
    (unrelocRData_relocEmbRMixed B tabMem y).symm ▸ hyc⟩

private theorem rdemonicExecAbove_mem_agree {B : Basis} {r base' w L_peak T : ℕ}
    {c : RCode B r} {x y : RData r} (h : RDemonicExecAbove base' w L_peak c x T (· = y)) :
    ∀ addr < base', y.mem addr = x.mem addr := by
  have hs {c : RCode B r} {x : RData r} {T : ℕ} {P : RData r → Prop}
      (h' : RDemonicExecAbove base' w L_peak c x T P) :
      RDemonicExecAbove base' w L_peak c x T (fun z => P z ∧ ∀ a < base', z.mem a = x.mem a) := by
    induction h' with
    | skip hpk hb hp => exact .skip hpk hb ⟨hp, fun _ _ => rfl⟩
    | @op o x z P hpk hb ho he hp =>
      refine .op hpk hb ho he ⟨hp, fun a ha => ?_⟩
      · cases o with
        | const _ _ | load _ _ =>
          simp only [evalResizable, RData.put] at he
          split_ifs at he
          rw [← Option.some.inj he]
          rfl
        | copy _ _ =>
          simp only [evalResizable] at he
          rw [← Option.some.inj he]
          rfl
        | alu _ _ _ =>
          rcases Option.bind_eq_some_iff.mp he with ⟨_, _, hr⟩
          simp only [RData.put] at hr
          split_ifs at hr
          rw [← Option.some.inj hr]
          rfl
        | store a' _ =>
          simp only [evalResizable] at he
          split_ifs at he
          rw [← Option.some.inj he]
          dsimp only [RData.write]
          exact Function.update_of_ne
            (fun (h : a = x.regs a') => Nat.not_lt_of_le (h ▸ ho) ha) _ _
    | grow hpk hb hf hp =>
      exact .grow hpk hb hf fun _ hm => ⟨hp _ hm, fun a ha => hm.1 a (ha.trans_le hb)⟩
    | shrink hpk hb hp =>
      exact .shrink hpk hb ⟨hp, fun a ha => ite_eq_right_iff.mpr fun h => by omega⟩
    | seq _ _ ih₁ ih₂ =>
      exact .seq ih₁ fun _ ⟨hq, hm₁⟩ => (ih₂ _ hq).mono le_rfl fun _ ⟨hp, hm₂⟩ =>
        ⟨hp, fun a ha => (hm₂ a ha).trans (hm₁ a ha)⟩
    | branch_pos hc _ ih => exact .branch_pos hc ih
    | branch_neg hc _ ih => exact .branch_neg hc ih
    | loop_exit hpk hb hc hp => exact .loop_exit hpk hb hc ⟨hp, fun _ _ => rfl⟩
    | loop_iter hc _ _ ih₁ ih₂ =>
      exact .loop_iter hc ih₁ fun _ ⟨hq, hm₁⟩ => (ih₂ _ hq).mono le_rfl fun _ ⟨hp, hm₂⟩ =>
        ⟨hp, fun a ha => (hm₂ a ha).trans (hm₁ a ha)⟩
    | loopUntil_exit hpk hb hc hp => exact .loopUntil_exit hpk hb hc ⟨hp, fun _ _ => rfl⟩
    | loopUntil_iter hc _ _ ih₁ ih₂ =>
      exact .loopUntil_iter hc ih₁ fun _ ⟨hq, hm₁⟩ => (ih₂ _ hq).mono le_rfl fun _ ⟨hp, hm₂⟩ =>
        ⟨hp, fun a ha => (hm₂ a ha).trans (hm₁ a ha)⟩
    | mono _ hT hPQ ih => exact ih.mono hT fun _ ⟨hp, hm⟩ => ⟨hPQ _ hp, hm⟩
  obtain ⟨_, ⟨rfl, hm⟩, _⟩ := (hs h).toRDemonicExec.exists_post_frontier_le
  exact hm

private theorem mixed_resiz_bank_ok {F : MixedOpFamily} {qTab nScr K₀ aMax w₀ : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) {wMin w base Lc Lf : ℕ}
    (hpar : max (aMax * Lf) wMin ≤ w →
      max (aMax * Lf) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ Fits w Lf)
    (haw' : max (aMax * Lf) wMin ≤ w)
    (hfit : Fits w (base + max 1 (L.B.extraWords Lc Lf))) :
    max (aMax * Lf) w₀ ≤ w ∧ (L.B.bank base w Lc Lf).Ok w ∧ Fits w Lf ∧
      Fits w (base + L.B.tableWords Lc Lf) := by
  obtain ⟨haw, _, _, hflf⟩ := hpar haw'
  have htab : L.B.tableWords Lc Lf ≤ max 1 (L.B.extraWords Lc Lf) :=
    (Nat.le_add_right _ _).trans (le_max_right 1 _)
  have hfsp : Fits w (base + L.B.tableWords Lc Lf) := by fits
  have hfit_scr : Fits w (L.B.scrWords Lc Lf) := by
    have := hfit
    dsimp only [BankSpec.extraWords] at this
    fits
  have hcap : ∀ t, L.B.cMax * (L.B.cap Lc Lf t + 1) ≤ w := fun t =>
    (L.B.cMax_mul_cap_add_one_lt_of_fits_scr hfit_scr t).le
  exact ⟨haw, L.B.bank_ok base w Lc Lf hfsp hcap, hflf, hfsp⟩

private theorem mixed_resiz_init_pref {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds k_init : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) {mScr wMin w base Lc Lf sb : ℕ}
    (hmB : L.B.buildScr ≤ mScr)
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (hpar : max (aMax * Lf) wMin ≤ w →
      max (aMax * Lf) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ Fits w Lf)
    (haw' : max (aMax * Lf) wMin ≤ w)
    (hfit : Fits w (base + max 1 (L.B.extraWords Lc Lf))) {params : Fin k_init → ℕ} :
    max (aMax * Lf) w₀ ≤ w ∧ (L.B.bank base w Lc Lf).Ok w ∧ Fits w Lf ∧
      Fits w (base + L.B.tableWords Lc Lf) ∧
      ∀ {x₀}, x₀.Bounded w → x₀.frontier = base →
        (∀ j, x₀.regs (wrapInitParams r_ds qTab mScr P.initParams j) =
          Fin.append params ![Lc, Lf, w] j) →
        ∃ x_mid, RDemonicExec w (base + (sb + max 1 (L.B.extraWords Lc Lf)))
            (wrapRInitPrefixBody r_ds L.B mScr hmB) x₀
            (L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 16 +
              9 * max 1 (L.B.extraWords Lc Lf)) (· = x_mid) ∧
          x_mid.Bounded w ∧ x_mid.frontier = base + L.B.tableWords Lc Lf ∧
          (L.B.bank base w Lc Lf).Rep x_mid.mem ∧ (∀ a < base, x_mid.mem a = x₀.mem a) ∧
          (∀ j, x_mid.regs (Fin.natAdd r_ds j) =
            subAuxRegs L.B mScr base (L.B.tableWords Lc Lf) w Lc Lf j) ∧
          ∀ j, x_mid.regs (Fin.castAdd (subAuxCount qTab mScr) (P.initParams j)) = params j := by
  obtain ⟨haw, hw0, hprog, hflf⟩ := hpar haw'
  obtain ⟨_, hok, _, hfsp⟩ := mixed_resiz_bank_ok L hpar haw' hfit
  refine ⟨haw, hok, hflf, hfsp, fun {x₀} hx₀ hfr₀ hpar₀ => ?_⟩
  let hreg (b : Fin 3) : x₀.regs (![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr,
      subWReg r_ds qTab mScr] b) = ![Lc, Lf, w] b := by
    simpa only [wrapInitParams_natAdd, Fin.append_right] using hpar₀ (Fin.natAdd k_init b)
  obtain ⟨x_mid, e, hbd, hfr, hrep, hmem, haux, hleft⟩ := wrapRInitPrefixBody_demonicExec L.B hmB
    (Lc := Lc) (Lf := Lf) (L_peak := base + (sb + max 1 (L.B.extraWords Lc Lf))) hw0 hprog
    (by omega) hfit hx₀ hfr₀ (hreg 0) (hreg 1) (hreg 2)
  exact ⟨x_mid, e.mono (by omega) fun _ => id, hbd, hfr, hrep, hmem, haux, fun j =>
    (hleft (P.initParams j)).trans (by
      have hj := hpar₀ (Fin.castAdd 3 j)
      rw [wrapInitParams_castAdd, Fin.append_left] at hj
      exact hj)⟩

end SharedInfrastructure

section DetElim

private def liftedDetImpl {F : MixedOpFamily} {qTab mScr r_ds k_init k' : ℕ} (B : BankSpec qTab)
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (P' : Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k')
    (hb_eq : P'.baseReg = subBaseReg r_ds qTab mScr)
    (hin_eq : P'.input = Fin.addCases P.input (fun _ => false))
    {D : StateTransitionSpec.{u, v, z}} {w base' Lc Lf K initTime' : ℕ}
    {params' : Fin k' → ℕ} {s₀ : D.State}
    (C_space : D.State → ℕ) (C_peak : D.State → D.Op → ℕ)
    (C_initPot : ℕ) (C_charge : D.State → D.Op → ℕ)
    (C_rep : D.State → RData r_ds → Prop) (C_pot : RData r_ds → ℕ)
    (C_enc : D.Op → Fin r_ds → ℕ) (C_arg : D.Op → (Fin r_ds → ℕ) → Prop)
    (C_dec : (o : D.Op) → (Fin r_ds → ℕ) → Option (D.Result o))
    (proj : RData (r_ds + subAuxCount qTab mScr) → RData r_ds)
    (htab : B.tableWords Lc Lf ≤ max 1 (B.extraWords Lc Lf))
    (hfl : ∀ {s x}, C_rep s (proj x) → x.frontier ≤ base' + B.tableWords Lc Lf + C_space s)
    (hrep_supp : ∀ {s x x'}, (∀ i, P.input i = false → (proj x').regs i = (proj x).regs i) →
      x'.frontier = x.frontier → (∀ a, base' ≤ a → a < x.frontier → x'.mem a = x.mem a) →
      x'.Bounded w → C_rep s (proj x) → C_rep s (proj x'))
    (hpot_supp : ∀ {s x x'}, (∀ i, P.input i = false → (proj x').regs i = (proj x).regs i) →
      x'.frontier = x.frontier → (∀ a, base' ≤ a → a < x.frontier → x'.mem a = x.mem a) →
      C_rep s (proj x) → C_pot (proj x') = C_pot (proj x))
    (harg_fit : ∀ {s} (o : D.Op), D.valid s o → ∀ i, P.input i = true → Fits w (C_enc o i))
    (henc_match : ∀ (o : D.Op) (regs : Fin r_ds → ℕ),
      C_arg o (fun i => if P.input i then C_enc o i else regs i))
    (hproj_comp : ∀ x : RData (r_ds + subAuxCount qTab mScr),
      (proj x).regs = x.regs ∘ Fin.castAdd (subAuxCount qTab mScr))
    (hinit : ∀ {x₀ : RData (r_ds + subAuxCount qTab mScr)},
      x₀.Bounded w → x₀.frontier = base' → (∀ j, x₀.regs (P'.initParams j) = params' j) →
      Fits w (base' + (C_space s₀ + max 1 (B.extraWords Lc Lf))) →
      ∃ y, RDemonicExec w (base' + (C_space s₀ + max 1 (B.extraWords Lc Lf)))
          P'.initCode x₀ initTime' (· = y) ∧
        (y.Bounded w ∧ base' + B.tableWords Lc Lf ≤ y.frontier ∧
          (B.bank base' w Lc Lf).Rep y.mem ∧
          (∀ j, y.regs (Fin.natAdd r_ds j) =
            subAuxRegs B mScr base' (B.tableWords Lc Lf) w Lc Lf j) ∧ C_rep s₀ (proj y)) ∧
        K * C_pot (proj y) ≤ K * C_initPot ∧ ∀ addr < base', y.mem addr = x₀.mem addr)
    (hstep : ∀ {s x} (o : D.Op), Fits w (base' + max 1 (B.extraWords Lc Lf)) →
      (x.Bounded w ∧ base' + B.tableWords Lc Lf ≤ x.frontier ∧
        (B.bank base' w Lc Lf).Rep x.mem ∧
        (∀ j, x.regs (Fin.natAdd r_ds j) =
          subAuxRegs B mScr base' (B.tableWords Lc Lf) w Lc Lf j) ∧ C_rep s (proj x)) →
      D.valid s o → C_arg o (x.regs ∘ Fin.castAdd (subAuxCount qTab mScr)) →
      Fits w (base' + (B.tableWords Lc Lf + C_peak s o)) →
      ∃ y s' a n, RDemonicExec w (base' + (B.tableWords Lc Lf + C_peak s o)) P'.code x n (· = y) ∧
        D.step s o s' a ∧ C_dec o (y.regs ∘ Fin.castAdd (subAuxCount qTab mScr)) = some a ∧
        (y.Bounded w ∧ base' + B.tableWords Lc Lf ≤ y.frontier ∧
          (B.bank base' w Lc Lf).Rep y.mem ∧
          (∀ j, y.regs (Fin.natAdd r_ds j) =
            subAuxRegs B mScr base' (B.tableWords Lc Lf) w Lc Lf j) ∧ C_rep s' (proj y)) ∧
        (∀ addr < base', y.mem addr = x.mem addr) ∧
        n + K * C_pot (proj y) ≤ K * C_charge s o + K * C_pot (proj x)) :
    Resizable.StateTransitionImpl P' D w base' params' s₀ :=
  let rAux := subAuxCount qTab mScr
  let tabW := B.tableWords Lc Lf
  let extra := max 1 (B.extraWords Lc Lf)
  let aux := subAuxRegs B mScr base' tabW w Lc Lf
  { spaceBound := fun s => C_space s + extra
    peakSpaceBound := fun s o => tabW + C_peak s o
    initTime := initTime'
    initPotential := K * C_initPot
    charge := fun s o => K * C_charge s o
    rep := fun s x => x.Bounded w ∧ base' + tabW ≤ x.frontier ∧ (B.bank base' w Lc Lf).Rep x.mem ∧
      (∀ j, x.regs (Fin.natAdd r_ds j) = aux j) ∧ C_rep s (proj x) ∧ Fits w (base' + extra)
    potential := fun x => K * C_pot (proj x)
    encode := fun o => Fin.addCases (C_enc o) (fun _ => 0)
    argMatch := fun o regs => C_arg o (regs ∘ Fin.castAdd rAux)
    decode := fun o regs => C_dec o (regs ∘ Fin.castAdd rAux)
    bounded := fun h => h.1
    frontier_le := fun ⟨_, hfr, _, haux, hrep, _⟩ =>
      lifted_frontier_le hb_eq htab haux (hfl hrep) (by omega)
    rep_supported := fun hreg hfr hmem hx' ⟨_, hfrx, hrepx, haux, hrepC, hfe⟩ =>
      have hc := lifted_rep_supported hin_eq hreg hfr hmem hx' hfrx hrepx haux
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
        hrep_supp (lifted_proj_noninput_eq hin_eq hproj_comp hreg) hfr hmem hx' hrepC, hfe⟩
    potential_supported := fun hreg hfr hmem ⟨_, _, _, _, hrepC, _⟩ =>
      congrArg (K * ·)
        (hpot_supp (lifted_proj_noninput_eq hin_eq hproj_comp hreg) hfr hmem hrepC)
    arguments_fit := fun o hv => lifted_arguments_fit hin_eq harg_fit o hv
    encode_matches := fun o regs => lifted_encode_matches hin_eq henc_match o regs
    init_exec := fun hx₀ hfr₀ hpar₀ hfit₀ =>
      let ⟨y, he, ⟨hy1, hy2, hy3, hy4, hy5⟩, hp, hm⟩ := hinit hx₀ hfr₀ hpar₀ hfit₀
      ⟨y, he, ⟨hy1, hy2, hy3, hy4, hy5, by fits⟩, hp, hm⟩
    step_exec := fun o ⟨hx1, hx2, hx3, hx4, hx5, hfe⟩ hv harg hfit =>
      let ⟨y, s', a, n, he, hs, hd, ⟨hy1, hy2, hy3, hy4, hy5⟩, hm, ham⟩ :=
        hstep o hfe ⟨hx1, hx2, hx3, hx4, hx5⟩ hv harg hfit
      ⟨y, s', a, n, he, hs, hd, ⟨hy1, hy2, hy3, hy4, hy5, hfe⟩, hm, ham⟩ }

private theorem unshiftedDet_step_exec {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds k_init k' : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hmS : nScr ≤ mScr)
    {P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init}
    {P' : Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k'}
    (hc_eq : P'.code = compileMixedRCode hmS L.emitOp P.code)
    {D : StateTransitionSpec.{u, v, z}} {wMin w base Lc Lf : ℕ} {params : Fin k_init → ℕ}
    {s₀ : D.State} (C : Resizable.StateTransitionImpl (capRSubroutine Lc Lf P) D w
      (base + L.B.tableWords Lc Lf) params s₀)
    (hpar : max (aMax * Lf) wMin ≤ w →
      max (aMax * Lf) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ Fits w Lf)
    (haw' : max (aMax * Lf) wMin ≤ w)
    (hstep : ResizableDetStepAbove (base + L.B.tableWords Lc Lf) C)
    {s : D.State} {x : RData (r_ds + subAuxCount qTab mScr)} (o : D.Op)
    (hfe : Fits w (base + max 1 (L.B.extraWords Lc Lf)))
    (hrep : x.Bounded w ∧ base + L.B.tableWords Lc Lf ≤ x.frontier ∧
      (L.B.bank base w Lc Lf).Rep x.mem ∧
      (∀ j, x.regs (Fin.natAdd r_ds j) =
        subAuxRegs L.B mScr base (L.B.tableWords Lc Lf) w Lc Lf j) ∧
      C.rep s (x.comap (Fin.castAdd (subAuxCount qTab mScr))))
    (hv : D.valid s o) (harg : C.argMatch o (x.regs ∘ Fin.castAdd (subAuxCount qTab mScr)))
    (hfit : Fits w (base + (L.B.tableWords Lc Lf + C.peakSpaceBound s o))) :
    let aux := subAuxRegs L.B mScr base (L.B.tableWords Lc Lf) w Lc Lf
    let K := max 1 (K₀ + nScr)
    ∃ (y' : RData (r_ds + subAuxCount qTab mScr)) (s' : D.State) (a : D.Result o) (n' : ℕ),
      RDemonicExec w (base + (L.B.tableWords Lc Lf + C.peakSpaceBound s o)) P'.code x n'
          (· = y') ∧
        D.step s o s' a ∧ C.decode o (y'.regs ∘ Fin.castAdd (subAuxCount qTab mScr)) = some a ∧
        (y'.Bounded w ∧ base + L.B.tableWords Lc Lf ≤ y'.frontier ∧
          (L.B.bank base w Lc Lf).Rep y'.mem ∧
          (∀ j, y'.regs (Fin.natAdd r_ds j) = aux j) ∧
          C.rep s' (y'.comap (Fin.castAdd (subAuxCount qTab mScr)))) ∧
        (∀ addr < base, y'.mem addr = x.mem addr) ∧
        n' + K * C.potential (y'.comap (Fin.castAdd (subAuxCount qTab mScr))) ≤
          K * C.charge s o + K * C.potential (x.comap (Fin.castAdd (subAuxCount qTab mScr))) := by
  obtain ⟨haw, hok, hflf, hfsp⟩ := mixed_resiz_bank_ok L hpar haw' hfe
  obtain ⟨hx_bd, _, hrepB, haux, hrepC⟩ := hrep
  have hflc : Fits w Lc := fits_lc_of_aux hx_bd haux
  obtain ⟨y, s', a, n, ey, hst, hdec, hrep', hamort⟩ :=
    hstep o hrepC hv harg (by simpa only [add_assoc] using hfit)
  have ey' := compileMixedRCode_demonicExecAbove
    (x := x.comap (Fin.castAdd (subAuxCount qTab mScr))) L hmS haw hok hflc hflf hfsp
    hrepB (hx_bd.comap _) (by simpa only [capRSubroutine, add_assoc] using ey)
  obtain ⟨_, ⟨_, _, hy1_eq, hrz, _⟩, _⟩ := ey'.exists_post_frontier_le
  let aux := subAuxRegs L.B mScr base (L.B.tableWords Lc Lf) w Lc Lf
  let K := max 1 (K₀ + nScr)
  refine ⟨embedRData aux y, s', a, K * n, hc_eq ▸ embedRData_eq_of aux haux ▸ ey'.mono le_rfl
    (fun _ ⟨u, hu1, hu2, _⟩ => hu1.trans (congrArg (embedRData aux) hu2)),
    hst, (congrArg (C.decode o) (funext fun i => Fin.append_left _ _ i)).trans hdec,
    unshifted_rep_of_embed hok hflc hflf hfsp (C.bounded hrep') (C.frontier_le hrep').1
      (hy1_eq ▸ hrz) hrep',
    fun addr ha => rdemonicExecAbove_mem_agree ey addr (by omega), by
      rw [comap_embedRData]
      exact (Nat.mul_add K _ _).symm.trans_le
        ((Nat.mul_le_mul_left K hamort).trans_eq (Nat.mul_add K _ _))⟩

/-- **Unshifted deterministic Resizable Four-Russians elimination.** Compiles a deterministic
`Resizable.StateTransitionImpl` over `F` at `base + tabW Lc Lf` whose `initCode` and `code` satisfy
mid-operation confinement (`ResizableDetInitAbove`, `ResizableDetStepAbove`) into plain
`Basis.standard` at `base`, building lookup tables once in `initCode` and reclaiming scratch via
`shrinkCode`. The `(C_bd, extra, build)` bounds hold independently of `Fits`. -/
theorem elimMixed_resizableStateTransition (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux aMax cMax wMin K C_bd K_init : ℕ) (tabW extra build : ℕ → ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams (Fin.castAdd 3 i) = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.initCode.ReadsWidth → ¬P'.initCode.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ Lc Lf, tabW Lc Lf ≤ extra Lc Lf ∧
        ((extra Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base Lc Lf : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Resizable.StateTransitionImpl (capRSubroutine Lc Lf P) D w
          (base + tabW Lc Lf) params s₀),
        max (aMax * Lf) wMin ≤ w →
        ResizableDetInitAbove (base + tabW Lc Lf) C →
        ResizableDetStepAbove (base + tabW Lc Lf) C →
        ∃ C' : Resizable.StateTransitionImpl P' D w base (Fin.append params ![Lc, Lf, w]) s₀,
          (∀ s, C'.spaceBound s = C.spaceBound s + extra Lc Lf) ∧
          (∀ s o, C'.peakSpaceBound s o = tabW Lc Lf + C.peakSpaceBound s o) ∧
          (∀ s x, C'.rep s x → x.frontier ≤ base + tabW Lc Lf + C.spaceBound s) ∧
          C'.initTime ≤ K * C.initTime + build Lc Lf + K_init * extra Lc Lf ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          ∀ z, C'.potential z = K * C.potential (z.comap (Fin.castAdd rAux)) := by
  obtain ⟨qTab, nScr, K₀, aMax, cMax, w₀, L, mScr, C_bd, wMin, hmB, hmS, hbounds, hpar⟩ :=
    exists_mixed_resiz_ctx F hε
  let P' := wrapRSubroutine L.B mScr hmB hmS L.emitOp P
  refine ⟨subAuxCount qTab mScr, aMax, cMax, wMin, max 1 (K₀ + nScr), C_bd, 9,
    L.B.tableWords, fun Lc Lf => max 1 (L.B.extraWords Lc Lf),
    fun Lc Lf => L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 16, P',
    wrapRSubroutine_initParams_ne_baseReg L.B mScr hmB hmS L.emitOp P,
    wrapInitParams_castAdd r_ds qTab mScr P.initParams, rfl,
    wrapRSubroutine_init_not_readsWidth hmB hmS L.hnw,
    fun h => compileMixedRCode_not_readsWidth hmS L.hnw h,
    hbounds, fun {D w base Lc Lf params s₀} C haw' hinit hstep => ?_⟩
  let extra := max 1 (L.B.extraWords Lc Lf)
  let aux := subAuxRegs L.B mScr base (L.B.tableWords Lc Lf) w Lc Lf
  let K := max 1 (K₀ + nScr)
  have htab : L.B.tableWords Lc Lf ≤ extra := (Nat.le_add_right _ _).trans (le_max_right 1 _)
  refine ⟨liftedDetImpl (base' := base) (K := K) (initTime' := K * C.initTime +
      (L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 16) + 9 * extra)
      L.B P P' rfl rfl C.spaceBound C.peakSpaceBound C.initPotential C.charge C.rep
      C.potential C.encode C.argMatch C.decode (RData.comap (Fin.castAdd _)) htab
      (fun h => RData.comap_frontier _ _ ▸ And.left (And.right (C.frontier_le h)))
      (fun hr hf hm hb hc => C.rep_supported hr hf (fun a ha1 ha2 => hm a (by omega) ha2)
        (hb.comap _) hc)
      (fun hr hf hm hc => C.potential_supported hr hf (fun a ha1 ha2 => hm a (by omega) ha2) hc)
      C.arguments_fit C.encode_matches (fun _ => rfl) (fun {x₀} hx₀ hfr₀ hpar₀ hfit₀ => by
        obtain ⟨haw, hok, hflf, hfsp, hpref⟩ :=
          mixed_resiz_init_pref (base := base) (Lc := Lc) (Lf := Lf)
            (sb := C.spaceBound s₀) L hmB P hpar haw' (by fits)
        have hflc : Fits w Lc := fits_lc_of_wrapInit hx₀ hpar₀
        obtain ⟨x_mid, e_pref, hxm_bd, hxm_fr, hxm_rep, hxm_mem, hxm_aux, hxm_par⟩ :=
          hpref hx₀ hfr₀ hpar₀
        obtain ⟨y, ey, hy_rep, hy_pot⟩ := hinit (hxm_bd.comap _) hxm_fr hxm_par (by fits)
        have ey' := compileMixedRCode_demonicExecAbove (x := x_mid.comap (Fin.castAdd _))
          L hmS haw hok hflc hflf hfsp hxm_rep (hxm_bd.comap _)
          (by simpa only [capRSubroutine, add_assoc] using ey)
        have ey_mid : RDemonicExec w (base + (C.spaceBound s₀ + extra))
            (compileMixedRCode hmS L.emitOp P.initCode) x_mid (K * C.initTime)
            (· = embedRData aux y) := by
          rw [embedRData_eq_of aux hxm_aux]
          exact (ey'.mono le_rfl fun _ ⟨_, hu1, hu2, _⟩ =>
            hu1.trans (congrArg _ hu2)).mono_peak (by omega)
        obtain ⟨_, ⟨_, _, hy1_eq, hrz, _⟩, _⟩ := ey'.exists_post_frontier_le
        refine ⟨embedRData aux y, (e_pref.seq_eq ey_mid).mono (by
            dsimp only [K, extra]
            omega) fun _ h => h,
          unshifted_rep_of_embed hok hflc hflf hfsp (C.bounded hy_rep) (C.frontier_le hy_rep).1
            (hy1_eq ▸ hrz) hy_rep,
          by simpa only [comap_embedRData] using Nat.mul_le_mul_left K hy_pot,
          fun a ha => (rdemonicExecAbove_mem_agree ey a (by omega)).trans (hxm_mem a ha)⟩)
      (unshiftedDet_step_exec L mScr hmS rfl C hpar haw' hstep),
    fun _ => rfl, fun _ _ => rfl,
    fun _ _ h => by
      obtain ⟨_, _, _, _, hrep, _⟩ := h
      exact RData.comap_frontier _ _ ▸ And.left (And.right (C.frontier_le hrep)),
    le_rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ => rfl⟩

private theorem relocZeroDet_step_exec {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds k_init k' : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hm1 : 1 ≤ mScr) (hmS : nScr ≤ mScr)
    {P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init}
    {P' : Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k'}
    (hc_eq : P'.code = compileMixedRCodeReloc hmS hm1 L.emitOp P.code)
    {D : StateTransitionSpec.{u, v, z}} {wMin w Lc Lf : ℕ} {params : Fin k_init → ℕ}
    {s₀ : D.State} (C : Resizable.StateTransitionImpl (capRSubroutine Lc Lf P) D w 0 params s₀)
    (hpar : max (aMax * Lf) wMin ≤ w →
      max (aMax * Lf) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ Fits w Lf)
    (haw' : max (aMax * Lf) wMin ≤ w)
    {s : D.State} {x : RData (r_ds + subAuxCount qTab mScr)} (o : D.Op)
    (hfe : Fits w (0 + max 1 (L.B.extraWords Lc Lf)))
    (hrep : x.Bounded w ∧ 0 + L.B.tableWords Lc Lf ≤ x.frontier ∧
      (L.B.bank 0 w Lc Lf).Rep x.mem ∧
      (∀ j, x.regs (Fin.natAdd r_ds j) =
        subAuxRegs L.B mScr 0 (L.B.tableWords Lc Lf) w Lc Lf j) ∧
      C.rep s (unrelocRData r_ds (L.B.tableWords Lc Lf) x))
    (hv : D.valid s o) (harg : C.argMatch o (x.regs ∘ Fin.castAdd (subAuxCount qTab mScr)))
    (hfit : Fits w (0 + (L.B.tableWords Lc Lf + C.peakSpaceBound s o))) :
    let tabW := L.B.tableWords Lc Lf
    let aux := subAuxRegs L.B mScr 0 tabW w Lc Lf
    let K := max 3 (K₀ + nScr)
    ∃ (y' : RData (r_ds + subAuxCount qTab mScr)) (s' : D.State) (a : D.Result o) (n' : ℕ),
      RDemonicExec w (0 + (tabW + C.peakSpaceBound s o)) P'.code x n' (· = y') ∧
        D.step s o s' a ∧ C.decode o (y'.regs ∘ Fin.castAdd (subAuxCount qTab mScr)) = some a ∧
        (y'.Bounded w ∧ 0 + tabW ≤ y'.frontier ∧ (L.B.bank 0 w Lc Lf).Rep y'.mem ∧
          (∀ j, y'.regs (Fin.natAdd r_ds j) = aux j) ∧ C.rep s' (unrelocRData r_ds tabW y')) ∧
        (∀ addr < 0, y'.mem addr = x.mem addr) ∧
        n' + K * C.potential (unrelocRData r_ds tabW y') ≤
          K * C.charge s o + K * C.potential (unrelocRData r_ds tabW x) := by
  obtain ⟨haw, hok, hflf, _⟩ := mixed_resiz_bank_ok L hpar haw' hfe
  obtain ⟨hx_bd, hx_fr, hrepB, haux, hrepC⟩ := hrep
  let tabW := L.B.tableWords Lc Lf
  let K := max 3 (K₀ + nScr)
  have hflc : Fits w Lc := fits_lc_of_aux hx_bd haux
  have hfit_pk : Fits w (C.peakSpaceBound s o + tabW) := by fits
  obtain ⟨y, s', a, n, ey, hst, hdec, hrep', _, hamort⟩ := C.step_exec o hrepC hv harg (by fits)
  obtain ⟨_, hy_eq, hy_fr⟩ := ey.exists_post_frontier_le
  have htb : ∀ a < tabW, Fits w (x.mem a) := fun a _ => hx_bd.mem_fits a
  have ey' := compileMixedRCodeReloc_demonicExec L hmS hm1 haw hok hflc hflf
    hrepB htb le_rfl hfit_pk (C.bounded hrepC) (by simpa only [capRSubroutine, zero_add] using ey)
  have hstep_ex : RDemonicExec w (0 + (tabW + C.peakSpaceBound s o)) P'.code
      (relocEmbRMixed L.B r_ds mScr tabW w Lc Lf x.mem (unrelocRData r_ds tabW x)) (K * n)
      (· = relocEmbRMixed L.B r_ds mScr tabW w Lc Lf x.mem y) :=
    hc_eq ▸ (ey'.mono le_rfl fun _ ⟨_, hu1, hu2, _⟩ =>
      hu1.trans (congrArg _ hu2)).mono_peak (by omega)
  rw [relocEmbRMixed_unreloc L.B (by omega : tabW ≤ x.frontier) haux] at hstep_ex
  refine ⟨relocEmbRMixed L.B r_ds mScr tabW w Lc Lf x.mem y, s', a, K * n, hstep_ex, hst,
    (congrArg (C.decode o) (funext fun i => Fin.append_left _ _ i)).trans hdec,
    reloc_rep_of_emb (mScr := mScr) hok hflc hflf hrepB htb (C.bounded hrep')
      (hy_eq ▸ hy_fr) hfit_pk hrep',
    fun _ hlt => absurd hlt (Nat.not_lt_zero _), by
      rw [unrelocRData_relocEmbRMixed]
      exact (Nat.mul_add K _ _).symm.trans_le
        ((Nat.mul_le_mul_left K hamort).trans_eq (Nat.mul_add K _ _))⟩

private theorem relocZeroDet_init_exec {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds k_init : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hmB : L.B.buildScr ≤ mScr)
    (hm1 : 1 ≤ mScr) (hmS : nScr ≤ mScr)
    {P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init}
    {P' : Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) (k_init + 3)}
    (hi_eq : P'.initCode = .seq (wrapRInitPrefixBody r_ds L.B mScr hmB)
      (compileMixedRCodeReloc hmS hm1 L.emitOp P.initCode))
    (hp_eq : P'.initParams = wrapInitParams r_ds qTab mScr P.initParams)
    {D : StateTransitionSpec.{u, v, z}} {wMin w Lc Lf : ℕ}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (C : Resizable.StateTransitionImpl (capRSubroutine Lc Lf P) D w 0 params s₀)
    (hpar : max (aMax * Lf) wMin ≤ w →
      max (aMax * Lf) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ Fits w Lf)
    (haw' : max (aMax * Lf) wMin ≤ w)
    (hflc_of : ∀ {x₀ : RData (r_ds + subAuxCount qTab mScr)}, x₀.Bounded w →
      (∀ j, x₀.regs (P'.initParams j) = Fin.append params ![Lc, Lf, w] j) → Fits w Lc)
    {x₀ : RData (r_ds + subAuxCount qTab mScr)} (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = 0)
    (hpar₀ : ∀ j, x₀.regs (P'.initParams j) = Fin.append params ![Lc, Lf, w] j)
    (hfit₀ : Fits w (0 + (C.spaceBound s₀ + max 1 (L.B.extraWords Lc Lf)))) :
    let tabW := L.B.tableWords Lc Lf
    let extra := max 1 (L.B.extraWords Lc Lf)
    let K := max 3 (K₀ + nScr)
    ∃ y, RDemonicExec w (0 + (C.spaceBound s₀ + extra)) P'.initCode x₀
        (K * C.initTime + (L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 16) + 9 * extra)
        (· = y) ∧
      (y.Bounded w ∧ 0 + tabW ≤ y.frontier ∧ (L.B.bank 0 w Lc Lf).Rep y.mem ∧
        (∀ j, y.regs (Fin.natAdd r_ds j) = subAuxRegs L.B mScr 0 tabW w Lc Lf j) ∧
        C.rep s₀ (unrelocRData r_ds tabW y)) ∧
      K * C.potential (unrelocRData r_ds tabW y) ≤ K * C.initPotential ∧
      ∀ addr < 0, y.mem addr = x₀.mem addr := by
  let extra := max 1 (L.B.extraWords Lc Lf)
  let tabW := L.B.tableWords Lc Lf
  let K := max 3 (K₀ + nScr)
  have htab : tabW ≤ extra := (Nat.le_add_right _ _).trans (le_max_right 1 _)
  have hflc : Fits w Lc := hflc_of hx₀ hpar₀
  rw [hp_eq] at hpar₀
  obtain ⟨haw, hok, hflf, _, hpref⟩ := mixed_resiz_init_pref (base := 0) (Lc := Lc) (Lf := Lf)
    (sb := C.spaceBound s₀) L hmB P hpar haw' (by fits)
  obtain ⟨x_mid, e_pref, hxm_bd, hxm_fr, hxm_rep, _, hxm_aux, hxm_par⟩ := hpref hx₀ hfr₀ hpar₀
  obtain ⟨y, ey, hy_rep, hy_pot, _⟩ := C.init_exec (unrelocRData_bounded hxm_bd)
    (Nat.sub_eq_zero_of_le (by omega : x_mid.frontier ≤ tabW)) hxm_par (by fits)
  have htb : ∀ a < tabW, Fits w (x_mid.mem a) := fun a _ => hxm_bd.mem_fits a
  have hfit_pk : Fits w (C.spaceBound s₀ + tabW) := by fits
  have ey' := compileMixedRCodeReloc_demonicExec (L_peak := C.spaceBound s₀) L hmS hm1 haw
    hok hflc hflf hxm_rep htb le_rfl hfit_pk (unrelocRData_bounded hxm_bd)
    (by simpa only [capRSubroutine, zero_add] using ey)
  have ey_mid : RDemonicExec w (0 + (C.spaceBound s₀ + extra))
      (compileMixedRCodeReloc hmS hm1 L.emitOp P.initCode)
      (relocEmbRMixed L.B r_ds mScr tabW w Lc Lf x_mid.mem (unrelocRData r_ds tabW x_mid))
      (K * C.initTime) (· = relocEmbRMixed L.B r_ds mScr tabW w Lc Lf x_mid.mem y) :=
    (ey'.mono le_rfl fun _ ⟨_, hu1, hu2, _⟩ => hu1.trans (congrArg _ hu2)).mono_peak (by omega)
  rw [relocEmbRMixed_unreloc L.B (by omega : tabW ≤ x_mid.frontier) hxm_aux] at ey_mid
  exact ⟨relocEmbRMixed L.B r_ds mScr tabW w Lc Lf x_mid.mem y,
    (hi_eq ▸ e_pref.seq_eq ey_mid).mono
      (Nat.add_assoc (K * C.initTime) _ (9 * extra) ▸ (Nat.add_comm _ (K * C.initTime)).le)
      fun _ h => h,
    reloc_rep_of_emb (mScr := mScr) (bd := C.spaceBound s₀) hok hflc hflf hxm_rep htb
      (C.bounded hy_rep) (And.left (And.right (C.frontier_le hy_rep))) hfit_pk hy_rep,
    by simpa only [tabW, unrelocRData_relocEmbRMixed] using Nat.mul_le_mul_left K hy_pot,
    fun _ hlt => absurd hlt (Nat.not_lt_zero _)⟩

/-- **Zero-base relocated deterministic Resizable Four-Russians elimination.** When `base = 0`,
relocates every `.load`/`.store`/`.grow` above `[0, tabW Lc Lf)` via `compileMixedRCodeReloc`,
eliminating all caller write/shrink confinement hypotheses. The `(C_bd, extra, build)` bounds hold
independently of `Fits`. -/
theorem elimMixed_resizableStateTransition_reloc_zero (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux aMax cMax wMin K C_bd K_init : ℕ) (tabW extra build : ℕ → ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams (Fin.castAdd 3 i) = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.initCode.ReadsWidth → ¬P'.initCode.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ Lc Lf, tabW Lc Lf ≤ extra Lc Lf ∧
        ((extra Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w Lc Lf : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Resizable.StateTransitionImpl (capRSubroutine Lc Lf P) D w 0
          params s₀),
        max (aMax * Lf) wMin ≤ w →
        ∃ C' : Resizable.StateTransitionImpl P' D w 0 (Fin.append params ![Lc, Lf, w]) s₀,
          (∀ s, C'.spaceBound s = C.spaceBound s + extra Lc Lf) ∧
          (∀ s o, C'.peakSpaceBound s o = tabW Lc Lf + C.peakSpaceBound s o) ∧
          (∀ s x, C'.rep s x → x.frontier ≤ tabW Lc Lf + C.spaceBound s) ∧
          C'.initTime ≤ K * C.initTime + build Lc Lf + K_init * extra Lc Lf ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          ∀ z, C'.potential z = K * C.potential
            ⟨z.regs ∘ Fin.castAdd rAux, fun a => z.mem (a + tabW Lc Lf),
              z.frontier - tabW Lc Lf⟩ := by
  obtain ⟨qTab, nScr, K₀, aMax, cMax, w₀, L, mScr, C_bd, wMin, hmB, hmS, hbounds, hpar⟩ :=
    exists_mixed_resiz_ctx F hε
  have hm1 : 1 ≤ mScr :=
    Nat.le_trans (by decide : 1 ≤ 16) ((Nat.le_add_left 16 _).trans hmB)
  let P' := wrapRSubroutineReloc L.B mScr hmB hmS L.emitOp P
  refine ⟨subAuxCount qTab mScr, aMax, cMax, wMin, max 3 (K₀ + nScr), C_bd, 9,
    L.B.tableWords, fun Lc Lf => max 1 (L.B.extraWords Lc Lf),
    fun Lc Lf => L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 16, P',
    wrapRSubroutine_initParams_ne_baseReg L.B mScr hmB hmS L.emitOp P,
    wrapInitParams_castAdd r_ds qTab mScr P.initParams, rfl,
    fun h => not_or.mpr ⟨wrapRInitPrefixBody_not_readsWidth L.B mScr hmB,
      compileMixedRCodeReloc_not_readsWidth hmS hm1 L.hnw h⟩,
    fun h => compileMixedRCodeReloc_not_readsWidth hmS hm1 L.hnw h,
    hbounds, fun {D w Lc Lf params s₀} C haw' => ?_⟩
  let extra := max 1 (L.B.extraWords Lc Lf)
  let tabW := L.B.tableWords Lc Lf
  let K := max 3 (K₀ + nScr)
  refine ⟨liftedDetImpl (base' := 0) (K := K)
      (initTime' := K * C.initTime + (L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 16) +
        9 * extra)
      L.B P P' rfl rfl C.spaceBound C.peakSpaceBound C.initPotential C.charge C.rep
      C.potential C.encode C.argMatch C.decode (unrelocRData r_ds tabW)
      ((Nat.le_add_right _ _).trans (le_max_right 1 _))
      (fun h => Nat.sub_le_iff_le_add'.mp (by
        simpa only [unrelocRData, zero_add] using And.left (And.right (C.frontier_le h))))
      (fun hr hf hm hb hc => C.rep_supported hr (congrArg (· - tabW) hf)
        (unreloc_mem_agree hm) (unrelocRData_bounded hb) hc)
      (fun hr hf hm hc => C.potential_supported hr (congrArg (· - tabW) hf)
        (unreloc_mem_agree hm) hc)
      C.arguments_fit C.encode_matches (fun _ => rfl)
      (relocZeroDet_init_exec L mScr hmB hm1 hmS rfl rfl C hpar haw' fits_lc_of_wrapInit)
      (relocZeroDet_step_exec L mScr hm1 hmS rfl C hpar haw'),
    fun _ => rfl, fun _ _ => rfl,
    fun _ _ h => by
      obtain ⟨_, _, _, _, hrep, _⟩ := h
      exact Nat.sub_le_iff_le_add'.mp (by
        simpa only [unrelocRData, zero_add] using And.left (And.right (C.frontier_le hrep))),
    le_rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ => rfl⟩

end DetElim

section NonVacuity

private def dblOp : BitOp := fun _ x => x.val + x.val

private def dblProg : Program .standard 2 :=
  [.op (.const 0 2), .op (.load 0 0), .op (.bin .add 0 0 0), .halt 0]

private theorem dblProg_not_readsWidth : ¬dblProg.ReadsWidth := by
  rintro ⟨_, hw, hr⟩
  simp only [dblProg, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> cases hr

private theorem dblProg_eval (k : ℕ) (x : Fin (2 ^ k)) :
    ∃ t ≤ 2 ^ (3 * (k + 1)),
      WordRAM.Executes (3 * (k + 1)) dblProg (.init [k, x.val]) (dblOp k x) t := by
  have h2f : Fits (3 * (k + 1)) 2 :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 3) (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hlt : Fits (3 * (k + 1)) (x.val + x.val) :=
    (show x.val + x.val < 2 * 2 ^ k by omega).trans_le (by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right Nat.two_pos (by omega))
  let d1 := (Data.init (r := 2) [k, x.val]).set 0 2
  let d2 := d1.set 0 x.val
  have h01 : step (3 * (k + 1)) dblProg ⟨0, .init [k, x.val]⟩ = .next ⟨1, d1⟩ := by
    dsimp only [step, dblProg, List.getElem?_cons_zero, Op.eval, Data.put, d1]
    simp only [h2f, ↓reduceIte]
  have h12 : step (3 * (k + 1)) dblProg ⟨1, d1⟩ = .next ⟨2, d2⟩ := by
    dsimp only [step, dblProg, List.getElem?_cons_zero, List.getElem?_cons_succ, Op.eval, d1, d2]
    rw [show d1.regs 0 = 2 from by simp only [d1, Data.set_regs, Function.update_self]]
    rfl
  have h23 : step (3 * (k + 1)) dblProg ⟨2, d2⟩ = .next ⟨3, d2.set 0 (x.val + x.val)⟩ := by
    dsimp only [step, dblProg, List.getElem?_cons_zero, List.getElem?_cons_succ, Op.eval, Op.bin,
      StandardOp.eval, BinOp.eval, Function.comp_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Data.put, Bind.bind, Option.bind]
    have hr0 : d2.regs 0 = x.val := by update_simp [d2]
    simp only [hr0, hlt, ↓reduceIte]
  have hrun : WordRAM.run (3 * (k + 1)) dblProg 4 (.init [k, x.val]) = some (dblOp k x, 4) := by
    simp only [run, State.init, h01, h12, h23]
    rfl
  exact ⟨4, le_trans (by decide : 4 ≤ 8)
    (Nat.pow_le_pow_right Nat.two_pos (by omega : 3 ≤ 3 * (k + 1))),
    WordRAM.Executes.of_run hrun⟩

private theorem dblFamily_compat_ok :
    ∀ j : Fin 1, LookupTableCompatible (![dblOp] j) :=
  Fin.forall_fin_one.mpr ⟨3, by decide, 2, dblProg, dblProg_not_readsWidth, dblProg_eval⟩

private abbrev dblFamily : MixedOpFamily where
  qCompat := 1
  qFriendly := 0
  compat := ![dblOp]
  friendly := Fin.elim0
  compat_ok := dblFamily_compat_ok
  friendly_ok j := j.elim0

private theorem dblSubCode_initParams_inj : Function.Injective ![ (3 : Fin 4) ] := by
  intro a b _
  fin_cases a
  fin_cases b
  rfl

private abbrev dblSubCode :
    Resizable.SubroutineCode (dblFamily.toBasis .standard none none) 4 1 where
  baseReg := 0
  initParams := ⟨![3], dblSubCode_initParams_inj⟩
  input := ![false, true, true, false]
  input_baseReg_false := rfl
  initCode := .op (.copy 0 3)
  code := .seq (.op (.alu (.inr 0) 2 ![1, 2])) (.seq (.grow 3) (.op (.store 3 2)))

private abbrev dblSpec : StateTransitionSpec where
  State := ℕ
  Op := Unit
  Result _ := ℕ
  valid _ _ := True
  step s _ s' a := s' = s + 1 ∧ a = 2

private theorem dbl_initAbove {w base' : ℕ} (hfit : Fits w base') {x₀ : RData 4}
    (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = base')
    (hpar : ∀ j, x₀.regs (dblSubCode.initParams j) = ![base'] j) :
    ∃ y : RData 4, RDemonicExecAbove base' w (base' + 0)
        (capRSubroutine 1 1 dblSubCode).initCode x₀ 1 (· = y) ∧
      (y.Bounded w ∧ y.frontier = base' + 0 ∧ y.regs 0 = base') ∧ 0 ≤ 0 := by
  have hp0 : x₀.regs 3 = base' := hpar 0
  exact ⟨x₀.set 0 (x₀.regs 3), RDemonicExecAbove.op (by omega) (by omega) trivial rfl rfl,
    ⟨hx₀.set (hp0 ▸ hfit), hfr₀, by simp only [RData.set, Function.update_self, hp0]⟩, le_rfl⟩

private theorem dbl_alu_step {w base' s : ℕ} {x : RData 4} (hw2 : Fits w 2)
    (hfr : x.frontier = base' + s) (harg : x.regs 1 = 1 ∧ x.regs 2 = 1) :
    RDemonicExecAbove base' w (base' + (s + 1))
      (.op (capMixedOp 1 1 (.alu (B := dblFamily.toBasis .standard none none) (.inr 0) 2
        ![1, 2]))) x 1 (· = x.set 2 2) := by
  refine RDemonicExecAbove.op (by omega) (by omega) trivial ?_ rfl
  change (dblFamily.toBasis .standard (some 1) (some 1)).interp w (.inr 0)
      (x.regs ∘ ![1, 2]) >>= RData.put w x 2 = some (x.set 2 2)
  have h0 : x.regs (![(1 : Fin 4), 2] 0) = 1 := harg.1
  have h1 : x.regs (![(1 : Fin 4), 2] 1) = 1 := harg.2
  rw [show (dblFamily.toBasis .standard (some 1) (some 1)).interp w (.inr 0)
      (x.regs ∘ ![1, 2]) = some 2 from by
    dsimp only [dblFamily, MixedOpFamily.toBasis, extendBitOps, Function.comp_apply]
    rw [show (0 : Fin (1 + 0)) = Fin.castAdd 0 (0 : Fin 1) from rfl]
    simp only [Fin.addCases_left, Option.all_some, decide_eq_true_eq, h0, h1]
    split_ifs with hc
    · simp only [Matrix.cons_val_zero, dblOp]
    · exact absurd ⟨le_rfl, by decide⟩ hc]
  simp only [Bind.bind, Option.bind, RData.put, hw2, ↓reduceIte]

private theorem dbl_grow_store_step {w base' s : ℕ} {x x1 : RData 4}
    (hbd : x.Bounded w) (hx_fr : x.frontier = base' + s) (hx1_fr : x1.frontier = base' + s)
    (hx1_mem : x1.mem = x.mem) (hx1_r2 : x1.regs 2 = 2) (hfit : Fits w (base' + (s + 1))) :
    RDemonicExecAbove (B := dblFamily.toBasis .standard (some 1) (some 1)) base' w
      (base' + (s + 1)) (.seq (.grow 3) (.op (.store 3 2))) x1 2
      (· = ⟨Function.update x1.regs 3 (base' + s),
        fun a => if a = base' + s then 2 else x.mem a, base' + s + 1⟩) := by
  have hgrow : RDemonicExecAbove (B := dblFamily.toBasis .standard (some 1) (some 1)) base' w
      (base' + (s + 1)) (.grow 3) x1 1 (fun z => ∃ m, DemonicGrow w x1.frontier 1 x1.mem m ∧
        z = ⟨Function.update x1.regs 3 x1.frontier, m, x1.frontier + 1⟩) :=
    RDemonicExecAbove.grow (by omega) (by omega) (hx1_fr ▸ hfit) fun m hm => ⟨m, hm, rfl⟩
  refine hgrow.seq (T₂ := 1) fun z ⟨m, hm, hz⟩ => ?_
  subst hz
  let x2 : RData 4 := ⟨Function.update x1.regs 3 x1.frontier, m, x1.frontier + 1⟩
  have hx2_r3 : x2.regs 3 = base' + s := by simp only [x2, Function.update_self, hx1_fr]
  have hx2_r2 : x2.regs 2 = 2 := by
    dsimp only [x2]
    rw [Function.update_of_ne (by decide), hx1_r2]
  have hst := RDemonicExecAbove.store (B := dblFamily.toBasis .standard (some 1) (some 1))
    (base' := base') (w := w) (L_peak := base' + (s + 1)) (x := x2) 3 2
    (show x1.frontier + 1 ≤ base' + (s + 1) from by omega)
    (hx2_r3 ▸ show base' + s < x1.frontier + 1 from by omega) (hx2_r3 ▸ Nat.le_add_right base' s)
  refine hst.mono le_rfl fun _ hu => hu.trans (RData.ext
    (by simp only [RData.write, x2, hx1_fr]) (funext fun a => ?_)
    (by simp only [RData.write, x2, hx1_fr]))
  simp only [RData.write, Function.update_apply, hx2_r3, hx2_r2]
  split_ifs with ha
  · rfl
  · rcases lt_or_gt_of_ne ha with hlt | hgt
    · exact (hm.1 a (hx1_fr ▸ hlt)).trans (congrFun hx1_mem a)
    · exact (hm.2.2 a (hx1_fr ▸ hgt)).trans (hbd.zero_above (by
        rw [hx_fr]
        omega)).symm

private theorem dbl_stepAbove {w base' : ℕ} (hw2 : Fits w 2) {s : ℕ} {x : RData 4}
    (hrep : x.Bounded w ∧ x.frontier = base' + s ∧ x.regs 0 = base')
    (harg : x.regs 1 = 1 ∧ x.regs 2 = 1) (hfit : Fits w (base' + (s + 1))) :
    ∃ (y : RData 4) (s' a n : ℕ),
      RDemonicExecAbove base' w (base' + (s + 1)) (capRSubroutine 1 1 dblSubCode).code x n
          (· = y) ∧
        (s' = s + 1 ∧ a = 2) ∧ some (y.regs 2) = some a ∧
        (y.Bounded w ∧ y.frontier = base' + s' ∧ y.regs 0 = base') ∧ n + 0 ≤ 3 + 0 := by
  obtain ⟨hbd, hfr, hr0⟩ := hrep
  let x1 := x.set 2 2
  have hbd1 : x1.Bounded w := hbd.set hw2
  have hx1_r2 : x1.regs 2 = 2 := by simp only [x1, RData.set, Function.update_self]
  let yMem : ℕ → ℕ := fun a => if a = base' + s then 2 else x.mem a
  let y : RData 4 := ⟨Function.update x1.regs 3 (base' + s), yMem, base' + s + 1⟩
  have he23 := dbl_grow_store_step (x1 := x1) hbd hfr hfr rfl hx1_r2 hfit
  have hy_bd : y.Bounded w := by
    refine ⟨⟨fun i => ?_, fun a => ?_⟩, hfit, fun a ha => ?_⟩
    · dsimp only [y, RData.toData]
      by_cases hi : i = 3
      · rw [hi, Function.update_self]
        fits
      · simpa only [Function.update_of_ne hi] using hbd1.regs_fits i
    · dsimp only [y, yMem, RData.toData]
      split_ifs
      · exact hw2
      · exact hbd.mem_fits a
    · dsimp only [y, yMem, RData.toData] at ha ⊢
      rw [ite_eq_right_iff.mpr (fun heq => by omega)]
      exact hbd.zero_above (by omega)
  exact ⟨y, s + 1, 2, 3, (dbl_alu_step hw2 hfr harg).seq_eq he23, ⟨rfl, rfl⟩, rfl,
    ⟨hy_bd, Nat.add_assoc base' s 1, by
      dsimp only [y, x1, RData.set]
      update_simp
      exact hr0⟩, le_rfl⟩

private theorem dblDetImpl_frontier_le {w base' s : ℕ} {x : RData 4}
    (h : x.Bounded w ∧ x.frontier = base' + s ∧ x.regs 0 = base') :
    base' ≤ x.frontier ∧ x.frontier ≤ base' + s ∧ x.regs 0 = base' :=
  ⟨by omega, by omega, h.2.2⟩

private theorem dblDetImpl_arguments_fit {w : ℕ} (hw2 : Fits w 2)
    (_s : ℕ) (_o : Unit) (_ : True) (i : Fin 4) :
    (capRSubroutine 1 1 dblSubCode).input i = true → Fits w (![0, 1, 1, 0] i) := by
  intro hi
  fin_cases i
  · contradiction
  · exact (by fits : Fits w 1)
  · exact (by fits : Fits w 1)
  · contradiction

private noncomputable def dblDetImpl (w base' : ℕ) (hw2 : Fits w 2) (hfit : Fits w base') :
    Resizable.StateTransitionImpl (capRSubroutine 1 1 dblSubCode) dblSpec w base' ![base'] 0 where
  spaceBound s := s
  peakSpaceBound s _ := s + 1
  initTime := 1
  charge _ _ := 3
  rep s x := x.Bounded w ∧ x.frontier = base' + s ∧ x.regs 0 = base'
  encode _ := ![0, 1, 1, 0]
  argMatch _ regs := regs 1 = 1 ∧ regs 2 = 1
  decode _ regs := some (regs 2)
  bounded h := h.1
  frontier_le := dblDetImpl_frontier_le
  rep_supported := fun hreg hfr _ hx ⟨_, hfrx, hr0⟩ =>
    ⟨hx, hfr.trans hfrx, (hreg 0 rfl).trans hr0⟩
  potential_supported _ _ _ _ := rfl
  arguments_fit := fun {s} => dblDetImpl_arguments_fit hw2 s
  encode_matches _ _ := ⟨rfl, rfl⟩
  init_exec := fun hx₀ hfr₀ hpar _ =>
    let ⟨y, he, hr, hp⟩ := dbl_initAbove hfit hx₀ hfr₀ hpar
    ⟨y, he.toRDemonicExec, hr, hp, rdemonicExecAbove_mem_agree he⟩
  step_exec := fun _o hrep _ harg hfitp =>
    let ⟨y, s', a, n, he, hst, hdec, hr', ham⟩ := dbl_stepAbove hw2 hrep harg hfitp
    ⟨y, s', a, n, he.toRDemonicExec, hst, hdec, hr', rdemonicExecAbove_mem_agree he, ham⟩

private theorem dblSub_not_rw :
    ¬dblSubCode.initCode.ReadsWidth ∧ ¬dblSubCode.code.ReadsWidth :=
  ⟨by simp only [RCode.ReadsWidth, Op.ReadsWidth, not_false_eq_true], by
    simp only [RCode.ReadsWidth, Op.ReadsWidth, MixedOpFamily.toBasis, extendBitOps, not_or,
      not_false_eq_true, and_self]⟩

private noncomputable def initDataFor {r n : ℕ} (p : Fin n ↪ Fin r) (par : Fin n → ℕ)
    (mem : ℕ → ℕ) (base : ℕ) : RData r :=
  ⟨Function.extend p par (fun _ => 0), mem, base⟩

private theorem initDataFor_bounded {r n w : ℕ} (p : Fin n ↪ Fin r) (par : Fin n → ℕ)
    (mem : ℕ → ℕ) (base : ℕ) (hpar : ∀ j, Fits w (par j))
    (hmem : ∀ a, Fits w (mem a)) (hz : ∀ a ≥ base, mem a = 0) (hfr : Fits w base) :
    (initDataFor p par mem base).Bounded w := by
  refine ⟨⟨fun i => ?_, hmem⟩, hfr, hz⟩
  dsimp only [initDataFor, RData.toData]
  by_cases hi : ∃ j, p j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [p.injective.extend_apply]
    exact hpar j
  · rw [Function.extend_apply' _ _ _ hi]
    exact fits_zero w

private theorem dblRun_step {rAux w base b : ℕ} (hw2 : Fits w 2) (hfit_b : Fits w b)
    (hfit_base : Fits w base) {P' : Resizable.SubroutineCode .standard (4 + rAux) 4}
    (C' : Resizable.StateTransitionImpl P' dblSpec w base (Fin.append ![b] ![1, 1, w]) 0)
    (hdec_eq : C'.decode = fun o regs => (dblDetImpl w b hw2 hfit_b).decode o
      (regs ∘ Fin.castAdd rAux))
    (mem₀ : ℕ → ℕ) (hmem : ∀ a, Fits w (mem₀ a)) (hz : ∀ a ≥ base, mem₀ a = 0)
    (hfit_init : Fits w (base + C'.spaceBound 0))
    (hfit_pk : Fits w (base + C'.peakSpaceBound 0 ())) :
    ∃ y : RData (4 + rAux), C'.decode () y.regs = some 2 ∧ y.regs (Fin.castAdd rAux 2) = 2 ∧
      (∀ addr < base, y.mem addr = mem₀ addr) ∧ C'.rep 1 y := by
  let par := Fin.append ![b] ![1, 1, w]
  let x₀ := initDataFor P'.initParams par mem₀ base
  have h1 : Fits w 1 := by fits
  have hx₀ : x₀.Bounded w := initDataFor_bounded P'.initParams par mem₀ base (fun j => by
    fin_cases j
    · exact hfit_b
    · exact h1
    · exact h1
    · exact Nat.lt_two_pow_self) hmem hz hfit_base
  have hpar₀ : ∀ j, x₀.regs (P'.initParams j) = par j := fun j =>
    P'.initParams.injective.extend_apply par (fun _ => 0) j
  obtain ⟨x₁, _, hrep₁, _, hm₁⟩ := C'.init_exec hx₀ rfl hpar₀ hfit_init
  let x₁' := P'.prepare C'.encode () x₁
  have hx₁' : x₁'.Bounded w :=
    P'.prepare_bounded (C'.bounded hrep₁) (fun i hi => C'.arguments_fit (s := 0) () trivial i hi)
  have hrep₁' : C'.rep 0 x₁' :=
    C'.rep_supported (fun _ hi => P'.prepare_regs_of_not_input hi () x₁) rfl
      (fun _ _ _ => rfl) hx₁' hrep₁
  obtain ⟨y, s', _, _, _, hst, hdec, hrep', hm₂, _⟩ :=
    C'.step_exec () hrep₁' trivial (C'.encode_matches () x₁.regs) hfit_pk
  rw [hst.2] at hdec
  rw [hst.1] at hrep'
  have hreg2 : y.regs (Fin.castAdd rAux 2) = 2 := by
    have h := hdec
    rw [hdec_eq] at h
    exact Option.some.inj h
  exact ⟨y, hdec, hreg2, fun a ha => (hm₂ a ha).trans (hm₁ a ha), hrep'⟩

private example :
    ∃ (rAux K K_init : ℕ) (tabW extra build : ℕ → ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (4 + rAux) 4) (w : ℕ)
      (C' : Resizable.StateTransitionImpl P' dblSpec w 1
        (Fin.append ![1 + tabW 1 1] ![1, 1, w]) 0),
      (¬P'.initCode.ReadsWidth ∧ ¬P'.code.ReadsWidth) ∧ tabW 1 1 ≤ extra 1 1 ∧
      C'.initTime ≤ K * 1 + build 1 1 + K_init * extra 1 1 ∧
      ∃ y : RData (4 + rAux), C'.decode () y.regs = some 2 ∧
        y.regs (Fin.castAdd rAux 2) = 2 ∧ y.mem 0 = 77 := by
  obtain ⟨rAux, aMax, _, wMin, K, _, K_init, tabW, extra, build, P', _, _, _, hnw1, hnw2, hbd,
    helim⟩ := elimMixed_resizableStateTransition dblFamily dblSubCode (ε := 1) one_pos
  let w := max (max 7 wMin) (max (aMax * 1) (extra 1 1 + 4))
  have hw7 : 7 ≤ w := (le_max_left 7 wMin).trans (le_max_left _ _)
  have hw2 : Fits w 2 := by fits
  have hfit_1 : Fits w 1 := by fits
  have htab : tabW 1 1 ≤ extra 1 1 := (hbd 1 1).1
  have hfit : Fits w (1 + 0 + extra 1 1) := by fits
  have hfit_b : Fits w (1 + tabW 1 1) := by fits
  let C := dblDetImpl w (1 + tabW 1 1) hw2 hfit_b
  obtain ⟨C', hsp, hpk, _, hit, _, _, _, hdec_eq, _⟩ := helim (base := 1) (Lc := 1) (Lf := 1) C
    (by omega) (fun hx hf hp _ => dbl_initAbove hfit_b hx hf hp)
    (fun o hr _ ha hf => dbl_stepAbove hw2 hr ha hf)
  let mem₀ : ℕ → ℕ := fun a => if a = 0 then 77 else 0
  have hfit_pk : Fits w (1 + (tabW 1 1 + 1)) := by fits
  obtain ⟨y, hy1, hy2, hym, _⟩ := dblRun_step hw2 hfit_b hfit_1 C' hdec_eq mem₀
    (fun a => by
      dsimp only [mem₀]
      split_ifs <;> fits)
    (fun _ ha => ite_eq_right_iff.mpr fun h => by omega)
    (by simpa only [hsp, C, dblDetImpl, add_assoc] using hfit)
    (by simpa only [hpk, C, dblDetImpl] using hfit_pk)
  exact ⟨rAux, K, K_init, tabW, extra, build, P', w, C',
    ⟨hnw1 dblSub_not_rw.1, hnw2 dblSub_not_rw.2⟩, htab, hit, y, hy1, hy2, hym 0 (by decide)⟩

private example :
    ∃ (rAux K K_init : ℕ) (tabW extra build : ℕ → ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (4 + rAux) 4) (w : ℕ)
      (C' : Resizable.StateTransitionImpl P' dblSpec w 0 (Fin.append ![0] ![1, 1, w]) 0),
      (¬P'.initCode.ReadsWidth ∧ ¬P'.code.ReadsWidth) ∧ tabW 1 1 ≤ extra 1 1 ∧
      C'.initTime ≤ K * 1 + build 1 1 + K_init * extra 1 1 ∧
      ∃ y : RData (4 + rAux), C'.decode () y.regs = some 2 ∧
        y.regs (Fin.castAdd rAux 2) = 2 ∧ y.frontier ≤ tabW 1 1 + 1 := by
  obtain ⟨rAux, aMax, _, wMin, K, _, K_init, tabW, extra, build, P', _, _, _, hnw1, hnw2, hbd,
    helim⟩ := elimMixed_resizableStateTransition_reloc_zero dblFamily dblSubCode
      (ε := 1) one_pos
  let w := max (max 7 wMin) (max (aMax * 1) (extra 1 1 + 3))
  have hw7 : 7 ≤ w := (le_max_left 7 wMin).trans (le_max_left _ _)
  have hw2 : Fits w 2 := by fits
  have htab : tabW 1 1 ≤ extra 1 1 := (hbd 1 1).1
  have hfit : Fits w (0 + extra 1 1) := by fits
  let C := dblDetImpl w 0 hw2 (fits_zero w)
  obtain ⟨C', hsp, hpk, hfr, hit, _, _, _, hdec_eq, _⟩ := helim (Lc := 1) (Lf := 1) C (by omega)
  have hfit_pk : Fits w (0 + (tabW 1 1 + 1)) := by fits
  obtain ⟨y, hy1, hy2, _, hrep'⟩ := dblRun_step hw2 (fits_zero w) (fits_zero w) C'
    hdec_eq (fun _ => 0) (fun _ => fits_zero w) (fun _ _ => rfl)
    (by simpa only [hsp, zero_add, C, dblDetImpl] using hfit)
    (by simpa only [hpk, C, dblDetImpl] using hfit_pk)
  exact ⟨rAux, K, K_init, tabW, extra, build, P', w, C',
    ⟨hnw1 dblSub_not_rw.1, hnw2 dblSub_not_rw.2⟩, htab, hit, y, hy1, hy2, by
      have hyfr := hfr 1 y hrep'
      simpa only [C, dblDetImpl] using hyfr⟩

end NonVacuity

end Cslib.DataStructure.WordRAM.FourRussians
