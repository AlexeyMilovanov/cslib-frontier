/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.FourRussians.StateTransitionResizable

/-!
# Shared Full-Word Resizable Four-Russians Helpers

Provides the shared `logWidth` pair helper, full-word (`L = w`) `Resizable.SubroutineCode` wrappers,
and initialization-prefix execution helper used by
`CslibFrontier/DataStructure/WordRAM/FourRussians/ObliviousReduce.lean`.

## Main definitions

* `Cslib.DataStructure.WordRAM.FourRussians.wrapRSubroutineFullWord`,
  `Cslib.DataStructure.WordRAM.FourRussians.wrapRSubroutineFullWordReloc`: unshifted and
  zero-base relocated full-word (`Lc = 0`, `Lf = w`) `Resizable.SubroutineCode` wrappers.

## Main results

* `Cslib.DataStructure.WordRAM.FourRussians.space_logWidth_bounds`: pairs `bound_of_logWidth` for
  `(extra L, build L)` under `L ≤ logWidth Cw M`.
* `Cslib.DataStructure.WordRAM.FourRussians.wrapRSubroutineFullWord_initParams_ne_baseReg`,
  `Cslib.DataStructure.WordRAM.FourRussians.exists_fw_ctx`,
  `Cslib.DataStructure.WordRAM.FourRussians.fw_lift_par`,
  `Cslib.DataStructure.WordRAM.FourRussians.fw_initPrefix_demonicExec`: full-word (`L = w`)
  parameter-register disjointness, lowering witness extraction, and initialization-prefix
  `RDemonicExec` specification.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.FourRussians Cslib.WordRAM.Resizable
open Cslib.DataStructure.WordRAM

section Friendly

/-- Factor `bound_of_logWidth` for `(extra L, build L)` in the friendly `L ≤ logWidth Cw M`
specializations. -/
theorem space_logWidth_bounds {Cw C₀ : ℕ} {extra build : ℕ → ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hbd : ∀ L : ℕ, ((extra L : ℕ) : ℝ) ≤ (C₀ : ℝ) * (1 + 2 ^ (min δ 1 / (max Cw 1 : ℕ) * L)) ∧
      ((build L : ℕ) : ℝ) ≤ (C₀ : ℝ) * (1 + 2 ^ (min δ 1 / (max Cw 1 : ℕ) * L)))
    {L M : ℕ} (hL : L ≤ logWidth Cw M) :
    ((extra L : ℕ) : ℝ) ≤ ((3 * C₀ : ℕ) : ℝ) * (max M 1 : ℝ) ^ δ ∧
    ((build L : ℕ) : ℝ) ≤ ((3 * C₀ : ℕ) : ℝ) * (max M 1 : ℝ) ^ δ :=
  let ⟨hex, hbd'⟩ := hbd L
  ⟨bound_of_logWidth hδ hL hex, bound_of_logWidth hδ hL hbd'⟩

/-- Full-word (`Lc = 0`, `Lf = w`) wrapped unshifted `SubroutineCode` prepending
`initFullWordParamsCode` and `wrapRInitPrefixBody`. -/
@[expose] def wrapRSubroutineFullWord {F : MixedOpFamily} {qTab nScr r_ds k_init : ℕ}
    (B : BankSpec qTab) (mScr : ℕ) (hmB : B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init) :
    Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k_init where
  baseReg := subBaseReg r_ds qTab mScr
  initParams := ⟨fun j => Fin.castAdd _ (P.initParams j), fun _ _ h =>
    P.initParams.injective (Fin.ext (by
      simpa only [Fin.val_castAdd] using congrArg (Fin.val (n := r_ds + subAuxCount qTab mScr)) h))⟩
  input := Fin.addCases P.input (fun _ => false)
  input_baseReg_false := by
    rw [show subBaseReg r_ds qTab mScr = Fin.natAdd r_ds ⟨2, by
      dsimp only [subAuxCount]
      omega⟩ from Fin.ext rfl, Fin.addCases_right]
  initCode := .seq (.seq (RCode.ofCode (initFullWordParamsCode r_ds qTab mScr))
      (wrapRInitPrefixBody r_ds B mScr hmB))
    (compileMixedRCode hmS emitOp P.initCode)
  code := compileMixedRCode hmS emitOp P.code

/-- Zero-base relocated full-word (`Lc = 0`, `Lf = w`) wrapped `SubroutineCode` lowering mixed
operations via `compileMixedRCodeReloc`. -/
@[expose] def wrapRSubroutineFullWordReloc {F : MixedOpFamily} {qTab nScr r_ds k_init : ℕ}
    (B : BankSpec qTab) (mScr : ℕ) (hmB : B.buildScr ≤ mScr) (hm1 : 1 ≤ mScr)
    (hmS : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init) :
    Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k_init :=
  { wrapRSubroutineFullWord B mScr hmB hmS emitOp P with
    initCode := .seq (.seq (RCode.ofCode (initFullWordParamsCode r_ds qTab mScr))
        (wrapRInitPrefixBody r_ds B mScr hmB))
      (compileMixedRCodeReloc hmS hm1 emitOp P.initCode)
    code := compileMixedRCodeReloc hmS hm1 emitOp P.code }

/-- Full-word wrapped initialization parameter registers are disjoint from `baseReg`. -/
theorem wrapRSubroutineFullWord_initParams_ne_baseReg {F : MixedOpFamily}
    {qTab nScr r_ds k_init : ℕ} (B : BankSpec qTab) (mScr : ℕ) (hmB : B.buildScr ≤ mScr)
    (hmS : nScr ≤ mScr) (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') →
      Fin (F.qCompat + F.qFriendly) → Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') →
      Code .standard r') (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds
      k_init) (j : Fin k_init) :
    (wrapRSubroutineFullWord B mScr hmB hmS emitOp P).initParams j ≠
      (wrapRSubroutineFullWord B mScr hmB hmS emitOp P).baseReg :=
  Fin.ne_of_val_ne (by
    dsimp only [wrapRSubroutineFullWord, subBaseReg]
    change (Fin.castAdd (subAuxCount qTab mScr) (P.initParams j)).val ≠ _
    rw [Fin.val_castAdd]
    omega)

/-- Full-word (`L = w`) lowering witness and `logWidth` overhead bounds from `FullWordFriendly`. -/
theorem exists_fw_ctx (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (qTab nScr K₀ w₀ : ℕ) (L : MixedSubLower F qTab nScr K₀ 1 w₀)
      (mScr C_bd wMin : ℕ) (_ : L.B.buildScr ≤ mScr) (_ : 1 ≤ mScr) (_ : nScr ≤ mScr),
      (∀ w, L.B.tableWords 0 w ≤ max 1 (L.B.extraWords 0 w)) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((max 1 (L.B.extraWords 0 w) : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19 : ℕ) : ℝ) ≤
          (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {w : ℕ}, max (1 * w) wMin ≤ w →
        max (1 * w) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ ∀ t, (L.B.prog t).length ≤ 2 ^ w := by
  obtain ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, hm1, hmS, hc1, htab, hbd, hpar⟩ :=
    exists_fw_lower F hfull Cw hδ 19
  refine ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, hm1, hmS,
    fun w => (htab w).trans (le_max_right 1 _), fun {w M} hw_log => ⟨?_, (hbd hw_log).2⟩,
    fun hwm => ?_⟩
  · rw [Nat.cast_max, Nat.cast_one]
    exact max_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hc1)
      (Real.one_le_rpow (le_max_right _ _) hδ.le)) (hbd hw_log).1
  · obtain ⟨hw0, hw0B, hprog⟩ := hpar ((le_max_right _ _).trans hwm)
    exact ⟨max_le ((le_max_left _ _).trans hwm) hw0, hw0B, hprog⟩

/-- Augment `exists_fw_ctx`'s word-width consequences with `Fits w w`. -/
theorem fw_lift_par {F : MixedOpFamily} {qTab nScr K₀ w₀ wMin w : ℕ}
    {L : MixedSubLower F qTab nScr K₀ 1 w₀}
    (hpar : max (1 * w) wMin ≤ w →
      max (1 * w) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ ∀ t, (L.B.prog t).length ≤ 2 ^ w) :
    max (1 * w) wMin ≤ w →
      max (1 * w) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ Fits w w :=
  fun h => ⟨(hpar h).1, (hpar h).2.1, (hpar h).2.2, Nat.lt_two_pow_self⟩

/-- Execute the full-word parameter setup (`initFullWordParamsCode`) followed by
`wrapRInitPrefixBody`, establishing table representation and auxiliary registers. -/
theorem fw_initPrefix_demonicExec {F : MixedOpFamily} {qTab nScr K₀ w₀ r_ds mScr wMin
    w base L_peak : ℕ} (L : MixedSubLower F qTab nScr K₀ 1 w₀) (hmB : L.B.buildScr ≤ mScr)
    (hpar : max (1 * w) wMin ≤ w →
      max (1 * w) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ ∀ t, (L.B.prog t).length ≤ 2 ^ w)
    (haw' : max (1 * w) wMin ≤ w) {x₀ : RData (r_ds + subAuxCount qTab mScr)}
    (hL_pk : base + max 1 (L.B.extraWords 0 w) ≤ L_peak)
    (hfit_ex1 : Fits w (base + max 1 (L.B.extraWords 0 w))) (hx₀ : x₀.Bounded w)
    (hFr : x₀.frontier = base) :
    max (1 * w) w₀ ≤ w ∧ (L.B.bank base w 0 w).Ok w ∧ Fits w w ∧
      Fits w (base + L.B.tableWords 0 w) ∧
      ∃ x_mid, RDemonicExec (B := .standard) w L_peak
          (.seq (RCode.ofCode (initFullWordParamsCode r_ds qTab mScr))
            (wrapRInitPrefixBody r_ds L.B mScr hmB)) x₀
          (L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19 + 9 * max 1 (L.B.extraWords 0 w))
          (· = x_mid) ∧
        x_mid.Bounded w ∧ x_mid.frontier = base + L.B.tableWords 0 w ∧
        (L.B.bank base w 0 w).Rep x_mid.mem ∧ (∀ a < base, x_mid.mem a = x₀.mem a) ∧
        (∀ j, x_mid.regs (Fin.natAdd r_ds j) =
          subAuxRegs L.B mScr base (L.B.tableWords 0 w) w 0 w j) ∧
        ∀ i : Fin r_ds,
          x_mid.regs (Fin.castAdd (subAuxCount qTab mScr) i) =
            x₀.regs (Fin.castAdd (subAuxCount qTab mScr) i) := by
  obtain ⟨haw, hw0, hprog⟩ := hpar haw'
  obtain ⟨_, hok, hflf, hfsp⟩ := mixed_resiz_bank_ok L (fw_lift_par hpar) haw' hfit_ex1
  obtain ⟨y, hy, hm, hlc, hlf, hw, hp⟩ := initFullWordParamsCode_execWithin
    (r_ds := r_ds) (qTab := qTab) (mScr := mScr) (w := w) x₀.toData
  let x0 : RData (r_ds + subAuxCount qTab mScr) := ⟨y.regs, y.mem, x₀.frontier⟩
  have hx0_bd : x0.Bounded w := ⟨⟨(hy.bounded hx₀.1).1, fun a => by
      change Fits w (y.mem a)
      rw [hm]
      exact hx₀.mem_fits a⟩,
    hx₀.frontier_fits, fun _ ha => by
      change y.mem _ = 0
      rw [hm]
      exact hx₀.zero_above ha⟩
  have h0i (i : Fin r_ds) : x0.regs (Fin.castAdd _ i) = x₀.regs (Fin.castAdd _ i) :=
    hp _
      (Fin.ne_of_val_ne (by
        simp only [subLcReg, Fin.val_castAdd]
        omega))
      (Fin.ne_of_val_ne (by
        simp only [subLfReg, Fin.val_castAdd]
        omega))
      (Fin.ne_of_val_ne (by
        simp only [subWReg, Fin.val_castAdd]
        omega))
  obtain ⟨x_mid, e_pref, hxm_bd, hxm_fr, hxm_rep, hxm_mem, hxm_aux, hxm_left⟩ :=
    wrapRInitPrefixBody_demonicExec L.B hmB hw0 hprog hL_pk hfit_ex1 hx0_bd hFr hlc hlf hw
  have e0 : RDemonicExec (B := .standard) w L_peak
      (RCode.ofCode (initFullWordParamsCode r_ds qTab mScr)) x₀ 3 (· = x0) :=
    RDemonicExec.of_execBounded (by omega) (Nat.zero_le _)
      (ExecBounded.of_execWithin_regOnly ⟨trivial, trivial, trivial⟩ hy)
  refine ⟨haw, hok, hflf, hfsp, x_mid, (e0.seq fun _ h => h ▸ e_pref).mono (by
      have := le_max_right 1 (L.B.extraWords 0 w)
      omega) fun _ h => h, hxm_bd, hxm_fr, hxm_rep,
    fun a ha => (hxm_mem a ha).trans (congrFun hm a), hxm_aux,
    fun i => (hxm_left i).trans (h0i i)⟩

end Friendly

end Cslib.DataStructure.WordRAM.FourRussians
