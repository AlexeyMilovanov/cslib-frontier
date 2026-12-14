/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.FourRussians.StateTransitionResizableRand
public import Mathlib.Data.Nat.BitIndices
import CslibFrontier.Computability.WordRAM.FourRussians.AlgoCorollaries
import CslibFrontier.Tactic.Fits

/-!
# Friendly Space / `L = w` Specializations & Resizable Popcount Stack (`StateTransitionFriendly`)

Specializes deterministic and randomized resizable Four-Russians elimination
(`CslibFrontier/DataStructure/WordRAM/FourRussians/StateTransitionResizable.lean` and
`CslibFrontier/DataStructure/WordRAM/FourRussians/StateTransitionResizableRand.lean`) to log-width
friendly regimes (`L ≤ logWidth Cw M`) and full-word (`L = w`) `FullWordFriendly` operations, and
constructs a concrete resizable popcount-stack witness using `popcountFamily`.

## Main definitions

* `Cslib.DataStructure.WordRAM.FourRussians.PopcountStackOp`,
  `Cslib.DataStructure.WordRAM.FourRussians.PopcountStackOp.Result`,
  `Cslib.DataStructure.WordRAM.FourRussians.popcountStackSpec`: specification for a bounded-word
  stack supporting `push`, `pop`, and `query` returning the total popcount.

## Main results

* `elimFriendly_space_resizableStateTransition`,
  `elimFriendly_space_resizableStateTransition_reloc_zero`,
  `elimFriendly_space_resizableRandStateTransition`,
  `elimFriendly_space_resizableRandStateTransition_reloc_zero`:
  log-width friendly elimination for deterministic and randomized resizable implementations.
* `elimFriendly_fullWord_resizableStateTransition`,
  `elimFriendly_fullWord_resizableStateTransition_reloc_zero`,
  `elimFriendly_fullWord_resizableRandStateTransition`,
  `elimFriendly_fullWord_resizableRandStateTransition_reloc_zero`:
  full-word (`L = w`) friendly elimination for deterministic and randomized resizable
  implementations.
* `Cslib.DataStructure.WordRAM.FourRussians.popcountStackResizable`: concrete end-to-end witness
  compiling `popcountStackSpec` to `Basis.standard`.

## Implementation notes

* `wrapRSubroutineFullWord`, `wrapRSubroutineFullWordReloc`,
  `wrapRSubroutineFullWord_initParams_ne_baseReg`, `exists_fw_ctx`, `fw_lift_par`,
  `fw_initPrefix_demonicExec`, and `space_logWidth_bounds` expose the shared full-word (`L = w`)
  wrapper and initialization-prefix plumbing for downstream resizable elimination modules.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.FourRussians Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.WordRAM
open scoped ENNReal

universe u v z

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

/-- Friendly log-width deterministic Resizable Four-Russians elimination (`Lc = 0`, `Lf = L`),
scoping `L ≤ logWidth Cw M` to the `(extra L, build L)` bounds (`0` outer `Fits` guard). -/
theorem elimFriendly_space_resizableStateTransition (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux aMax wMin K C_bd K_init : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams (Fin.castAdd 3 i) = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧ (¬P.initCode.ReadsWidth →
      ¬P'.initCode.ReadsWidth) ∧ (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ L, tabW L ≤ extra L) ∧ (∀ {L M : ℕ}, L ≤ logWidth Cw M → ((extra L : ℕ) : ℝ) ≤
        (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧ ((build L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base L : ℕ} {params : Fin k_init → ℕ} {s₀ : D.State}
        (C : Resizable.StateTransitionImpl (capRSubroutine 0 L P) D w (base + tabW L) params s₀),
        max (aMax * L) wMin ≤ w → ResizableDetInitAbove (base + tabW L) C →
        ResizableDetStepAbove (base + tabW L) C →
        ∃ C' : Resizable.StateTransitionImpl P' D w base (Fin.append params ![0, L, w]) s₀,
          (∀ s, C'.spaceBound s = C.spaceBound s + extra L) ∧
          (∀ s o, C'.peakSpaceBound s o = tabW L + C.peakSpaceBound s o) ∧
          (∀ s x, C'.rep s x → x.frontier ≤ base + tabW L + C.spaceBound s) ∧
          C'.initTime ≤ K * C.initTime + build L + K_init * extra L ∧
          C'.initPotential = K * C.initPotential ∧ (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          ∀ z, C'.potential z = K * C.potential (z.comap (Fin.castAdd rAux)) :=
  let ⟨rAux, aMax, _, wMin, K, C₀, K_init, tabW, extra, build, P', hpf, hpi, hpin, hnw1, hnw2,
    hbd, helim⟩ := elimMixed_resizableStateTransition F P
      (ε := min δ 1 / (max Cw 1 : ℕ)) (div_pos (lt_min hδ zero_lt_one) (by positivity))
  ⟨rAux, aMax, wMin, K, 3 * C₀, K_init, tabW 0, extra 0, build 0, P', hpf, hpi, hpin, hnw1, hnw2,
    fun L => (hbd 0 L).1, space_logWidth_bounds hδ fun L => by
      simpa only [Nat.mul_zero, pow_zero] using (hbd 0 L).2, helim⟩

/-- Zero-base relocated friendly log-width deterministic Resizable elimination (`0` caller
confinement, `0` outer `Fits` guard). -/
theorem elimFriendly_space_resizableStateTransition_reloc_zero (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux aMax wMin K C_bd K_init : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams (Fin.castAdd 3 i) = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.initCode.ReadsWidth → ¬P'.initCode.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧ (∀ L, tabW L ≤ extra L) ∧
      (∀ {L M : ℕ}, L ≤ logWidth Cw M →
        ((extra L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w L : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Resizable.StateTransitionImpl (capRSubroutine 0 L P) D w 0
          params s₀), max (aMax * L) wMin ≤ w →
        ∃ C' : Resizable.StateTransitionImpl P' D w 0 (Fin.append params ![0, L, w]) s₀,
          (∀ s, C'.spaceBound s = C.spaceBound s + extra L) ∧
          (∀ s o, C'.peakSpaceBound s o = tabW L + C.peakSpaceBound s o) ∧
          (∀ s x, C'.rep s x → x.frontier ≤ tabW L + C.spaceBound s) ∧
          C'.initTime ≤ K * C.initTime + build L + K_init * extra L ∧
          C'.initPotential = K * C.initPotential ∧ (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          ∀ z, C'.potential z = K * C.potential
            ⟨z.regs ∘ Fin.castAdd rAux, fun a => z.mem (a + tabW L), z.frontier - tabW L⟩ :=
  let ⟨rAux, aMax, _, wMin, K, C₀, K_init, tabW, extra, build, P', hpf, hpi, hpin, hnw1, hnw2,
    hbd, helim⟩ := elimMixed_resizableStateTransition_reloc_zero F P
      (ε := min δ 1 / (max Cw 1 : ℕ)) (div_pos (lt_min hδ zero_lt_one) (by positivity))
  ⟨rAux, aMax, wMin, K, 3 * C₀, K_init, tabW 0, extra 0, build 0, P', hpf, hpi, hpin, hnw1, hnw2,
    fun L => (hbd 0 L).1, space_logWidth_bounds hδ fun L => by
      simpa only [Nat.mul_zero, pow_zero] using (hbd 0 L).2, helim⟩

/-- Friendly log-width randomized Resizable Four-Russians elimination (`Lc = 0`, `Lf = L`),
scoping `L ≤ logWidth Cw M` to the `(extra L, build L)` bounds (`0` outer `Fits` guard). -/
theorem elimFriendly_space_resizableRandStateTransition (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init) (Cw : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux aMax wMin K C_bd K_init : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams (Fin.castAdd 3 i) = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.initCode.ReadsWidth → ¬P'.initCode.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧ (∀ L, tabW L ≤ extra L) ∧
      (∀ {L M : ℕ}, L ≤ logWidth Cw M →
        ((extra L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base L : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Resizable.Randomized.StateTransitionImpl (capRSubroutine 0 L P) D w
          (base + tabW L) params s₀), max (aMax * L) wMin ≤ w →
        ResizableRandInitAbove (base + tabW L) C → ResizableRandStepAbove (base + tabW L) C →
        ∃ C' : Resizable.Randomized.StateTransitionImpl P' D w base
            (Fin.append params ![0, L, w]) s₀,
          C'.Seed = C.Seed ∧ HEq C'.seedLaw C.seedLaw ∧ C'.seedSlack = C.seedSlack ∧
          C'.singleState = C.singleState ∧ (∀ s, C'.spaceBound s = C.spaceBound s + extra L) ∧
          (∀ s o, C'.peakSpaceBound s o = tabW L + C.peakSpaceBound s o) ∧
          (∀ θ s x, C'.rep θ s x → x.frontier ≤ base + tabW L + C.spaceBound s) ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + build L + K_init * extra L ∧
          C'.initPotential = K * C.initPotential ∧ (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          HEq C'.potential (fun θ (z : RData (r_ds + rAux)) =>
            K * C.potential θ (z.comap (Fin.castAdd rAux))) :=
  let ⟨rAux, aMax, _, wMin, K, C₀, K_init, tabW, extra, build, P', hpf, hpi, hpin, hnw1, hnw2,
    hbd, helim⟩ := elimMixed_resizableRandStateTransition F P
      (ε := min δ 1 / (max Cw 1 : ℕ)) (div_pos (lt_min hδ zero_lt_one) (by positivity))
  ⟨rAux, aMax, wMin, K, 3 * C₀, K_init, tabW 0, extra 0, build 0, P', hpf, hpi, hpin, hnw1, hnw2,
    fun L => (hbd 0 L).1, space_logWidth_bounds hδ fun L => by
      simpa only [Nat.mul_zero, pow_zero] using (hbd 0 L).2, helim⟩

/-- Zero-base relocated friendly log-width randomized Resizable elimination (`0` caller
confinement, `0` outer `Fits` guard). -/
theorem elimFriendly_space_resizableRandStateTransition_reloc_zero (F : MixedOpFamily)
    {r_ds k_init : ℕ} (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux aMax wMin K C_bd K_init : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams (Fin.castAdd 3 i) = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.initCode.ReadsWidth → ¬P'.initCode.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧ (∀ L, tabW L ≤ extra L) ∧
      (∀ {L M : ℕ}, L ≤ logWidth Cw M →
        ((extra L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w L : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Resizable.Randomized.StateTransitionImpl (capRSubroutine 0 L P) D w
          0 params s₀), max (aMax * L) wMin ≤ w →
        ∃ C' : Resizable.Randomized.StateTransitionImpl P' D w 0
            (Fin.append params ![0, L, w]) s₀,
          C'.Seed = C.Seed ∧ HEq C'.seedLaw C.seedLaw ∧ C'.seedSlack = C.seedSlack ∧
          C'.singleState = C.singleState ∧ (∀ s, C'.spaceBound s = C.spaceBound s + extra L) ∧
          (∀ s o, C'.peakSpaceBound s o = tabW L + C.peakSpaceBound s o) ∧
          (∀ θ s x, C'.rep θ s x → x.frontier ≤ tabW L + C.spaceBound s) ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + build L + K_init * extra L ∧
          C'.initPotential = K * C.initPotential ∧ (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          HEq C'.potential (fun θ (z : RData (r_ds + rAux)) =>
            K * C.potential θ ⟨z.regs ∘ Fin.castAdd rAux, fun a => z.mem (a + tabW L),
              z.frontier - tabW L⟩) :=
  let ⟨rAux, aMax, _, wMin, K, C₀, K_init, tabW, extra, build, P', hpf, hpi, hpin, hnw1, hnw2,
    hbd, helim⟩ := elimMixed_resizableRandStateTransition_reloc_zero F P
      (ε := min δ 1 / (max Cw 1 : ℕ)) (div_pos (lt_min hδ zero_lt_one) (by positivity))
  ⟨rAux, aMax, wMin, K, 3 * C₀, K_init, tabW 0, extra 0, build 0, P', hpf, hpi, hpin, hnw1, hnw2,
    fun L => (hbd 0 L).1, space_logWidth_bounds hδ fun L => by
      simpa only [Nat.mul_zero, pow_zero] using (hbd 0 L).2, helim⟩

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

private theorem fw_unshiftedDet_init_exec {F : MixedOpFamily} {qTab nScr K₀ w₀ r_ds k_init : ℕ}
    (L : MixedSubLower F qTab nScr K₀ 1 w₀) (mScr : ℕ) (hmB : L.B.buildScr ≤ mScr)
    (hmS : nScr ≤ mScr) {P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init}
    {D : StateTransitionSpec.{u, v, z}} {wMin w base : ℕ} {params : Fin k_init → ℕ}
    {s₀ : D.State} (C : Resizable.StateTransitionImpl (capRSubroutine 0 w P) D w
      (base + L.B.tableWords 0 w) params s₀)
    (hpar : max (1 * w) wMin ≤ w →
      max (1 * w) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ ∀ t, (L.B.prog t).length ≤ 2 ^ w)
    (haw' : max (1 * w) wMin ≤ w) (hinit : ResizableDetInitAbove (base + L.B.tableWords 0 w) C)
    {x₀ : RData (r_ds + subAuxCount qTab mScr)} (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = base)
    (hpar₀ : ∀ j, x₀.regs ((wrapRSubroutineFullWord L.B mScr hmB hmS L.emitOp P).initParams j) =
      params j)
    (hfit₀ : Fits w (base + (C.spaceBound s₀ + max 1 (L.B.extraWords 0 w)))) :
    let tabW := L.B.tableWords 0 w
    let extra := max 1 (L.B.extraWords 0 w)
    let K := max 1 (K₀ + nScr)
    ∃ y, RDemonicExec w (base + (C.spaceBound s₀ + extra))
        (wrapRSubroutineFullWord L.B mScr hmB hmS L.emitOp P).initCode x₀
        (K * C.initTime + (L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19) + 9 * extra)
        (· = y) ∧
      (y.Bounded w ∧ base + tabW ≤ y.frontier ∧ (L.B.bank base w 0 w).Rep y.mem ∧
        (∀ j, y.regs (Fin.natAdd r_ds j) = subAuxRegs L.B mScr base tabW w 0 w j) ∧
        C.rep s₀ (y.comap (Fin.castAdd (subAuxCount qTab mScr)))) ∧
      K * C.potential (y.comap (Fin.castAdd (subAuxCount qTab mScr))) ≤ K * C.initPotential ∧
      ∀ addr < base, y.mem addr = x₀.mem addr := by
  let extra := max 1 (L.B.extraWords 0 w)
  let K := max 1 (K₀ + nScr)
  let aux := subAuxRegs L.B mScr base (L.B.tableWords 0 w) w 0 w
  have htab : L.B.tableWords 0 w ≤ extra := (Nat.le_add_right _ _).trans (le_max_right 1 _)
  obtain ⟨haw, hok, hflf, hfsp, x_mid, e_pref, hxm_bd, hxm_fr, hxm_rep, hxm_mem, hxm_aux,
    hxm_left⟩ := fw_initPrefix_demonicExec L hmB hpar haw' (L_peak := base +
      (C.spaceBound s₀ + extra)) (by omega) (by fits) hx₀ hfr₀
  obtain ⟨y, ey, hy_rep, hy_pot⟩ := hinit (hxm_bd.comap _) hxm_fr
    (fun j => (hxm_left (P.initParams j)).trans (hpar₀ j)) (by fits)
  have ey' := compileMixedRCode_demonicExecAbove (x := x_mid.comap (Fin.castAdd _)) L hmS
    haw hok (fits_zero w) hflf hfsp hxm_rep (hxm_bd.comap _)
    (by simpa only [capRSubroutine, add_assoc] using ey)
  have ey_mid : RDemonicExec w (base + (C.spaceBound s₀ + extra))
      (compileMixedRCode hmS L.emitOp P.initCode) x_mid (K * C.initTime)
      (· = embedRData aux y) := by
    rw [embedRData_eq_of aux hxm_aux]
    exact (ey'.mono le_rfl fun _ ⟨_, hu1, hu2, _⟩ => hu1.trans (congrArg _ hu2)).mono_peak
      (by simpa only [add_assoc] using (by omega :
        base + L.B.tableWords 0 w + C.spaceBound s₀ ≤ base + (C.spaceBound s₀ + extra)))
  obtain ⟨_, ⟨_, _, hy1_eq, hrz, _⟩, _⟩ := ey'.exists_post_frontier_le
  exact ⟨embedRData aux y, (e_pref.seq_eq ey_mid).mono (by
      dsimp only [K, extra]
      omega) fun _ h => h,
    unshifted_rep_of_embed hok (fits_zero w) hflf hfsp (C.bounded hy_rep) (C.frontier_le hy_rep).1
      (hy1_eq ▸ hrz) hy_rep,
    by simpa only [comap_embedRData] using Nat.mul_le_mul_left K hy_pot,
    fun a ha => (rdemonicExecAbove_mem_agree ey a (by omega)).trans (hxm_mem a ha)⟩

private theorem fw_relocZeroDet_init_exec {F : MixedOpFamily} {qTab nScr K₀ w₀ r_ds k_init : ℕ}
    (L : MixedSubLower F qTab nScr K₀ 1 w₀) (mScr : ℕ) (hmB : L.B.buildScr ≤ mScr)
    (hm1 : 1 ≤ mScr) (hmS : nScr ≤ mScr)
    {P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init}
    {D : StateTransitionSpec.{u, v, z}} {wMin w : ℕ} {params : Fin k_init → ℕ} {s₀ : D.State}
    (C : Resizable.StateTransitionImpl (capRSubroutine 0 w P) D w 0 params s₀)
    (hpar : max (1 * w) wMin ≤ w →
      max (1 * w) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ ∀ t, (L.B.prog t).length ≤ 2 ^ w)
    (haw' : max (1 * w) wMin ≤ w) {x₀ : RData (r_ds + subAuxCount qTab mScr)}
    (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = 0)
    (hpar₀ : ∀ j, x₀.regs ((wrapRSubroutineFullWordReloc L.B mScr hmB hm1 hmS
      L.emitOp P).initParams j) = params j)
    (hfit₀ : Fits w (0 + (C.spaceBound s₀ + max 1 (L.B.extraWords 0 w)))) :
    let tabW := L.B.tableWords 0 w
    let extra := max 1 (L.B.extraWords 0 w)
    let K := max 3 (K₀ + nScr)
    ∃ y, RDemonicExec w (0 + (C.spaceBound s₀ + extra))
        (wrapRSubroutineFullWordReloc L.B mScr hmB hm1 hmS L.emitOp P).initCode x₀
        (K * C.initTime + (L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19) + 9 * extra)
        (· = y) ∧
      (y.Bounded w ∧ 0 + tabW ≤ y.frontier ∧ (L.B.bank 0 w 0 w).Rep y.mem ∧
        (∀ j, y.regs (Fin.natAdd r_ds j) = subAuxRegs L.B mScr 0 tabW w 0 w j) ∧
        C.rep s₀ (unrelocRData r_ds tabW y)) ∧
      K * C.potential (unrelocRData r_ds tabW y) ≤ K * C.initPotential ∧
      ∀ addr < 0, y.mem addr = x₀.mem addr := by
  let extra := max 1 (L.B.extraWords 0 w)
  let tabW := L.B.tableWords 0 w
  let K := max 3 (K₀ + nScr)
  have htab : tabW ≤ extra := (Nat.le_add_right _ _).trans (le_max_right 1 _)
  obtain ⟨haw, hok, hflf, _, x_mid, e_pref, hxm_bd, hxm_fr, hxm_rep, _, hxm_aux, hxm_left⟩ :=
    fw_initPrefix_demonicExec L hmB hpar haw' (base := 0) (L_peak := 0 + (C.spaceBound s₀ + extra))
      (by omega) (by fits) hx₀ hfr₀
  obtain ⟨y, ey, hy_rep, hy_pot, _⟩ := C.init_exec (unrelocRData_bounded hxm_bd)
    (Nat.sub_eq_zero_of_le (by omega : x_mid.frontier ≤ tabW))
    (fun j => (hxm_left (P.initParams j)).trans (hpar₀ j)) (by fits)
  have htb : ∀ a < tabW, Fits w (x_mid.mem a) := fun a _ => hxm_bd.mem_fits a
  have hfit_pk : Fits w (C.spaceBound s₀ + tabW) := by fits
  have ey' := compileMixedRCodeReloc_demonicExec (L_peak := C.spaceBound s₀) L hmS hm1 haw
    hok (fits_zero w) hflf hxm_rep htb le_rfl hfit_pk (unrelocRData_bounded hxm_bd)
    (by simpa only [capRSubroutine, zero_add] using ey)
  have ey_mid : RDemonicExec w (0 + (C.spaceBound s₀ + extra))
      (compileMixedRCodeReloc hmS hm1 L.emitOp P.initCode) x_mid (K * C.initTime)
      (· = relocEmbRMixed L.B r_ds mScr tabW w 0 w x_mid.mem y) := by
    have h0 := (ey'.mono le_rfl fun _ ⟨_, hu1, hu2, _⟩ => hu1.trans (congrArg _ hu2)).mono_peak
      (by omega : C.spaceBound s₀ + tabW ≤ 0 + (C.spaceBound s₀ + extra))
    rwa [relocEmbRMixed_unreloc L.B (by omega : tabW ≤ x_mid.frontier) hxm_aux] at h0
  exact ⟨relocEmbRMixed L.B r_ds mScr tabW w 0 w x_mid.mem y,
    (e_pref.seq_eq ey_mid).mono (by
      dsimp only [K, extra]
      omega) fun _ h => h,
    reloc_rep_of_emb (mScr := mScr) (bd := C.spaceBound s₀) hok (fits_zero w) hflf hxm_rep htb
      (C.bounded hy_rep) (And.left (And.right (C.frontier_le hy_rep))) hfit_pk hy_rep,
    by simpa only [tabW, unrelocRData_relocEmbRMixed] using Nat.mul_le_mul_left K hy_pot,
    fun _ hlt => absurd hlt (Nat.not_lt_zero _)⟩

private theorem fw_unshiftedRand_init_exec {F : MixedOpFamily} {qTab nScr K₀ w₀ r_ds k_init : ℕ}
    (L : MixedSubLower F qTab nScr K₀ 1 w₀) (mScr : ℕ) (hmB : L.B.buildScr ≤ mScr)
    (hmS : nScr ≤ mScr) {P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init}
    {D : StateTransitionSpec.{u, v, z}} {wMin w base : ℕ} {params : Fin k_init → ℕ}
    {s₀ : D.State} (C : Resizable.Randomized.StateTransitionImpl (capRSubroutine 0 w P) D w
      (base + L.B.tableWords 0 w) params s₀)
    (hpar : max (1 * w) wMin ≤ w →
      max (1 * w) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ ∀ t, (L.B.prog t).length ≤ 2 ^ w)
    (haw' : max (1 * w) wMin ≤ w) (hinit : ResizableRandInitAbove (base + L.B.tableWords 0 w) C)
    {x₀ : RData (r_ds + subAuxCount qTab mScr)} (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = base)
    (hpar₀ : ∀ j, x₀.regs ((wrapRSubroutineFullWord L.B mScr hmB hmS L.emitOp P).initParams j) =
      params j)
    (hfit₀ : Fits w (base + (C.spaceBound s₀ + max 1 (L.B.extraWords 0 w)))) :
    let aux := subAuxRegs L.B mScr base (L.B.tableWords 0 w) w 0 w
    let K := max 1 (K₀ + nScr)
    let extra := max 1 (L.B.extraWords 0 w)
    ∃ ν₀ : PMF (C.Seed × RData (r_ds + subAuxCount qTab mScr)),
      ExecRCodeDist w (wrapRSubroutineFullWord L.B mScr hmB hmS L.emitOp P).initCode x₀
        (ν₀.map Prod.snd) ((K : ℝ≥0∞) * C.initTime + (L.B.buildTime 0 w + bankSpanTime qTab +
          mScr + 19) + 9 * extra) (base + (C.spaceBound s₀ + extra)) ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw s₀ θ) ∧
      ∀ p ∈ ν₀.support, (p.2.Bounded w ∧ base + L.B.tableWords 0 w ≤ p.2.frontier ∧
        (L.B.bank base w 0 w).Rep p.2.mem ∧ (∀ j, p.2.regs (Fin.natAdd r_ds j) = aux j) ∧
        C.rep p.1 s₀ (p.2.comap (Fin.castAdd (subAuxCount qTab mScr)))) ∧
        K * C.potential p.1 (p.2.comap (Fin.castAdd (subAuxCount qTab mScr))) ≤
          K * C.initPotential ∧ ∀ addr < base, p.2.mem addr = x₀.mem addr := by
  intro aux K extra
  have htab : L.B.tableWords 0 w ≤ extra := (Nat.le_add_right _ _).trans (le_max_right 1 _)
  obtain ⟨haw, hok, hflf, hfsp, x_mid, e_pref, hxm_bd, hxm_fr, hxm_rep, hxm_mem, hxm_aux,
    hxm_left⟩ := fw_initPrefix_demonicExec L hmB hpar haw'
      (L_peak := base + (C.spaceBound s₀ + extra)) (by omega) (by fits) hx₀ hfr₀
  obtain ⟨ν₀, hdist, hseed, hp₀⟩ := hinit (hxm_bd.comap _) hxm_fr
    (fun j => (hxm_left (P.initParams j)).trans (hpar₀ j)) (by fits)
  obtain ⟨hc_dist, hsupp⟩ := compileMixedRCode_execRCodeDistAbove
    (x := x_mid.comap (Fin.castAdd _)) L hmS haw hok (fits_zero w) hflf hfsp hxm_rep
    (hxm_bd.comap _) (by simpa only [capRSubroutine, add_assoc] using hdist)
  have hc_mid : ExecRCodeDist w (compileMixedRCode hmS L.emitOp P.initCode) x_mid
      (PMF.map (embedRData aux) (PMF.map Prod.snd ν₀)) (↑K * C.initTime)
      (base + (C.spaceBound s₀ + extra)) := by
    rw [embedRData_eq_of aux hxm_aux]
    exact hc_dist.mono_peak (by simpa only [add_assoc] using (by omega :
      base + L.B.tableWords 0 w + C.spaceBound s₀ ≤ base + (C.spaceBound s₀ + extra)))
  refine ⟨ν₀.map (Prod.map id (embedRData aux)),
      (((ExecRCodeDist.of_demonicExec e_pref).mono_peak le_rfl).seq_pure hc_mid).congr_dist
      (by simp only [PMF.map_comp, Function.comp_def, Prod.map_snd]) (le_of_eq (by
        rw [add_comm]
        simp only [K, extra, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc])),
    by simpa only [PMF.map_comp, Function.comp_def, Prod.map_fst, id_eq] using hseed, fun p hm =>
      let ⟨q, hqm, hq_eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
      let ⟨hq_rep, hq_pot⟩ := hp₀ q hqm
      let hq_inv := hsupp q.2 ((PMF.mem_support_map_iff _ _ _).mpr ⟨q, hqm, rfl⟩)
      hq_eq ▸ ⟨unshifted_rep_of_embed hok (fits_zero w) hflf hfsp hq_inv.2
          (C.frontier_le hq_rep).1 hq_inv.1 hq_rep,
        by simpa only [comap_embedRData, Prod.map_fst, Prod.map_snd, id_eq] using
          Nat.mul_le_mul_left K hq_pot,
        fun a ha => (hdist.mem_agree q.2 ((PMF.mem_support_map_iff _ _ _).mpr ⟨q, hqm, rfl⟩) a
          (by omega)).trans (hxm_mem a ha)⟩⟩

private theorem fw_relocZeroRand_init_exec {F : MixedOpFamily} {qTab nScr K₀ w₀ r_ds k_init : ℕ}
    (L : MixedSubLower F qTab nScr K₀ 1 w₀) (mScr : ℕ) (hmB : L.B.buildScr ≤ mScr)
    (hm1 : 1 ≤ mScr) (hmS : nScr ≤ mScr) {P : Resizable.SubroutineCode (F.toBasis .standard
      none none) r_ds k_init} {D : StateTransitionSpec.{u, v, z}} {wMin w : ℕ}
    {params : Fin k_init → ℕ} {s₀ : D.State} (C : Resizable.Randomized.StateTransitionImpl
      (capRSubroutine 0 w P) D w 0 params s₀)
    (hpar : max (1 * w) wMin ≤ w →
      max (1 * w) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ ∀ t, (L.B.prog t).length ≤ 2 ^ w)
    (haw' : max (1 * w) wMin ≤ w) {x₀ : RData (r_ds + subAuxCount qTab mScr)}
    (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = 0)
    (hpar₀ : ∀ j, x₀.regs ((wrapRSubroutineFullWordReloc L.B mScr hmB hm1 hmS
      L.emitOp P).initParams j) = params j)
    (hfit₀ : Fits w (0 + (C.spaceBound s₀ + max 1 (L.B.extraWords 0 w)))) :
    let extra := max 1 (L.B.extraWords 0 w)
    let K := max 3 (K₀ + nScr)
    ∃ ν₀ : PMF (C.Seed × RData (r_ds + subAuxCount qTab mScr)),
      ExecRCodeDist w (wrapRSubroutineFullWordReloc L.B mScr hmB hm1 hmS L.emitOp P).initCode x₀
        (ν₀.map Prod.snd) ((K : ℝ≥0∞) * C.initTime + (L.B.buildTime 0 w + bankSpanTime qTab +
          mScr + 19) + 9 * extra) (0 + (C.spaceBound s₀ + extra)) ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw s₀ θ) ∧
      ∀ p ∈ ν₀.support, (p.2.Bounded w ∧ 0 + L.B.tableWords 0 w ≤ p.2.frontier ∧
        (L.B.bank 0 w 0 w).Rep p.2.mem ∧ (∀ j, p.2.regs (Fin.natAdd r_ds j) =
          subAuxRegs L.B mScr 0 (L.B.tableWords 0 w) w 0 w j) ∧
        C.rep p.1 s₀ (unrelocRData r_ds (L.B.tableWords 0 w) p.2)) ∧
        K * C.potential p.1 (unrelocRData r_ds (L.B.tableWords 0 w) p.2) ≤ K * C.initPotential ∧
        ∀ addr < 0, p.2.mem addr = x₀.mem addr := by
  intro extra K
  let tabW := L.B.tableWords 0 w
  have htab : tabW ≤ extra := (Nat.le_add_right _ _).trans (le_max_right 1 _)
  obtain ⟨haw, hok, hflf, _, x_mid, e_pref, hxm_bd, _, hxm_rep, _, hxm_aux, hxm_left⟩ :=
    fw_initPrefix_demonicExec L hmB hpar haw' (base := 0) (L_peak := 0 + (C.spaceBound s₀ + extra))
      (by omega) (by fits) hx₀ hfr₀
  obtain ⟨ν₀, hdist, hseed, hp₀⟩ := C.init_exec (unrelocRData_bounded hxm_bd)
    (Nat.sub_eq_zero_of_le (by omega : x_mid.frontier ≤ tabW))
    (fun j => (hxm_left (P.initParams j)).trans (hpar₀ j)) (by fits)
  obtain ⟨hc_dist, _⟩ := compileMixedRCodeReloc_execRCodeDist (L_peak := C.spaceBound s₀)
    L hmS hm1 haw hok (fits_zero w) hflf hxm_rep (fun a _ => hxm_bd.mem_fits a) le_rfl (by fits)
    (unrelocRData_bounded hxm_bd) (by simpa only [capRSubroutine, zero_add] using hdist)
  have hc_mid : ExecRCodeDist w (compileMixedRCodeReloc hmS hm1 L.emitOp P.initCode) x_mid
      (PMF.map (relocEmbRMixed L.B r_ds mScr tabW w 0 w x_mid.mem) (PMF.map Prod.snd ν₀))
      (↑K * C.initTime) (0 + (C.spaceBound s₀ + extra)) := by
    have h0 := hc_dist.mono_peak (by omega : C.spaceBound s₀ + tabW ≤ 0 + (C.spaceBound s₀ + extra))
    rwa [relocEmbRMixed_unreloc L.B (by omega : tabW ≤ x_mid.frontier) hxm_aux] at h0
  refine ⟨ν₀.map (Prod.map id (relocEmbRMixed L.B r_ds mScr tabW w 0 w x_mid.mem)),
    (((ExecRCodeDist.of_demonicExec e_pref).mono_peak le_rfl).seq_pure hc_mid).congr_dist
      (by simp only [PMF.map_comp, Function.comp_def, Prod.map_snd]) (le_of_eq (by
        rw [add_comm]
        simp only [K, extra, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc])),
    by simpa only [PMF.map_comp, Function.comp_def, Prod.map_fst, id_eq] using hseed, fun p hm =>
      let ⟨q, hqm, hq_eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
      let ⟨hq_rep, hq_pot, _⟩ := hp₀ q hqm
      hq_eq ▸ ⟨reloc_rep_of_emb (mScr := mScr) (bd := C.spaceBound s₀) hok (fits_zero w) hflf
          hxm_rep (fun a _ => hxm_bd.mem_fits a) (C.bounded hq_rep) (C.frontier_le hq_rep).2.1
          (by fits) hq_rep,
        by simpa only [Prod.map_fst, Prod.map_snd, id_eq, tabW, unrelocRData_relocEmbRMixed] using
          Nat.mul_le_mul_left K hq_pot, fun _ hlt => absurd hlt (Nat.not_lt_zero _)⟩⟩

/-- Full-word `L = w` deterministic Resizable Four-Russians elimination under `FullWordFriendly`,
preserving unchanged initialization parameters `params : Fin k_init → ℕ` (`¬P.code.ReadsWidth →
¬P'.code.ReadsWidth`). Scopes `w ≤ logWidth Cw M` to the `(extra w, build w)` bounds. -/
theorem elimFriendly_fullWord_resizableStateTransition (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init) (Cw : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C_bd K_init : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) k_init),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams i = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧ (∀ w, tabW w ≤ extra w) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Resizable.StateTransitionImpl (capRSubroutine 0 w P) D w
          (base + tabW w) params s₀), wMin ≤ w →
        ResizableDetInitAbove (base + tabW w) C → ResizableDetStepAbove (base + tabW w) C →
        ∃ C' : Resizable.StateTransitionImpl P' D w base params s₀,
          (∀ s, C'.spaceBound s = C.spaceBound s + extra w) ∧
          (∀ s o, C'.peakSpaceBound s o = tabW w + C.peakSpaceBound s o) ∧
          (∀ s x, C'.rep s x → x.frontier ≤ base + tabW w + C.spaceBound s) ∧
          C'.initTime ≤ K * C.initTime + build w + K_init * extra w ∧
          C'.initPotential = K * C.initPotential ∧ (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          ∀ z, C'.potential z = K * C.potential (z.comap (Fin.castAdd rAux)) := by
  obtain ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, _, hmS, htab, hbd_log, hpar⟩ :=
    exists_fw_ctx F hfull Cw hδ
  let P' := wrapRSubroutineFullWord L.B mScr hmB hmS L.emitOp P
  refine ⟨subAuxCount qTab mScr, wMin, max 1 (K₀ + nScr), C_bd, 9, L.B.tableWords 0,
    fun w => max 1 (L.B.extraWords 0 w),
    fun w => L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19, P',
    wrapRSubroutineFullWord_initParams_ne_baseReg L.B mScr hmB hmS L.emitOp P,
    fun _ => rfl, rfl, fun h => compileMixedRCode_not_readsWidth hmS L.hnw h, htab, hbd_log,
    fun {D w base params s₀} C hwm hinit hstep => ?_⟩
  let extra := max 1 (L.B.extraWords 0 w)
  let K := max 1 (K₀ + nScr)
  have haw' : max (1 * w) wMin ≤ w := max_le (Nat.one_mul w).le hwm
  refine ⟨liftedDetImpl (base' := base) (K := K) (initTime' := K * C.initTime +
      (L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19) + 9 * extra)
      L.B P P' rfl rfl C.spaceBound C.peakSpaceBound C.initPotential C.charge C.rep
      C.potential C.encode C.argMatch C.decode (RData.comap (Fin.castAdd _)) (htab w)
      (fun h => by simpa only [RData.comap_frontier] using And.left (And.right (C.frontier_le h)))
      (fun hr hf hm hb hc => C.rep_supported hr hf (fun a _ ha2 => hm a (by omega) ha2)
        (hb.comap _) hc)
      (fun hr hf hm hc => C.potential_supported hr hf (fun a _ ha2 => hm a (by omega) ha2) hc)
      C.arguments_fit C.encode_matches (fun _ => rfl)
      (fw_unshiftedDet_init_exec L mScr hmB hmS C hpar haw' hinit)
      (unshiftedDet_step_exec L mScr hmS rfl C (fw_lift_par hpar) haw' hstep),
    fun _ => rfl, fun _ _ => rfl, fun _ _ h => by
      obtain ⟨_, _, _, _, hrep, _⟩ := h
      simpa only [RData.comap_frontier] using And.left (And.right (C.frontier_le hrep)),
    le_rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ => rfl⟩

/-- Zero-base relocated full-word `L = w` deterministic Resizable Four-Russians elimination (`0`
caller confinement, unchanged `params : Fin k_init → ℕ`). -/
theorem elimFriendly_fullWord_resizableStateTransition_reloc_zero (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init) (Cw : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C_bd K_init : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) k_init),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams i = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧ (∀ w, tabW w ≤ extra w) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Resizable.StateTransitionImpl (capRSubroutine 0 w P) D w 0
          params s₀), wMin ≤ w →
        ∃ C' : Resizable.StateTransitionImpl P' D w 0 params s₀,
          (∀ s, C'.spaceBound s = C.spaceBound s + extra w) ∧
          (∀ s o, C'.peakSpaceBound s o = tabW w + C.peakSpaceBound s o) ∧
          (∀ s x, C'.rep s x → x.frontier ≤ tabW w + C.spaceBound s) ∧
          C'.initTime ≤ K * C.initTime + build w + K_init * extra w ∧
          C'.initPotential = K * C.initPotential ∧ (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          ∀ z, C'.potential z = K * C.potential
            ⟨z.regs ∘ Fin.castAdd rAux, fun a => z.mem (a + tabW w), z.frontier - tabW w⟩ := by
  obtain ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, hm1, hmS, htab, hbd_log, hpar⟩ :=
    exists_fw_ctx F hfull Cw hδ
  let P' := wrapRSubroutineFullWordReloc L.B mScr hmB hm1 hmS L.emitOp P
  refine ⟨subAuxCount qTab mScr, wMin, max 3 (K₀ + nScr), C_bd, 9, L.B.tableWords 0,
    fun w => max 1 (L.B.extraWords 0 w),
    fun w => L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19, P',
    wrapRSubroutineFullWord_initParams_ne_baseReg L.B mScr hmB hmS L.emitOp P,
    fun _ => rfl, rfl, fun h => compileMixedRCodeReloc_not_readsWidth hmS hm1 L.hnw h, htab,
    hbd_log, fun {D w params s₀} C hwm => ?_⟩
  let extra := max 1 (L.B.extraWords 0 w)
  let tabW := L.B.tableWords 0 w
  let K := max 3 (K₀ + nScr)
  have hfr_le {s : D.State} {x : RData (r_ds + subAuxCount qTab mScr)}
      (h : C.rep s (unrelocRData r_ds tabW x)) : x.frontier ≤ tabW + C.spaceBound s :=
    Nat.sub_le_iff_le_add'.mp (by simpa only [unrelocRData, zero_add] using (C.frontier_le h).2.1)
  refine ⟨liftedDetImpl (base' := 0) (K := K) (initTime' := K * C.initTime + (L.B.buildTime 0 w +
      bankSpanTime qTab + mScr + 19) + 9 * extra) L.B P P' rfl rfl C.spaceBound C.peakSpaceBound
      C.initPotential C.charge C.rep C.potential C.encode C.argMatch C.decode (unrelocRData r_ds
      tabW) (htab w) (fun h => by simpa only [zero_add] using hfr_le h)
      (fun hr hf hm hb hc => C.rep_supported hr (congrArg (· - tabW) hf) (unreloc_mem_agree hm)
        (unrelocRData_bounded hb) hc) (fun hr hf hm hc => C.potential_supported hr (congrArg
        (· - tabW) hf) (unreloc_mem_agree hm) hc) C.arguments_fit C.encode_matches (fun _ => rfl)
      (fw_relocZeroDet_init_exec L mScr hmB hm1 hmS C hpar (max_le (Nat.one_mul w).le hwm))
      (relocZeroDet_step_exec L mScr hm1 hmS rfl C (fw_lift_par hpar)
        (max_le (Nat.one_mul w).le hwm)),
    fun _ => rfl, fun _ _ => rfl, fun _ _ h => by
      obtain ⟨_, _, _, _, hrep, _⟩ := h
      exact hfr_le hrep,
    le_rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ => rfl⟩

/-- Full-word `L = w` randomized Resizable Four-Russians elimination under `FullWordFriendly`,
preserving `Seed`, `seedLaw`, `seedSlack`, `singleState`, and unchanged `params`. -/
theorem elimFriendly_fullWord_resizableRandStateTransition (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init) (Cw : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C_bd K_init : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) k_init),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams i = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧ (∀ w, tabW w ≤ extra w) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Resizable.Randomized.StateTransitionImpl (capRSubroutine 0 w P) D w
          (base + tabW w) params s₀), wMin ≤ w → ResizableRandInitAbove (base + tabW w) C →
        ResizableRandStepAbove (base + tabW w) C →
        ∃ C' : Resizable.Randomized.StateTransitionImpl P' D w base params s₀,
          C'.Seed = C.Seed ∧ HEq C'.seedLaw C.seedLaw ∧ C'.seedSlack = C.seedSlack ∧
          C'.singleState = C.singleState ∧ (∀ s, C'.spaceBound s = C.spaceBound s + extra w) ∧
          (∀ s o, C'.peakSpaceBound s o = tabW w + C.peakSpaceBound s o) ∧
          (∀ θ s x, C'.rep θ s x → x.frontier ≤ base + tabW w + C.spaceBound s) ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + build w + K_init * extra w ∧
          C'.initPotential = K * C.initPotential ∧ (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          HEq C'.potential (fun θ (z : RData (r_ds + rAux)) =>
            K * C.potential θ (z.comap (Fin.castAdd rAux))) := by
  obtain ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, _, hmS, htab, hbd_log, hpar⟩ :=
    exists_fw_ctx F hfull Cw hδ
  let P' := wrapRSubroutineFullWord L.B mScr hmB hmS L.emitOp P
  refine ⟨subAuxCount qTab mScr, wMin, max 1 (K₀ + nScr), C_bd, 9, L.B.tableWords 0,
    fun w => max 1 (L.B.extraWords 0 w), fun w => L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19,
    P', wrapRSubroutineFullWord_initParams_ne_baseReg L.B mScr hmB hmS L.emitOp P,
    fun _ => rfl, rfl, fun h => compileMixedRCode_not_readsWidth hmS L.hnw h, htab, hbd_log,
    fun {D w base params s₀} C hwm hinit hstep => ?_⟩
  let aux := subAuxRegs L.B mScr base (L.B.tableWords 0 w) w 0 w
  let K := max 1 (K₀ + nScr)
  let extra := max 1 (L.B.extraWords 0 w)
  have haw' : max (1 * w) wMin ≤ w := max_le (Nat.one_mul w).le hwm
  refine ⟨liftedRandImpl (base' := base) (K := K) (initTime' := (K : ℝ≥0∞) * C.initTime +
      (L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19) + 9 * extra) L.B P P' rfl rfl C.Seed
      C.seedLaw C.seedSlack C.seedSlack_ne_top C.singleState C.spaceBound C.peakSpaceBound
      C.initPotential C.charge C.rep C.potential C.encode C.argMatch C.decode (RData.comap
      (Fin.castAdd _)) (fun _ => embedRData aux) (fun _ d => comap_embedRData aux d) (fun o _ d =>
      congrArg (C.decode o) (funext fun i => Fin.append_left _ _ i)) (htab w) (fun h => by
        simpa only [RData.comap_frontier] using (C.frontier_le h).2.1) (fun hr hf hm hb hc =>
        C.rep_supported hr hf (fun a _ ha2 => hm a (by omega) ha2) (hb.comap _) hc)
      (fun hr hf hm hc => C.potential_supported hr hf (fun a _ ha2 => hm a (by omega) ha2) hc)
      C.arguments_fit C.encode_matches (fun _ => rfl) (fun h => by simpa only [add_assoc] using h)
      (fw_unshiftedRand_init_exec L mScr hmB hmS C hpar haw' hinit) (unshiftedRand_step_exec L mScr
        hmS rfl C (fw_lift_par hpar) haw' hstep), rfl, HEq.rfl, rfl, rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ _ h => by
      obtain ⟨_, _, _, _, hrep, _⟩ := h
      simpa only [RData.comap_frontier] using (C.frontier_le hrep).2.1,
    le_of_eq (by simp only [liftedRandImpl, Nat.cast_add, Nat.cast_ofNat, K, extra]), rfl,
    fun _ _ => rfl, rfl, rfl, HEq.rfl⟩

/-- Zero-base relocated full-word `L = w` randomized Resizable Four-Russians elimination (`0`
caller confinement, unchanged `params : Fin k_init → ℕ`). -/
theorem elimFriendly_fullWord_resizableRandStateTransition_reloc_zero (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init) (Cw : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C_bd K_init : ℕ) (tabW extra build : ℕ → ℕ) (P' : Resizable.SubroutineCode
      .standard (r_ds + rAux) k_init), (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams i = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧ (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth)
      ∧ (∀ w, tabW w ≤ extra w) ∧ (∀ {w M : ℕ}, w ≤ logWidth Cw M → ((extra w : ℕ) : ℝ) ≤
        (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧ ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w : ℕ} {params : Fin k_init → ℕ} {s₀ : D.State}
        (C : Resizable.Randomized.StateTransitionImpl (capRSubroutine 0 w P) D w 0 params s₀),
        wMin ≤ w → ∃ C' : Resizable.Randomized.StateTransitionImpl P' D w 0 params s₀,
          C'.Seed = C.Seed ∧ HEq C'.seedLaw C.seedLaw ∧ C'.seedSlack = C.seedSlack ∧
          C'.singleState = C.singleState ∧ (∀ s, C'.spaceBound s = C.spaceBound s + extra w) ∧
          (∀ s o, C'.peakSpaceBound s o = tabW w + C.peakSpaceBound s o) ∧
          (∀ θ s x, C'.rep θ s x → x.frontier ≤ tabW w + C.spaceBound s) ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + build w + K_init * extra w ∧
          C'.initPotential = K * C.initPotential ∧ (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧ HEq C'.potential
            (fun θ (z : RData (r_ds + rAux)) => K * C.potential θ ⟨z.regs ∘ Fin.castAdd rAux,
              fun a => z.mem (a + tabW w), z.frontier - tabW w⟩) := by
  obtain ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, hm1, hmS, htab, hbd_log, hpar⟩ :=
    exists_fw_ctx F hfull Cw hδ
  let P' := wrapRSubroutineFullWordReloc L.B mScr hmB hm1 hmS L.emitOp P
  refine ⟨subAuxCount qTab mScr, wMin, max 3 (K₀ + nScr), C_bd, 9, L.B.tableWords 0, fun w =>
      max 1 (L.B.extraWords 0 w), fun w => L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19, P',
    wrapRSubroutineFullWord_initParams_ne_baseReg L.B mScr hmB hmS L.emitOp P, fun _ => rfl, rfl,
    fun h => compileMixedRCodeReloc_not_readsWidth hmS hm1 L.hnw h, htab, hbd_log,
    fun {D w params s₀} C hwm => ?_⟩
  let tabW := L.B.tableWords 0 w
  let K := max 3 (K₀ + nScr)
  let extra := max 1 (L.B.extraWords 0 w)
  have hfr_le {θ : C.Seed} {s : D.State} {x : RData (r_ds + subAuxCount qTab mScr)}
      (h : C.rep θ s (unrelocRData r_ds tabW x)) : x.frontier ≤ tabW + C.spaceBound s :=
    Nat.sub_le_iff_le_add'.mp (by simpa only [unrelocRData, zero_add] using (C.frontier_le h).2.1)
  refine ⟨liftedRandImpl (base' := 0) (K := K) (initTime' := (K : ℝ≥0∞) * C.initTime +
      (L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19) + 9 * extra) L.B P P' rfl rfl C.Seed
      C.seedLaw C.seedSlack C.seedSlack_ne_top C.singleState C.spaceBound C.peakSpaceBound
      C.initPotential C.charge C.rep C.potential C.encode C.argMatch C.decode (unrelocRData r_ds
      tabW) (fun x₀ => relocEmbRMixed L.B r_ds mScr tabW w 0 w x₀.mem) (fun x₀ d =>
      unrelocRData_relocEmbRMixed L.B x₀.mem d) (fun o _ d => congrArg (C.decode o) (funext fun i =>
      Fin.append_left _ _ i)) (htab w) (fun h => by simpa only [zero_add] using hfr_le h)
      (fun hr hf hm hb hc => C.rep_supported hr (congrArg (· - tabW) hf) (unreloc_mem_agree hm)
        (unrelocRData_bounded hb) hc) (fun hr hf hm hc => C.potential_supported hr
        (congrArg (· - tabW) hf) (unreloc_mem_agree hm) hc) C.arguments_fit C.encode_matches
      (fun _ => rfl) (fun _ => by fits)
      (fw_relocZeroRand_init_exec L mScr hmB hm1 hmS C hpar (max_le (Nat.one_mul w).le hwm))
      (relocZeroRand_step_exec L mScr hm1 hmS rfl C (fw_lift_par hpar)
        (max_le (Nat.one_mul w).le hwm)),
    rfl, HEq.rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ h => by
      obtain ⟨_, _, _, _, hrep, _⟩ := h
      exact hfr_le hrep,
    le_of_eq (by simp only [liftedRandImpl, Nat.cast_add, Nat.cast_ofNat, K, extra]), rfl,
    fun _ _ => rfl, rfl, rfl, HEq.rfl⟩

end Friendly

section PopcountStack

/-- Operations of the resizable popcount stack. -/
inductive PopcountStackOp : Type
  /-- Push `w`-bit word `v` onto the stack (`.grow` + `.store`). -/
  | push (v : ℕ)
  /-- Pop the top word from the nonempty stack (`.load` + `.shrink`). -/
  | pop
  /-- Query the running sum of `v.bitIndices.length` across all elements on the stack. -/
  | query

/-- Result type of each `PopcountStackOp`. -/
abbrev PopcountStackOp.Result : PopcountStackOp → Type
  | .push _ => Unit
  | .pop => Unit
  | .query => ℕ

/-- Abstract specification of a resizable popcount stack of `w`-bit words, guarding both word fit
and running-popcount-sum fit `(s.length + 1) * w < 2 ^ w` on `.push`. -/
@[expose] def popcountStackSpec (w : ℕ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (Result := PopcountStackOp.Result)
    (fun (s : List ℕ) (o : PopcountStackOp) => match o with
      | .push v => (v :: s, ())
      | .pop => (s.tail, ())
      | .query => (s, ((s.map fun v => v.bitIndices.length).sum : ℕ)))
    (fun s o => match o with
      | .push v => Fits w v ∧ Fits w ((s.length + 1) * w)
      | .pop => 1 ≤ s.length
      | .query => True)

private def popcountStackRaw :
    Resizable.SubroutineCode (popcountFamily.toBasis .standard none none) 7 0 where
  baseReg := 0
  initParams := ⟨Fin.elim0, fun a => a.elim0⟩
  input := ![false, true, true, false, false, false, false]
  input_baseReg_false := rfl
  initCode := .seq (.grow 0) (.seq .shrink (.seq (.op (.const 4 0)) (.op (.const 6 0))))
  code :=
    let idx0 : Fin (popcountFamily.qCompat + popcountFamily.qFriendly) := ⟨0, Nat.zero_lt_one⟩
    .seq (.op (.const 5 0))
      (.branch (.eq 1 5)
        (.seq (.grow 5)
          (.seq (.op (.store 5 2))
            (.seq (.op (.const 5 1))
              (.seq (.op (.alu (.inl (.bin .add)) 6 ![6, 5]))
                (.seq (.op (.alu (.inl .width) 5 Fin.elim0))
                  (.seq (.op (.alu (.inr idx0) 5 ![5, 2]))
                    (.op (.alu (.inl (.bin .add)) 4 ![4, 5]))))))))
        (.seq (.op (.const 5 1))
          (.branch (.eq 1 5)
            (.seq (.op (.alu (.inl (.bin .add)) 5 ![0, 6]))
              (.seq (.op (.const 3 1))
                (.seq (.op (.alu (.inl (.bin .sub)) 5 ![5, 3]))
                  (.seq (.op (.load 5 5))
                    (.seq .shrink
                      (.seq (.op (.alu (.inl (.bin .sub)) 6 ![6, 3]))
                        (.seq (.op (.alu (.inl .width) 3 Fin.elim0))
                          (.seq (.op (.alu (.inr idx0) 5 ![3, 5]))
                            (.op (.alu (.inl (.bin .sub)) 4 ![4, 5]))))))))))
            (.op (.copy 3 4)))))

private theorem stack_sum_le_len_mul {w : ℕ} {s : List ℕ} (hbd : ∀ a ∈ s, Fits w a) :
    (s.map fun v => v.bitIndices.length).sum ≤ s.length * w := by
  induction s with
  | nil => exact Nat.zero_le _
  | cons v rest ih => exact (Nat.add_le_add (popcountBitOp_le w ⟨v, hbd v List.mem_cons_self⟩)
      (ih fun a ha => hbd a (List.mem_cons_of_mem _ ha))).trans_eq (by
        rw [List.length_cons, Nat.add_one_mul, Nat.add_comm])

private theorem popcountStack_op_inr {base' w L_peak : ℕ} {x : RData 7} (d a b : Fin 7) {v : ℕ}
    (hpk : x.frontier ≤ L_peak) (hfr : base' ≤ x.frontier) (ha : x.regs a = w)
    (hb : x.regs b = v) (hv : Fits w v) : RDemonicExecAbove (B := popcountFamily.toBasis .standard
      (some 0) (some w)) base' w L_peak (.op (.alu (.inr ⟨0, Nat.zero_lt_one⟩) d ![a, b])) x 1
      (· = x.set d v.bitIndices.length) :=
  .op hpk hfr trivial (evalResizable_of_boundedAccess (L := 0) trivial (Nat.zero_le _)
    (popcountFamily_op_eval d a b le_rfl ha hb hv
      ((popcountBitOp_le w ⟨v, hv⟩).trans_lt Nat.lt_two_pow_self))) rfl

private theorem popcountStack_bin_eq {base' w L_peak : ℕ} {x : RData 7} (f : BinOp)
    (d a b : Fin 7) {res : ℕ} (hres : f.eval (x.regs a) (x.regs b) = res)
    (hpk : x.frontier ≤ L_peak) (hfr : base' ≤ x.frontier) (hv : Fits w res) :
    RDemonicExecAbove (B := popcountFamily.toBasis .standard (some 0) (some w)) base' w L_peak
      (.op (.alu (.inl (.bin f)) d ![a, b])) x 1 (· = x.set d res) :=
  .op hpk hfr trivial (by
    change (some (f.eval (x.regs a) (x.regs b)) >>= RData.put w x d) = some (x.set d res)
    rw [hres]
    exact RData.put_of_fits hv) rfl

private theorem popcountStack_width {base' w L_peak : ℕ} {x : RData 7} (d : Fin 7)
    (hpk : x.frontier ≤ L_peak) (hfr : base' ≤ x.frontier) :
    RDemonicExecAbove (B := popcountFamily.toBasis .standard (some 0) (some w)) base' w L_peak
      (.op (.alu (.inl .width) d Fin.elim0)) x 1 (· = x.set d w) :=
  .op hpk hfr trivial (RData.put_of_fits Nat.lt_two_pow_self) rfl

private theorem popcountStack_grow_store {base' w len v T_rest : ℕ} {x₁ : RData 7}
    {c_rest : RCode (popcountFamily.toBasis .standard (some 0) (some w)) 7} {P : RData 7 → Prop}
    (hbd : ∀ a, x₁.frontier ≤ a → x₁.mem a = 0) (hfr : x₁.frontier = base' + len)
    (h2 : x₁.regs 2 = v) (hfit : Fits w (base' + (len + 1)))
    (h_rest : RDemonicExecAbove base' w (base' + (len + 1)) c_rest
      ⟨Function.update x₁.regs 5 (base' + len), Function.update x₁.mem (base' + len) v,
        base' + len + 1⟩ T_rest P) :
    RDemonicExecAbove (B := popcountFamily.toBasis .standard (some 0) (some w))
      base' w (base' + (len + 1)) (.seq (.grow 5) (.seq (.op (.store 5 2)) c_rest)) x₁
      (2 + T_rest) P := by
  rw [show 2 + T_rest = 1 + (1 + T_rest) by omega]
  refine .seq (.grow (dst := 5) (by omega) (by omega) (by simpa only [hfr, Nat.add_assoc] using
      hfit) (P := fun z => ∃ mem', DemonicGrow w x₁.frontier 1 x₁.mem mem' ∧ z =
        ⟨Function.update x₁.regs 5 x₁.frontier, mem', x₁.frontier + 1⟩) fun mem' hg => ⟨mem', hg,
      rfl⟩) fun _ ⟨mem', ⟨hg_lo, _, hg_hi⟩, hz⟩ => ?_
  subst hz
  have hm : Function.update mem' (base' + len) v = Function.update x₁.mem (base' + len) v := by
    ext a
    by_cases ha : a = base' + len
    · simp only [ha, Function.update_self]
    · simp only [Function.update_of_ne ha]
      exact if hlt : a < base' + len then hg_lo a (hfr ▸ hlt)
        else (hg_hi a (hfr ▸ by omega)).trans (hbd a (hfr ▸ by omega)).symm
  refine RDemonicExecAbove.seq_eq ((RDemonicExecAbove.store 5 2 (x := ⟨Function.update x₁.regs 5
      x₁.frontier, mem', x₁.frontier + 1⟩) (by simp only [hfr, Nat.add_assoc, le_rfl]) (by
        simp only [Function.update_self, Nat.lt_succ_self]) (by
        simp only [Function.update_self, hfr, Nat.le_add_right])).mono le_rfl fun z hz => ?_)
      h_rest
  simp only [hz, RData.write, Function.update_self,
    Function.update_of_ne (by decide : (2 : Fin 7) ≠ 5), h2, hfr, hm]

private theorem popcountStack_push {w base' : ℕ} {s : List ℕ} {x : RData 7} (hbd : x.Bounded w)
    (hfr : x.frontier = base' + s.length) (hb0 : x.regs 0 = base') (h4 : x.regs 4 =
      (s.map fun a => a.bitIndices.length).sum) (h6 : x.regs 6 = s.length)
    (hs_mem : ∀ i (hi : i < s.length), x.mem (base' + i) = s.reverse[i]'(List.length_reverse.symm
      ▸ hi)) (hs_fit : ∀ a ∈ s, Fits w a) (h1 : x.regs 1 = 0) {v : ℕ} (h2 : x.regs 2 = v)
    (hv : Fits w v) (hsum_fit : Fits w ((s.length + 1) * w)) (hpk : Fits w (base' + (s.length +
      1))) : ∃ y : RData 7, RDemonicExecAbove base' w (base' + (s.length + 1)) (capMixedR 0 w
        popcountStackRaw.code) x 11 (· = y) ∧ y.Bounded w ∧ y.frontier = base' + (v :: s).length ∧
      y.regs 0 = base' ∧ y.regs 4 = ((v :: s).map fun a => a.bitIndices.length).sum ∧
      y.regs 6 = (v :: s).length ∧ (∀ i (hi : i < (v :: s).length), y.mem (base' + i) =
      (v :: s).reverse[i]'(List.length_reverse.symm ▸ hi)) ∧ ∀ addr < base', y.mem addr = x.mem
      addr := by
  have hpop_le : v.bitIndices.length ≤ w := popcountBitOp_le w ⟨v, hv⟩
  have hsum' : Fits w ((s.map fun a => a.bitIndices.length).sum + v.bitIndices.length) :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (stack_sum_le_len_mul hs_fit) hpop_le)
      (by simpa only [Fits, Nat.add_one_mul] using hsum_fit)
  let x₂ : RData 7 := ⟨Function.update (x.set 5 0).regs 5 (base' + s.length),
    Function.update x.mem (base' + s.length) v, base' + s.length + 1⟩
  let y := ((((x₂.set 5 1).set 6 (s.length + 1)).set 5 w).set 5 v.bitIndices.length).set 4
    ((s.map fun a => a.bitIndices.length).sum + v.bitIndices.length)
  have hx₂_pk : x₂.frontier ≤ base' + (s.length + 1) := (Nat.add_assoc base' s.length 1).le
  have hx₂_lo : base' ≤ x₂.frontier := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
  have e_grow := popcountStack_grow_store (w := w) (len := s.length) (v := v) (x₁ := x.set 5 0)
    (fun a ha => hbd.zero_above ha) hfr h2 hpk ((RDemonicExecAbove.const (B :=
      popcountFamily.toBasis .standard (some 0) (some w)) (x := x₂) 5 1 hx₂_pk hx₂_lo
      (by fits)).seq_eq ((popcountStack_bin_eq (x := x₂.set 5 1) .add 6 6 5 (congrArg (· + 1) h6)
      hx₂_pk hx₂_lo (by fits)).seq_eq ((popcountStack_width (x := (x₂.set 5 1).set 6 (s.length + 1))
      5 hx₂_pk hx₂_lo).seq_eq ((popcountStack_op_inr (x := ((x₂.set 5 1).set 6 (s.length + 1)).set
      5 w) 5 5 2 hx₂_pk hx₂_lo rfl h2 hv).seq_eq (popcountStack_bin_eq (x := (((x₂.set 5 1).set 6
      (s.length + 1)).set 5 w).set 5 v.bitIndices.length) .add 4 4 5 (congrArg (· +
      v.bitIndices.length) h4) hx₂_pk hx₂_lo hsum')))))
  have hx₂_bd : x₂.Bounded w := ⟨⟨((hbd.set (fits_zero w)).set (by fits [hpk])).1.1, fun a => by
      dsimp only [x₂, RData.toData]
      by_cases ha : a = base' + s.length
      · simpa only [ha, Function.update_self] using hv
      · simpa only [Function.update_of_ne ha] using hbd.mem_fits a⟩,
    lt_of_eq_of_lt (Nat.add_assoc base' s.length 1) hpk,
    fun a (ha : base' + s.length + 1 ≤ a) =>
      (Function.update_of_ne (by omega : a ≠ base' + s.length) _ _).trans
        (hbd.zero_above (by omega))⟩
  have hpush : RDemonicExecAbove base' w (base' + (s.length + 1)) (capMixedR 0 w
      popcountStackRaw.code) x 11 (· = y) := by
    dsimp only [popcountStackRaw, capMixedR, capMixedOp]
    refine .mono (T := 1 + (2 + 5 + 1)) ?_ (by omega) fun _ h => h
    refine (RDemonicExecAbove.const (L_peak := base' + (s.length + 1)) 5 0 (hfr ▸ Nat.le_succ _)
      (hfr ▸ Nat.le_add_right _ _) (fits_zero w)).seq_eq (.branch_pos ?_ e_grow)
    simpa only [Cond.Holds, RData.toData, RData.set_regs, Function.update_of_ne (by decide :
      (1 : Fin 7) ≠ 5), Function.update_self] using h1
  refine ⟨y, hpush, ((((hx₂_bd.set (by fits)).set (by fits [hpk])).set Nat.lt_two_pow_self).set
      (hpop_le.trans_lt Nat.lt_two_pow_self)).set hsum', Nat.add_assoc _ _ _, hb0, Nat.add_comm _ _,
      rfl, fun i hi => by
      by_cases hi_eq : i = s.length
      · simp only [y, x₂, RData.set_mem, hi_eq, Function.update_self, List.getElem_reverse,
          List.length_cons, Nat.add_sub_cancel, Nat.sub_self, List.getElem_cons_zero]
      · have hi_lt : i < s.length := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hi_eq
        simp only [y, x₂, RData.set_mem, Function.update_of_ne (by omega : base' + i ≠
          base' + s.length), hs_mem i hi_lt, List.reverse_cons]
        exact (List.getElem_append_left (List.length_reverse.symm ▸ hi_lt)).symm,
    fun addr hlt => Function.update_of_ne (by omega : addr ≠ base' + s.length) _ _⟩

private theorem popcountStack_load_shrink {w base' len v T_rest : ℕ} {x₁ : RData 7}
    {c_rest : RCode (popcountFamily.toBasis .standard (some 0) (some w)) 7} {P : RData 7 → Prop}
    (hfr : x₁.frontier = base' + (len + 1)) (hb0 : x₁.regs 0 = base') (h6 : x₁.regs 6 = len + 1)
    (hv_mem : x₁.mem (base' + len) = v) (h1f : Fits w 1) (hpk : Fits w (base' + (len + 1))) :
    let x₂ := ((x₁.set 5 (base' + (len + 1))).set 3 1).set 5 (base' + len)
    RDemonicExecAbove base' w (base' + (len + 1)) c_rest
      ⟨(x₂.set 5 v).regs, clear x₁.mem (base' + len) 1, base' + len⟩ T_rest P →
    RDemonicExecAbove (B := popcountFamily.toBasis .standard (some 0) (some w))
      base' w (base' + (len + 1))
      (.seq (.op (.alu (.inl (.bin .add)) 5 ![0, 6]))
        (.seq (.op (.const 3 1))
          (.seq (.op (.alu (.inl (.bin .sub)) 5 ![5, 3]))
            (.seq (.op (.load 5 5)) (.seq .shrink c_rest))))) x₁ (5 + T_rest) P := by
  intro x₂ h_rest
  have hle : x₁.frontier ≤ base' + (len + 1) := hfr.le
  have hge : base' ≤ x₁.frontier := hfr ▸ Nat.le_add_right _ _
  have e1 := popcountStack_bin_eq (x := x₁) .add 5 0 6 (congrArg₂ (· + ·) hb0 h6) hle hge hpk
  have e2 := RDemonicExecAbove.const (B := popcountFamily.toBasis .standard (some 0) (some w))
    (base' := base') (L_peak := base' + (len + 1)) (x := x₁.set 5 (base' + (len + 1))) 3 1 hle
    hge h1f
  have e3 := popcountStack_bin_eq (x := (x₁.set 5 (base' + (len + 1))).set 3 1) .sub 5 5 3
    (res := base' + len) (Nat.add_assoc base' len 1 ▸ Nat.add_sub_cancel (base' + len) 1) hle hge
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_succ _) _) hpk)
  have e4 : RDemonicExecAbove (B := popcountFamily.toBasis .standard (some 0) (some w))
      base' w (base' + (len + 1)) (.op (.load 5 5)) x₂ 1 (· = x₂.set 5 v) :=
    hv_mem ▸ RDemonicExecAbove.load (base' := base') (L_peak := base' + (len + 1)) (x := x₂) 5 5
      hle hge (hfr ▸ Nat.add_lt_add_left (Nat.lt_succ_self len) base')
  rw [show 5 + T_rest = 1 + (1 + (1 + (1 + (1 + T_rest)))) by omega]
  exact e1.seq_eq (e2.seq_eq (e3.seq_eq (e4.seq_eq ((RDemonicExecAbove.shrink (B :=
    popcountFamily.toBasis .standard (some 0) (some w)) (x := x₂.set 5 v) (P := fun z => z =
      ⟨(x₂.set 5 v).regs, clear x₁.mem (base' + len) 1, base' + len⟩) hle (hfr ▸
      Nat.lt_add_of_pos_right (Nat.succ_pos len)) (RData.ext rfl (congrArg (fun n => clear x₁.mem
      n 1) (show x₁.frontier - 1 = base' + len from hfr ▸ Nat.add_sub_cancel _ 1)) (hfr ▸
      Nat.add_sub_cancel _ 1))).seq_eq h_rest))))

private theorem popcountStack_pop {w base' : ℕ} {v : ℕ} {rest : List ℕ} {x : RData 7}
    (hbd : x.Bounded w) (hfr : x.frontier = base' + (v :: rest).length) (hb0 : x.regs 0 = base')
    (h4 : x.regs 4 = ((v :: rest).map fun a => a.bitIndices.length).sum)
    (h6 : x.regs 6 = (v :: rest).length) (hs_mem : ∀ i (hi : i < (v :: rest).length),
      x.mem (base' + i) = (v :: rest).reverse[i]'(List.length_reverse.symm ▸ hi))
    (h1 : x.regs 1 = 1) (hpk : Fits w (base' + (v :: rest).length)) : ∃ y : RData 7,
      RDemonicExecAbove base' w (base' + (v :: rest).length) (capMixedR 0 w popcountStackRaw.code)
        x 14 (· = y) ∧ y.Bounded w ∧ y.frontier = base' + rest.length ∧ y.regs 0 = base' ∧
      y.regs 4 = (rest.map fun a => a.bitIndices.length).sum ∧ y.regs 6 = rest.length ∧
      (∀ i (hi : i < rest.length), y.mem (base' + i) = rest.reverse[i]'(List.length_reverse.symm
        ▸ hi)) ∧ ∀ addr < base', y.mem addr = x.mem addr := by
  have hv_mem : x.mem (base' + rest.length) = v := (hs_mem rest.length (Nat.lt_succ_self _)).trans
    (by simp only [List.reverse_cons, List.length_reverse, le_rfl, List.getElem_append_right,
      Nat.sub_self, List.getElem_singleton])
  have hv : Fits w v := hv_mem ▸ hbd.mem_fits _
  have hsum_r : Fits w (rest.map fun a => a.bitIndices.length).sum := Nat.lt_of_le_of_lt
    (h4 ▸ Nat.le_add_left _ _) (hbd.regs_fits 4)
  have hlen_r : Fits w rest.length := Nat.lt_of_le_of_lt (h6 ▸ Nat.le_succ _) (hbd.regs_fits 6)
  let x₃ : RData 7 := ⟨((((((x.set 5 0).set 5 1).set 5 (base' + (rest.length + 1))).set 3 1).set 5
    (base' + rest.length)).set 5 v).regs, clear x.mem (base' + rest.length) 1, base' + rest.length⟩
  let y := (((x₃.set 6 rest.length).set 3 w).set 5 v.bitIndices.length).set 4 (rest.map fun a =>
    a.bitIndices.length).sum
  have hx₃_pk : x₃.frontier ≤ base' + (v :: rest).length := Nat.add_le_add_left (Nat.le_succ _) _
  have hpk' : Fits w (base' + (rest.length + 1)) := hpk
  have h1f : Fits w 1 := by fits [hpk']
  have e_mid := popcountStack_load_shrink (w := w) (len := rest.length) (x₁ := (x.set 5 0).set 5 1)
    hfr hb0 h6 hv_mem h1f hpk ((popcountStack_bin_eq (x := x₃) .sub 6 6 3 (h6 ▸
      Nat.add_sub_cancel rest.length 1) hx₃_pk (Nat.le_add_right _ _) hlen_r).seq_eq
      ((popcountStack_width (x := x₃.set 6 rest.length) 3 hx₃_pk (Nat.le_add_right _ _)).seq_eq
      ((popcountStack_op_inr (x := (x₃.set 6 rest.length).set 3 w) 5 3 5 hx₃_pk
      (Nat.le_add_right _ _) rfl rfl hv).seq_eq (popcountStack_bin_eq (x := ((x₃.set 6
      rest.length).set 3 w).set 5 v.bitIndices.length) .sub 4 4 5 (by simp only [BinOp.eval, x₃,
        RData.set_regs, Function.update_of_ne (by decide : (4 : Fin 7) ≠ 6), Function.update_of_ne
        (by decide : (4 : Fin 7) ≠ 5), Function.update_of_ne (by decide : (4 : Fin 7) ≠ 3),
        Function.update_self, h4, List.map_cons, List.sum_cons, Nat.add_sub_cancel_left]) hx₃_pk
      (Nat.le_add_right _ _) hsum_r))))
  have hx₃_bd : x₃.Bounded w := ⟨⟨((((((hbd.set (fits_zero w)).set h1f).set hpk).set h1f).set
      (by fits [hpk'])).set hv).1.1, fun a => by
      dsimp only [x₃, RData.toData, clear]
      split_ifs <;> first | exact fits_zero w | exact hbd.mem_fits a⟩, by fits [hpk'],
    fun a (ha : base' + rest.length ≤ a) => if h : base' + rest.length ≤ a ∧ a < base' +
        rest.length + 1 then ite_eq_left_iff.mpr fun hn => absurd h hn else
      (ite_eq_right_iff.mpr fun hc => absurd hc h).trans (hbd.zero_above
      ((hfr.trans (congrArg (base' + ·) List.length_cons)).le.trans (by omega)))⟩
  have hpop_exec : RDemonicExecAbove base' w (base' + (v :: rest).length) (capMixedR 0 w
      popcountStackRaw.code) x 14 (· = y) := by
    dsimp only [popcountStackRaw, capMixedR, capMixedOp]
    refine .mono (T := 1 + (1 + (5 + 4 + 1) + 2)) ?_ (by omega) fun _ h => h
    refine (RDemonicExecAbove.const 5 0 hfr.le (hfr ▸ Nat.le_add_right _ _) (fits_zero w)).seq_eq
      (.branch_neg (show x.regs 1 ≠ 0 by omega) ((RDemonicExecAbove.const (x := x.set 5 0) 5 1
        hfr.le (hfr ▸ Nat.le_add_right _ _) h1f).seq_eq (.branch_pos ?_ e_mid)))
    simpa only [Cond.Holds, RData.toData, RData.set_regs, Function.update_of_ne (by decide :
      (1 : Fin 7) ≠ 5), Function.update_self] using h1
  exact ⟨y, hpop_exec, (((hx₃_bd.set hlen_r).set Nat.lt_two_pow_self).set ((popcountBitOp_le w
      ⟨v, hv⟩).trans_lt Nat.lt_two_pow_self)).set hsum_r, rfl, hb0, rfl, rfl, fun i hi => by
      simp only [y, x₃, RData.set_mem, clear, show ¬(base' + rest.length ≤ base' + i ∧ base' + i <
        base' + rest.length + 1) by omega, ↓reduceIte, hs_mem i (Nat.lt_succ_of_lt hi),
        List.reverse_cons]
      exact List.getElem_append_left (List.length_reverse.symm ▸ hi), fun addr hlt =>
      ite_eq_right_iff.mpr fun h => absurd h (by omega)⟩

private theorem popcountStack_query {w base' : ℕ} {s : List ℕ} {x : RData 7}
    (hw1 : 1 ≤ w) (hfr : x.frontier = base' + s.length)
    (h4 : x.regs 4 = (s.map fun a => a.bitIndices.length).sum) (h1 : x.regs 1 = 2) :
    RDemonicExecAbove base' w (base' + s.length) (capMixedR 0 w popcountStackRaw.code) x 7
      (· = ((x.set 5 0).set 5 1).set 3 (s.map fun a => a.bitIndices.length).sum) :=
  have hge : base' ≤ x.frontier := hfr ▸ Nat.le_add_right _ _
  RDemonicExecAbove.mono (T := 1 + (1 + (1 + 2) + 2))
    (.seq_eq (RDemonicExecAbove.const 5 0 hfr.le hge (fits_zero w)) (.branch_neg
      (show x.regs 1 ≠ 0 by omega) (.seq_eq (RDemonicExecAbove.const 5 1 hfr.le hge
        (Nat.one_lt_two_pow_iff.mpr (by omega))) (.branch_neg (show x.regs 1 ≠ 1 by omega)
        (.op hfr.le hge trivial (congrArg some (congrArg (RData.set _ 3) h4)) rfl)))))
    le_rfl fun _ h => h.symm

private def popcountStackRawRep (w base' : ℕ) (s : List ℕ) (x : RData 7) : Prop :=
  x.Bounded w ∧ x.frontier = base' + s.length ∧ x.regs 0 = base' ∧
    x.regs 4 = (s.map fun a => a.bitIndices.length).sum ∧ x.regs 6 = s.length ∧
    (∀ i (hi : i < s.length), x.mem (base' + i) = s.reverse[i]'(List.length_reverse.symm ▸ hi)) ∧
    ∀ a ∈ s, Fits w a

private abbrev popcountStackArgMatch (o : PopcountStackOp) (regs : Fin 7 → ℕ) : Prop :=
  match o with
  | .push v => regs 1 = 0 ∧ regs 2 = v
  | .pop => regs 1 = 1
  | .query => regs 1 = 2

private abbrev popcountStackPeak (s : List ℕ) (o : PopcountStackOp) : ℕ :=
  match o with | .push _ => s.length + 1 | .pop | .query => s.length

private abbrev popcountStackDecode (o : PopcountStackOp) (regs : Fin 7 → ℕ) : Option o.Result :=
  match o with | .push _ | .pop => some () | .query => some (regs 3)

private theorem popcountStackRaw_step_exec {w base' : ℕ} (hw1 : 1 ≤ w)
    {s : List ℕ} {x : RData 7} (o : PopcountStackOp)
    (hrep : popcountStackRawRep w base' s x) (harg : popcountStackArgMatch o x.regs)
    (hv : (popcountStackSpec w).valid s o) (hfit : Fits w (base' + popcountStackPeak s o)) :
    ∃ (y : RData 7) (s' : List ℕ) (a : o.Result) (n : ℕ),
      RDemonicExecAbove base' w (base' + popcountStackPeak s o)
        (capMixedR 0 w popcountStackRaw.code) x n (· = y) ∧
      (popcountStackSpec w).step s o s' a ∧ popcountStackDecode o y.regs = some a ∧
      popcountStackRawRep w base' s' y ∧ (∀ addr < base', y.mem addr = x.mem addr) ∧ n ≤ 14 := by
  obtain ⟨hbd, hfr, hb0, h4, h6, hsm, hsf⟩ := hrep
  cases o with
  | push v =>
    obtain ⟨y, ey, hy_bd, hy_fr, hy0, hy4, hy6, hy_m, hy_c⟩ :=
      popcountStack_push hbd hfr hb0 h4 h6 hsm hsf harg.1 harg.2 hv.1 hv.2 hfit
    exact ⟨y, v :: s, (), 11, ey, rfl, rfl,
      ⟨hy_bd, hy_fr, hy0, hy4, hy6, hy_m,
        fun a ha => (List.mem_cons.mp ha).elim (· ▸ hv.1) (hsf a)⟩, hy_c, by omega⟩
  | pop =>
    rcases s with _ | ⟨v, rest⟩
    · exact absurd hv (Nat.not_succ_le_zero 0)
    · obtain ⟨y, ey, hy_bd, hy_fr, hy0, hy4, hy6, hy_m, hy_c⟩ :=
        popcountStack_pop hbd hfr hb0 h4 h6 hsm harg hfit
      exact ⟨y, rest, (), 14, ey, rfl, rfl,
        ⟨hy_bd, hy_fr, hy0, hy4, hy6, hy_m, fun a ha => hsf a (List.mem_cons_of_mem _ ha)⟩,
        hy_c, by omega⟩
  | query =>
    let q : ℕ := (s.map fun v : ℕ => v.bitIndices.length).sum
    have hstep : (popcountStackSpec w).step s .query s q := rfl
    exact ⟨_, s, q, 7, popcountStack_query hw1 hfr h4 harg, hstep, rfl,
      ⟨((hbd.set (fits_zero w)).set (Nat.one_lt_two_pow_iff.mpr (by omega))).set
        (h4 ▸ hbd.regs_fits 4), hfr, hb0, h4, h6, hsm, hsf⟩, fun _ _ => rfl, by omega⟩

private theorem popcountStackRaw_init_above {w base' : ℕ} {x₀ : RData 7} (hx₀ : x₀.Bounded w)
    (hfr₀ : x₀.frontier = base') (hfit : Fits w (base' + 1)) :
    RDemonicExecAbove base' w (base' + 1) (capRSubroutine 0 w popcountStackRaw).initCode x₀ 4
        (· = ((x₀.set 0 base').set 4 0).set 6 0) ∧
      popcountStackRawRep w base' [] (((x₀.set 0 base').set 4 0).set 6 0) := by
  refine ⟨?_, ((hx₀.set (by fits)).set (fits_zero w)).set (fits_zero w), hfr₀, rfl, rfl, rfl,
    fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ ha => nomatch ha⟩
  rw [show (4 : ℕ) = 1 + 3 from rfl]
  refine .seq (.grow (base' := base') (L_peak := base' + 1) (dst := 0) (by omega) (by omega)
      (hfr₀ ▸ hfit) (P := fun z => ∃ mem₁, DemonicGrow w base' 1 x₀.mem mem₁ ∧ z =
        ⟨(x₀.set 0 base').regs, mem₁, base' + 1⟩) fun mem₁ hg => ⟨mem₁, hfr₀ ▸ hg,
      RData.ext (congrArg (Function.update x₀.regs 0) hfr₀) rfl (congrArg (· + 1) hfr₀)⟩)
    fun _ ⟨mem₁, ⟨hg_lo, _, hg_hi⟩, hz⟩ => ?_
  subst hz
  have hcl : clear mem₁ base' 1 = x₀.mem := by
    ext a
    dsimp only [clear]
    split_ifs with h
    · exact (hx₀.zero_above (by omega)).symm
    · exact if ha : a < base' then hg_lo a ha
        else (hg_hi a (by omega)).trans (hx₀.zero_above (by omega)).symm
  exact (RDemonicExecAbove.shrink (B := popcountFamily.toBasis .standard (some 0) (some w)) (x :=
    ⟨(x₀.set 0 base').regs, mem₁, base' + 1⟩) (P := fun z => z = x₀.set 0 base') (base' := base')
    (w := w) (L_peak := base' + 1) le_rfl (Nat.lt_succ_self base') (RData.ext rfl hcl
    hfr₀.symm)).seq_eq ((RDemonicExecAbove.const (x := x₀.set 0 base') 4 0 (hfr₀ ▸
    Nat.le_succ base') hfr₀.symm.le (fits_zero w)).seq_eq (RDemonicExecAbove.const (x :=
    (x₀.set 0 base').set 4 0) 6 0 (hfr₀ ▸ Nat.le_succ base') hfr₀.symm.le (fits_zero w)))

private def popcountStackRawImpl {w base' : ℕ} (hw2 : 2 ≤ w) : Resizable.StateTransitionImpl
    (capRSubroutine 0 w popcountStackRaw) (popcountStackSpec w) w base' Fin.elim0 [] where
  spaceBound := fun s => s.length + 1
  peakSpaceBound := popcountStackPeak
  initTime := 4
  charge := fun _ _ => 14
  rep := popcountStackRawRep w base'
  encode := fun o => match o with
    | .push v => ![0, 0, v, 0, 0, 0, 0] | .pop => ![0, 1, 0, 0, 0, 0, 0]
    | .query => ![0, 2, 0, 0, 0, 0, 0]
  argMatch := popcountStackArgMatch
  decode := popcountStackDecode
  bounded := fun h => h.1
  frontier_le := fun ⟨_, hfx, hx0, _, _, _, _⟩ => ⟨by omega, by omega, hx0⟩
  rep_supported := fun {s x x'} hr hfr hmem hx' ⟨_, hfx, hx0, hx4, hx6, hsm, hsf⟩ => ⟨hx',
    hfr ▸ hfx, (hr 0 rfl).trans hx0, (hr 4 rfl).trans hx4, (hr 6 rfl).trans hx6,
    fun i hi => (hmem (base' + i) (by omega) (by omega)).trans (hsm i hi), hsf⟩
  potential_supported := fun _ _ _ _ => rfl
  arguments_fit := fun o hv i hi => match o, i with
    | .push _, 1 | .pop, 2 | .query, 2 => fits_zero w | .push _, 2 => hv.1
    | .pop, 1 => Nat.one_lt_two_pow_iff.mpr (by omega)
    | .query, 1 => Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right two_pos hw2)
    | _, 0 | _, 3 | _, 4 | _, 5 | _, 6 => nomatch hi
  encode_matches := fun o _ => match o with | .push _ => ⟨rfl, rfl⟩ | .pop | .query => rfl
  init_exec := fun {x₀} hx₀ hfr₀ _ hfit₀ =>
    let ⟨e, hr⟩ := popcountStackRaw_init_above hx₀ hfr₀ hfit₀
    ⟨_, e.toRDemonicExec, hr, le_rfl, fun _ _ => rfl⟩
  step_exec := fun {s x} o hrep hv harg hfit =>
    let ⟨y, s', a, n, ey, hs, hd, hr, hm, hn⟩ :=
      popcountStackRaw_step_exec (w := w) (base' := base') (by omega) o hrep harg hv hfit
    ⟨y, s', a, n, ey.toRDemonicExec, hs, hd, hr, hm, Nat.add_zero n ▸ hn⟩

private theorem popcountStack_adjust_bounds {Cw C_bd₀ : ℕ} {extra₀ build : ℕ → ℕ}
    {δ : ℝ} (hδ : 0 < δ)
    (hbd_log : ∀ {w M : ℕ}, w ≤ logWidth Cw M →
      ((extra₀ w : ℕ) : ℝ) ≤ (C_bd₀ : ℝ) * (max M 1 : ℝ) ^ δ ∧
      ((build w : ℕ) : ℝ) ≤ (C_bd₀ : ℝ) * (max M 1 : ℝ) ^ δ)
    {w M : ℕ} (hw : w ≤ logWidth Cw M) :
    ((extra₀ w + 1 : ℕ) : ℝ) ≤ ((C_bd₀ + 1 : ℕ) : ℝ) * (max M 1 : ℝ) ^ δ ∧
    ((build w : ℕ) : ℝ) ≤ ((C_bd₀ + 1 : ℕ) : ℝ) * (max M 1 : ℝ) ^ δ :=
  let ⟨hex, hbd⟩ := hbd_log hw
  have h1p : (1 : ℝ) ≤ (max (M : ℝ) 1) ^ δ := Real.one_le_rpow (le_max_right _ _) hδ.le
  ⟨by
      simp only [Nat.cast_add, Nat.cast_one]
      linarith,
    hbd.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ C_bd₀) (by positivity))⟩

/-- Resizable popcount stack over plain `Basis.standard` with `O((max M 1)^δ)` table space and
`O(1)` worst-case/amortized `.push`/`.pop`/`.query`, exposing concrete `P'.input`, `C'.argMatch`,
`C'.encode`, and `C'.decode` interfaces. -/
theorem popcountStackResizable (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C_bd K_init : ℕ) (extra build : ℕ → ℕ) (P' : Resizable.SubroutineCode
      .standard (7 + rAux) 0), P'.input = Fin.addCases ![false, true, true, false, false, false,
      false] (fun _ => false) ∧ (∀ {w M : ℕ}, w ≤ logWidth Cw M → ((extra w : ℕ) : ℝ) ≤
      (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧ ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {w base : ℕ}, wMin ≤ w → ∃ C' : Resizable.StateTransitionImpl P' (popcountStackSpec w) w
        base Fin.elim0 [], (∀ s, C'.spaceBound s = s.length + extra w) ∧ (∀ s o,
        C'.peakSpaceBound s o ≤ extra w + (match o with
          | .push _ => s.length + 1 | .pop | .query => s.length)) ∧
        C'.initTime ≤ K * 4 + build w + K_init * extra w ∧ C'.initPotential = 0 ∧
        (∀ s o, C'.charge s o = K * 14) ∧ C'.argMatch = (fun o regs => match o with
          | .push v => regs (Fin.castAdd rAux 1) = 0 ∧ regs (Fin.castAdd rAux 2) = v
          | .pop => regs (Fin.castAdd rAux 1) = 1 | .query => regs (Fin.castAdd rAux 1) = 2) ∧
        (∀ o : PopcountStackOp, match o with
          | .push v => C'.encode o (Fin.castAdd rAux 1) = 0 ∧ C'.encode o (Fin.castAdd rAux 2) = v
          | .pop => C'.encode o (Fin.castAdd rAux 1) = 1
          | .query => C'.encode o (Fin.castAdd rAux 1) = 2) ∧ C'.decode = (fun o regs =>
          match o with | .push _ | .pop => some () | .query => some (regs (Fin.castAdd rAux 3))) ∧
        ∀ z, C'.potential z = 0 := by
  obtain ⟨rAux, wMin₀, K, C_bd₀, K_init, tabW, extra₀, build, P', _, _, hpin, _, htab_le, hbd_log,
    helim⟩ := elimFriendly_fullWord_resizableStateTransition popcountFamily
      (Fin.forall_fin_one.mpr popcountBitOp_fullWordFriendly) popcountStackRaw Cw hδ
  refine ⟨rAux, max 2 wMin₀, K, C_bd₀ + 1, K_init, fun w => extra₀ w + 1, build, P', hpin,
    popcountStack_adjust_bounds hδ hbd_log, fun {w base} hwm => ?_⟩
  let C_raw := popcountStackRawImpl (w := w) (base' := base + tabW w) ((le_max_left 2 wMin₀).trans
    hwm)
  obtain ⟨C', hsp, hpk, _, hit, hip, hch, harg, hdec, hpot⟩ := helim C_raw
    ((le_max_right 2 wMin₀).trans hwm) (fun hx₀ hfr₀ _ hfit₀ =>
      ⟨_, (popcountStackRaw_init_above hx₀ hfr₀ hfit₀).1,
        (popcountStackRaw_init_above hx₀ hfr₀ hfit₀).2, le_rfl⟩)
    (fun o hrep hv harg₀ hfit =>
      let ⟨y, s', a, n, ey, hs, hd, hr, _, hn⟩ := popcountStackRaw_step_exec (w := w)
        (base' := base + tabW w) (by omega) o hrep harg₀ hv hfit
      ⟨y, s', a, n, ey, hs, hd, hr, Nat.add_zero n ▸ hn⟩)
  have hin (k : Fin 7) (hk : popcountStackRaw.input k = true) :
      P'.input (Fin.castAdd rAux k) = true := by
    simp only [hpin, Fin.addCases_left]
    exact hk
  refine ⟨C', fun s => ?_, fun s o => by
      have hp := hpk s o
      dsimp only [C_raw, popcountStackRawImpl, popcountStackPeak] at hp
      cases o <;> exact hp.le.trans (Nat.add_le_add_right ((htab_le w).trans
        (Nat.le_add_right _ 1)) _),
    hit.trans (Nat.add_le_add_left (Nat.mul_le_mul_left K_init (Nat.le_succ _)) _),
    hip.trans (Nat.mul_zero K), hch, funext fun o => funext fun regs => ?_, fun o => ?_,
    funext fun o => funext fun regs => ?_, fun z => (hpot z).trans (Nat.mul_zero K)⟩
  · simpa only [C_raw, popcountStackRawImpl, Nat.add_assoc, Nat.add_comm 1] using hsp s
  · cases o <;> simp only [harg, C_raw, popcountStackRawImpl, popcountStackArgMatch,
      Function.comp_apply]
  · have hm := C'.encode_matches o (fun _ => 0)
    rw [harg] at hm
    cases o <;> simp only [C_raw, popcountStackRawImpl, popcountStackArgMatch,
      Function.comp_apply, hin 1 rfl, hin 2 rfl, ↓reduceIte] at hm <;> exact hm
  · cases o <;> simp only [hdec, C_raw, popcountStackRawImpl, popcountStackDecode,
      Function.comp_apply] <;> rfl

end PopcountStack

section NonVacuity

private example :
    ∃ y z : RData 7, RDemonicExecAbove (B := popcountFamily.toBasis .standard (some 0) (some 8)) 0 8
        1 (capMixedR 0 8 popcountStackRaw.code) ((((⟨![0, 0, 11, 0, 0, 0, 0], fun _ => 0, 0⟩ :
        RData 7).set 0 0).set 4 0).set 6 0) 11 (· = y) ∧
      y.frontier = 1 ∧ y.mem 0 = 11 ∧ y.regs 4 = 3 ∧ y.regs 6 = 1 ∧
      RDemonicExecAbove (B := popcountFamily.toBasis .standard (some 0) (some 8)) 0 8 1
        (capMixedR 0 8 popcountStackRaw.code) (y.set 1 1) 14 (· = z) ∧
      z.frontier = 0 ∧ z.regs 4 = 0 ∧ z.regs 6 = 0 := by
  have ⟨_, hbd, hfr, hb0, h4, h6, hsm, hsf⟩ := popcountStackRaw_init_above
    ⟨⟨fun i => by fin_cases i <;> decide, fun _ => fits_zero 8⟩, fits_zero 8, fun _ _ => rfl⟩
    (x₀ := ⟨![0, 0, 11, 0, 0, 0, 0], fun _ => 0, 0⟩) rfl (by decide)
  obtain ⟨y, ey, hybd, hyfr, hy0, hy4, hy6, hym, _⟩ := popcountStack_push (s := []) (v := 11)
    hbd hfr hb0 h4 h6 hsm hsf rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨z, ez, _, hzfr, _, hz4, hz6, _, _⟩ := popcountStack_pop (v := 11) (rest := [])
    (x := y.set 1 1) (hybd.set (by decide)) hyfr hy0 hy4 hy6 hym rfl (by decide)
  exact ⟨y, z, ey, hyfr, hym 0 Nat.zero_lt_one, hy4.trans (by decide :
    (11 : ℕ).bitIndices.length + 0 = 3), hy6, ez, hzfr, hz4, hz6⟩

private example :
    ∃ (rAux₁ rAux₂ rAux₃ wMin K₁ K₂ C_bd : ℕ) (extra₁ extra₂ build₁ build₂ : ℕ → ℕ)
      (P_det : Resizable.SubroutineCode .standard (7 + rAux₂) 0)
      (P_rand : Resizable.SubroutineCode .standard (7 + rAux₁) 0)
      (P_st : Resizable.SubroutineCode .standard (7 + rAux₃) 0),
      (∀ {w M : ℕ}, w ≤ logWidth 1 M → ((extra₂ w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^
        (1 / 2 : ℝ) ∧ ((build₂ w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ (1 / 2 : ℝ) ∧
        ((extra₁ w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ (1 / 2 : ℝ) ∧ ((build₁ w : ℕ) : ℝ) ≤
        (C_bd : ℝ) * (max M 1 : ℝ) ^ (1 / 2 : ℝ)) ∧ ∀ {w : ℕ}, wMin ≤ w → (∃ C' :
        Resizable.StateTransitionImpl P_det (popcountStackSpec w) w 0 Fin.elim0 [],
        C'.initPotential = 0 ∧ ∀ s o, C'.charge s o = K₂ * 14) ∧ (∃ C'' :
        Resizable.Randomized.StateTransitionImpl P_rand (popcountStackSpec w) w 0 Fin.elim0 [],
        C''.initPotential = 0 ∧ ∀ s o, C''.charge s o = K₁ * 14) ∧ ∃ C_st :
        Resizable.StateTransitionImpl P_st (popcountStackSpec w) w 0 Fin.elim0 [],
        C_st.initPotential = 0 := by
  obtain ⟨rAux₂, wMin2, K₂, C₂, _, _, extra₂, build₂, P_det, _, _, _, _, _, hlog2, hdet⟩ :=
    elimFriendly_fullWord_resizableStateTransition_reloc_zero popcountFamily
      (Fin.forall_fin_one.mpr popcountBitOp_fullWordFriendly) popcountStackRaw 1 (δ := 1 / 2)
      (by norm_num)
  obtain ⟨rAux₁, wMin, K₁, C₁, _, _, extra₁, build₁, P_rand, _, _, _, _, _, hlog1, hrand⟩ :=
    elimFriendly_fullWord_resizableRandStateTransition_reloc_zero popcountFamily
      (Fin.forall_fin_one.mpr popcountBitOp_fullWordFriendly) popcountStackRaw 1 (δ := 1 / 2)
      (by norm_num)
  obtain ⟨rAux₃, wMin3, _, _, _, _, _, P_st, _, _, hst⟩ :=
    popcountStackResizable 1 (δ := 1 / 2) (by norm_num)
  refine ⟨rAux₁, rAux₂, rAux₃, max 2 (max wMin (max wMin2 wMin3)), K₁, K₂, max C₁ C₂, extra₁,
    extra₂, build₁, build₂, P_det, P_rand, P_st, fun {w M} hw => ?_, fun hw => ?_⟩
  · have hle {y k : ℕ} (hk : k ≤ max C₁ C₂) (hy : (y : ℝ) ≤ (k : ℝ) * (max M 1 : ℝ) ^
        (1 / 2 : ℝ)) : (y : ℝ) ≤ ((max C₁ C₂ : ℕ) : ℝ) * (max M 1 : ℝ) ^ (1 / 2 : ℝ) :=
      hy.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity))
    exact ⟨hle (le_max_right _ _) (hlog2 hw).1, hle (le_max_right _ _) (hlog2 hw).2,
      hle (le_max_left _ _) (hlog1 hw).1, hle (le_max_left _ _) (hlog1 hw).2⟩
  · let raw := popcountStackRawImpl (w := _) (base' := 0) ((le_max_left 2 _).trans hw)
    obtain ⟨C', _, _, _, _, hip, hch, _⟩ := hdet raw ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right 2 _).trans hw)))
    obtain ⟨C'', _, _, _, _, _, _, _, _, hip'', hch'', _⟩ := hrand raw.toRandomized
      ((le_max_left _ _).trans ((le_max_right 2 _).trans hw))
    obtain ⟨C_st, _, _, _, hip_st, _⟩ := hst (w := _) (base := 0)
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right 2 _).trans hw)))
    exact ⟨⟨C', hip.trans (Nat.mul_zero K₂), hch⟩, ⟨C'', hip''.trans (Nat.mul_zero K₁), hch''⟩,
      C_st, hip_st⟩

end NonVacuity

end Cslib.DataStructure.WordRAM.FourRussians
