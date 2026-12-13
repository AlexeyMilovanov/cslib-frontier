/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.WordSize.Standalone
public import CslibFrontier.DataStructure.WordRAM.WordSize
public import CslibFrontier.DataStructure.WordRAM.Resizable.StateTransition

import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.StrideOmega

/-!
# Deterministic Resizable Word RAM Data-Structure Word-Size Adjustment

Bidirectional word-size adjustment for deterministic (demonic-growth-resilient) data structures on
the word-granular **Resizable Word RAM** (`Cslib.WordRAM.Resizable`), mapping source word width
`w₁` to any target width `w₂` with `2 ≤ w₂`, `w₁ ≤ C * w₂`, and `Fits w₂ w₁` (`w₁ < 2 ^ w₂`) while
tightly packing every logical prefix `[0, S)` into `packedWords S w₁ w₂ = (S * w₁ + w₂ - 1) / w₂`
contiguous `w₂`-bit words starting at `base` (zero trailing slack words beyond ceiling division)
and preserving caller memory `[0, base)`.

1. **Trailing-parameter binding (`Resizable.SubroutineCode.bindLastInitParam`,
   `Resizable.StateTransitionImpl.bindLastInitParam`):** Basis-parametric combinators eliminating
   `Fin.last k_init` via any register-only 2-register initializer rule (such as `doubleWidthInit`),
   defined alongside the resizable word-size wrappers so callers can specialize the trailing width
   parameter directly.
2. **Shared resizable bidirectional register layout and decoding (`rBaseReg`, `rWidthReg`,
   `rSizeReg`, `rLane`, `rLaneEmb`, `rUniformInitParams`, `rUniformInitParams_ne_rBaseReg`,
   `rDecode`, `rBidirMultiMap_size`, `rData_comap_castAdd`, `rDecode_eq`,
   `fits_src_of_packed_guard`):** Persistent multi-limb state, `base`, `w₁`, and the logical
   frontier sit in the dedicated prefix/frontier slots of `rBidirRegs r_ds C` (`bidirRegs r_ds C +
   3`), while caller-facing single-word initialization parameters, inputs, and outputs reuse the
   upper `r_ds` lanes (carrying values fitting in `min w₁ w₂` bits). Shared helpers are reused by
   the companion register-reduction and randomized modules.
3. **Uniform deterministic `SubroutineCode` and `StateTransitionImpl` (`rInitCode`,
   `wrapRBidirBody`, `adjustRSubroutineCode`, `adjustRSubroutineCodeBaseZero`, `rDetInit_exec`,
   `rDetStep_exec`, `adjustRStateTransitionWith`, `adjustRStateTransition`,
   `adjustRStateTransitionBaseZero`):** Wraps
   `Resizable.SubroutineCode (wordBasis isExact) r_ds k_init` and `Resizable.StateTransitionImpl`
   (starting at `srcBase = 0`) using `compileRCode` over `Basis.exact` (compose with
   `Resizable.StateTransitionImpl.toStandard` for `Basis.standard`), zeroing non-kept registers
   after unpacking `outRegs` so demonic `.grow` residue never violates the unique post-state
   contract `RDemonicExec ... (· = y)`.
   - **Uniform runtime `initCode`:** Both `initCode` and `code` are completely independent of
     `(w₁, w₂, base)`, reading `w₁` from the trailing runtime initialization parameter
     `rWidthReg r_ds C` (`k_init + 1` parameters, `Fin.snoc params w₁`), reusing
     `WordSize.uniformInitPrefix` with constant prefix size `rDetInitPrefixSteps` (zero
     `loadWordConstCode` usage and zero trailing slack words). General-`base`
     `adjustRSubroutineCode` / `adjustRStateTransition` records `base` in `2` steps via
     `.grow (rBaseReg r_ds C); .shrink`, keeping exact peak frontier
     `base + packedWords S_peak w₁ w₂` under `1 ≤ cert.spaceBound s₀` (which together with
     `2 ≤ w₂` and `hfit₀_w₁` implies `1 ≤ w₁`, hence `1 ≤ packedWords (cert.spaceBound s₀) w₁ w₂`).
     Base-zero `adjustRSubroutineCodeBaseZero` / `adjustRStateTransitionBaseZero` records `0` in
     `1` step via `.op (.const (rBaseReg r_ds C) 0)` without `1 ≤ cert.spaceBound s₀`. Compose with
     `Resizable.StateTransitionImpl.bindLastInitParam` (passing `scratch := rBaseReg r_ds C` via
     `rUniformInitParams_ne_rBaseReg`) to eliminate the trailing `w₁` parameter back to `k_init` for
     any register-only width rule `initRule`.
   - **Regime-guarded width fits (`hparams_w₁`, `hfit₀_w₁`, `hpeak_w₁`, `hin_fit_w₂`,
     `hout_fit_w₂`):** Because `rWidthReg r_ds C` carries `w₁` inside a `w₂`-bounded initial state
     (and `rBidirRep` embeds `RMultiRel`), `Fits w₂ w₁` (`w₁ < 2 ^ w₂`) is derived inside
     `rDetInit_exec` and implicit for non-vacuity of `init_exec` and `rBidirRep`. Whenever
     `w₂ ≤ w₁`, `Fits w₁ S` follows directly from `0 < w₂` and
     `Fits w₂ (base + packedWords S w₁ w₂)` and `Fits w₁ (params j)` follows from `x₀.Bounded w₂`,
     so `hparams_w₁`, `hfit₀_w₁`, and `hpeak_w₁` are guarded by `w₁ < w₂ →`. Symmetrically,
     `hin_fit_w₂` and `hout_fit_w₂` follow automatically when `w₁ ≤ w₂` and are guarded by
     `w₂ < w₁ →`. In the growing regime (`w₁ < w₂`), `hpeak_w₁` quantifies over all represented
     states `cert.rep s x` and valid operations `D.valid s o` at fixed source width `w₁`.
4. **Companion module:** Base-zero combined word-size and register-count reduction lives in
   `CslibFrontier.DataStructure.WordRAM.Resizable.WordSizeRegisterReduce` (general-`base` reduction
   awaiting `compileRCode_execAbove` is tracked on `#13297`).

## Main definitions

* `Cslib.DataStructure.WordRAM.Resizable.SubroutineCode.bindLastInitParam`,
  `Cslib.DataStructure.WordRAM.Resizable.StateTransitionImpl.bindLastInitParam`: basis-parametric
  trailing initialization-parameter binding combinators for resizable subroutines.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.rBaseReg`, `rWidthReg`, `rSizeReg`, `rLane`,
  `rLaneEmb`, `rUniformInitParams`, `rDecode`, `rLaneInput`, `rLaneEncode`, `rBidirRep`: shared
  resizable bidirectional layout, lane calling-convention adapters, decoder, and representation
  invariant.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.rDetStepFactor`, `rDetBodyOverhead`,
  `rDetInitPrefixSteps`, `rDetInitOverhead`: step dilation and additive overhead constants.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.rInitCode`, `wrapRBidirBody`,
  `adjustRSubroutineCode`, `adjustRSubroutineCodeBaseZero`, `adjustRStateTransitionWith`,
  `adjustRStateTransition`, `adjustRStateTransitionBaseZero`: uniform deterministic bidirectional
  wrappers for `Resizable.SubroutineCode` and `Resizable.StateTransitionImpl` (general `base` and
  `base = 0`).

## Main results

* `Cslib.DataStructure.WordRAM.Resizable.WordSize.rDecode_eq`: `rDecode` recovers the logical
  source state under `RMultiRel`.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.fits_src_of_packed_guard`: derives `Fits w₁ S`
  from `Fits w₂ (base + packedWords S w₁ w₂)` whenever `w₂ ≤ w₁`.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.packed_frontier_bounds`: derives lower and upper
  packed frontier bounds `base ≤ z.frontier ≤ base + packedWords S w₁ w₂` from `RMultiRel`.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.rMultiRel_of_extend`: lifts a fixed-width
  `MultiRel` on `Data (bidirRegs r C)` to `RMultiRel` on `RData (rBidirRegs r C)` after extending
  with the three resizable auxiliary registers.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.rDetInit_exec`,
  `Cslib.DataStructure.WordRAM.Resizable.WordSize.rDetStep_exec`: tight frontier-bounded demonic
  execution specifications for `rInitCode` and `wrapRBidirBody`.
-/

public section

namespace Cslib.DataStructure.WordRAM.Resizable

open Cslib.WordRAM Cslib.WordRAM.WordSize Cslib.WordRAM.Resizable Cslib.DataStructure

universe u v z

/-- Eliminate the trailing initialization parameter `Fin.last k_init` of a resizable
`SubroutineCode` by prepending a 2-register initializer rule `initRule` (writing the bound value
into `P.initParams (Fin.last k_init)` using `scratch` as temporary storage) to `initCode`, leaving
`code` untouched. -/
@[expose] def SubroutineCode.bindLastInitParam {B : Basis} {r_ds k_init : ℕ}
    (P : SubroutineCode B r_ds (k_init + 1)) (scratch : Fin r_ds) (initRule : Code B 2) :
    SubroutineCode B r_ds k_init where
  baseReg := P.baseReg
  initParams := Fin.castSuccEmb.trans P.initParams
  input := P.input
  input_baseReg_false := P.input_baseReg_false
  initCode := .seq
    (RCode.ofCode (initRule.rename
      (fun | 0 => P.initParams (Fin.last k_init) | 1 => scratch : Fin 2 → Fin r_ds)))
    P.initCode
  code := P.code

/-- Eliminate the trailing initialization parameter `Fin.last k_init` of a resizable
`StateTransitionImpl` via a register-only 2-register initializer rule `initRule`, preserving
`spaceBound`, `peakSpaceBound`, `charge`, `rep`, and `code`. -/
@[expose] def StateTransitionImpl.bindLastInitParam {B : Basis} {r_ds k_init w base v T_init : ℕ}
    {P : SubroutineCode B r_ds (k_init + 1)} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (C : StateTransitionImpl P D w base (Fin.snoc params v) s₀)
    (scratch : Fin r_ds) (initRule : Code B 2) (hreg : IsRegOnlyCode initRule)
    (hscratch : ∀ j, P.initParams j ≠ scratch)
    (hinit : ∀ x : Data 2, x.Bounded w →
      ∃ y, ExecWithin w initRule x y T_init ∧ y.regs 0 = v) :
    StateTransitionImpl (P.bindLastInitParam scratch initRule) D w base params s₀ where
  spaceBound := C.spaceBound
  peakSpaceBound := C.peakSpaceBound
  initTime := T_init + C.initTime
  initPotential := C.initPotential
  charge := C.charge
  rep := C.rep
  potential := C.potential
  encode := C.encode
  argMatch := C.argMatch
  decode := C.decode
  bounded := C.bounded
  frontier_le := C.frontier_le
  rep_supported := C.rep_supported
  potential_supported := C.potential_supported
  arguments_fit := C.arguments_fit
  encode_matches := C.encode_matches
  init_exec {x₀} hx₀ hfr₀ hpar hfit₀ := by
    obtain ⟨x', hx', hx'b, hm', hv', hout⟩ :=
      runWidthRule_execBounded (L := 0) (hscratch (Fin.last k_init)) hreg hinit hx₀.1
    let r' : RData r_ds := ⟨x'.regs, x'.mem, x₀.frontier⟩
    have hr'b : r'.Bounded w :=
      ⟨hx'b, hx₀.2.1, fun a ha => (congrFun hm' a).trans (hx₀.zero_above ha)⟩
    have hpar' : ∀ j, r'.regs (P.initParams j) = Fin.snoc (α := fun _ => ℕ) params v j :=
      Fin.lastCases (by simpa [r'] using hv') fun j => by
        simpa [r'] using (hout _ (fun h => Fin.castSucc_ne_last j (P.initParams.injective h))
          (hscratch (Fin.castSucc j))).trans (hpar j)
    obtain ⟨y, hy, hrep, hpot, hmem⟩ := C.init_exec hr'b hfr₀ hpar' hfit₀
    have hpre := RDemonicExec.of_execBounded (L_peak := base + C.spaceBound s₀)
      (by
        rw [hfr₀]
        exact Nat.le_add_right _ _)
      (Nat.zero_le _) hx'
    exact ⟨y, hpre.seq_eq hy, hrep, hpot, fun a ha => (hmem a ha).trans (congrFun hm' a)⟩
  step_exec := C.step_exec

end Cslib.DataStructure.WordRAM.Resizable

namespace Cslib.DataStructure.WordRAM.Resizable.WordSize

open Cslib.WordRAM Cslib.WordRAM.WordSize Cslib.WordRAM.Multiword Cslib.WordRAM.Resizable
open Cslib.WordRAM.Multiword.Exact (clearCode isRegOnly_clearCode exec_clearCode)
open Cslib.DataStructure Cslib.DataStructure.WordRAM.WordSize
open Cslib.DataStructure.WordRAM.Resizable

universe u v z

/-! ## Shared Register Layout and Decoding -/

/-- Persistent register holding the packed suffix base address `base` in `rBidirRegs r cap`. -/
abbrev rBaseReg (r cap : ℕ) : Fin (rBidirRegs r cap) :=
  Fin.castAdd 3 (Fin.castAdd r (multiBaseReg r (3 * cap)))

/-- Persistent register holding the logical source word width `w₁` in `rBidirRegs r cap`. -/
abbrev rWidthReg (r cap : ℕ) : Fin (rBidirRegs r cap) :=
  Fin.castAdd 3 (Fin.castAdd r (multiWidthReg r (3 * cap)))

/-- Persistent register holding the logical word frontier `S` in `rBidirRegs r cap`. -/
abbrev rSizeReg (r cap : ℕ) : Fin (rBidirRegs r cap) :=
  ⟨bidirRegs r cap, by dsimp [rBidirRegs]; omega⟩

/-- Caller-facing single-word lane corresponding to source register `i : Fin r`. -/
abbrev rLane (r cap : ℕ) (i : Fin r) : Fin (rBidirRegs r cap) :=
  Fin.castAdd 3 (lane r (3 * cap) i)

/-- Embedding of source register indices into caller-facing single-word lanes. -/
@[expose] def rLaneEmb (r cap : ℕ) : Fin r ↪ Fin (rBidirRegs r cap) where
  toFun := rLane r cap
  inj' _ _ h := Fin.ext (by
    have hv := congrArg Fin.val h
    dsimp [rLane, lane] at hv
    omega)

/-- Embedding lifting `WordSize.uniformInitParams` into `rBidirRegs r cap`, placing caller
initialization parameters in `rLane` slots and the runtime source word width `w₁` in the trailing
slot `rWidthReg r cap`. -/
@[expose] def rUniformInitParams {r k_init : ℕ} (cap : ℕ) (initParams : Fin k_init ↪ Fin r) :
    Fin (k_init + 1) ↪ Fin (rBidirRegs r cap) where
  toFun j := Fin.castAdd 3 (uniformInitParams (3 * cap) initParams j)
  inj' := (Fin.castAdd_injective _ 3).comp <|
    Fin.snoc_injective_of_injective
      ((Fin.natAdd_injective r (multiRegs r (3 * cap))).comp initParams.injective)
      fun ⟨j, hj⟩ => (subWidthReg_disjoint r (3 * cap)).2.2 (initParams j) hj.symm

/-- The trailing slot of `rUniformInitParams` is `rWidthReg r cap`. -/
@[simp] theorem rUniformInitParams_last {r k_init : ℕ} (cap : ℕ)
    (initParams : Fin k_init ↪ Fin r) :
    rUniformInitParams cap initParams (Fin.last k_init) = rWidthReg r cap :=
  congrArg (Fin.castAdd 3)
    (Fin.snoc_last (α := fun _ => Fin (bidirRegs r cap)) (subWidthReg r (3 * cap))
      (fun j => lane r (3 * cap) (initParams j)))

/-- Each initial slot of `rUniformInitParams` is the corresponding caller lane `rLane`. -/
@[simp] theorem rUniformInitParams_castSucc {r k_init : ℕ} (cap : ℕ)
    (initParams : Fin k_init ↪ Fin r) (j : Fin k_init) :
    rUniformInitParams cap initParams (Fin.castSucc j) = rLane r cap (initParams j) :=
  congrArg (Fin.castAdd 3)
    (Fin.snoc_castSucc (α := fun _ => Fin (bidirRegs r cap)) (subWidthReg r (3 * cap))
      (fun j => lane r (3 * cap) (initParams j)) j)

/-- Every slot in `rUniformInitParams cap initParams` is distinct from `rBaseReg r cap`, so
`rBaseReg r cap` can serve as `scratch` in `Resizable.StateTransitionImpl.bindLastInitParam`. -/
theorem rUniformInitParams_ne_rBaseReg {r k_init : ℕ} (cap : ℕ)
    (initParams : Fin k_init ↪ Fin r) (j : Fin (k_init + 1)) :
    rUniformInitParams cap initParams j ≠ rBaseReg r cap :=
  (Fin.castAdd_injective _ 3).ne (uniformInitParams_ne_subBaseReg initParams j)

private theorem rBidirMultiMap_castAdd (r cap : ℕ) (j : Fin (multiRegs r (3 * cap))) :
    rBidirMultiMap r cap (Fin.castAdd 1 j) = Fin.castAdd 3 (Fin.castAdd r j) :=
  Fin.ext (by simp [rBidirMultiMap, j.isLt])

/-- `rBidirMultiMap` maps the logical-frontier register `rMultiSizeReg` to `rSizeReg`. -/
theorem rBidirMultiMap_size (r cap : ℕ) :
    rBidirMultiMap r cap (rMultiSizeReg r (3 * cap)) = rSizeReg r cap := by
  apply Fin.ext
  dsimp [rBidirMultiMap, rMultiSizeReg, rSizeReg, bidirRegs]
  split_ifs
  · omega
  · rfl

/-- Projecting a target `RData (rBidirRegs r cap)` through `rBidirMultiMap` and `Fin.castAdd 1`
agrees with restricting its underlying `Data` along `Fin.castAdd 3 ∘ Fin.castAdd r`. -/
theorem rData_comap_castAdd (r cap : ℕ) (z : RData (rBidirRegs r cap)) :
    (z.comap (rBidirMultiMap r cap)).toData.comap (Fin.castAdd 1) =
      z.toData.comap (Fin.castAdd 3 ∘ Fin.castAdd r) := by
  cases z
  ext j
  · exact congrArg _ (rBidirMultiMap_castAdd r cap j)
  · rfl

/-- Decode the logical resizable machine state stored in the multi-limb registers, logical frontier
register `rSizeReg r cap`, and packed suffix `[base, base + packedWords S w₁ w₂)`. -/
@[expose] def rDecode (r cap base w₁ w₂ : ℕ) (z : RData (rBidirRegs r cap)) : RData r where
  regs i := value (radix w₂) (z.toData.comap (Fin.castAdd 3 ∘ Fin.castAdd r))
    (multiLimbList r (3 * cap) i)
  mem k := if k < z.regs (rSizeReg r cap) then readWord base w₁ w₂ z.mem k else 0
  frontier := z.regs (rSizeReg r cap)

/-- `rDecode` recovers `src` under `RMultiRel`. -/
theorem rDecode_eq {r cap base w₁ w₂ : ℕ} {src : RData r} {z : RData (rBidirRegs r cap)}
    (hrel : RMultiRel r (3 * cap) base w₁ w₂ src (z.comap (rBidirMultiMap r cap))) :
    rDecode r cap base w₁ w₂ z = src := by
  have hsz : z.regs (rSizeReg r cap) = src.frontier := by
    simpa only [RData.comap, Function.comp_apply, rBidirMultiMap_size] using hrel.size_eq
  have hd := rData_comap_castAdd r cap z ▸ hrel.data_rel
  ext k
  · exact hd.reg_eq k
  · dsimp only [rDecode]
    rw [hsz]
    split_ifs with hk
    · exact hd.packed.read_eq k hk
    · exact (hrel.src_bounded.zero_above (Nat.not_lt.mp hk)).symm
  · exact hsz

/-- Derive `Fits w₁ S` from `Fits w₂ (base + packedWords S w₁ w₂)` whenever `w₂ ≤ w₁`, invoking
the guard `hg` only in the growing regime `w₁ < w₂`. -/
theorem fits_src_of_packed_guard {base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂)
    (hfit : Fits w₂ (base + packedWords S w₁ w₂)) (hg : w₁ < w₂ → Fits w₁ S) : Fits w₁ S := by
  rcases lt_or_ge w₁ w₂ with hlt | hge
  · exact hg hlt
  · exact (hfit.of_le ((le_packedWords_of_le hw₂ hge).trans (Nat.le_add_left _ _))).mono hge

/-- Derive lower and upper bounds `base ≤ z.frontier ≤ base + packedWords S w₁ w₂` from
`RMultiRel` and a logical frontier bound `src.frontier ≤ S`. -/
theorem packed_frontier_bounds {r cap base w₁ w₂ S : ℕ} {src : RData r}
    {z : RData (rBidirRegs r cap)}
    (hr : RMultiRel r (3 * cap) base w₁ w₂ src (z.comap (rBidirMultiMap r cap)))
    (hfr : src.frontier ≤ S) :
    base ≤ z.frontier ∧ z.frontier ≤ base + packedWords S w₁ w₂ :=
  ⟨hr.frontier_eq ▸ Nat.le_add_right _ _,
    hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hfr le_rfl) base⟩

private theorem rDecode_congr {r cap base w₁ w₂ : ℕ} (hw₂ : 0 < w₂)
    {z z' : RData (rBidirRegs r cap)}
    (hlow : ∀ j : Fin (multiRegs r (3 * cap)),
      z'.regs (Fin.castAdd 3 (Fin.castAdd r j)) = z.regs (Fin.castAdd 3 (Fin.castAdd r j)))
    (hsz : z'.regs (rSizeReg r cap) = z.regs (rSizeReg r cap))
    (hmem : ∀ a, base ≤ a → a < base + packedWords (z.regs (rSizeReg r cap)) w₁ w₂ →
      z'.mem a = z.mem a) :
    rDecode r cap base w₁ w₂ z' = rDecode r cap base w₁ w₂ z := by
  ext k
  · exact value_congr fun j _ => hlow j
  · dsimp only [rDecode]
    rw [hsz]
    split_ifs with hk
    · exact readWord_congr hw₂ hmem hk
    · rfl
  · exact hsz

private theorem rMultiRel_frame_low {r cap base w₁ w₂ : ℕ} {src : RData r}
    {z z' : RData (rBidirRegs r cap)}
    (hrel : RMultiRel r (3 * cap) base w₁ w₂ src (z.comap (rBidirMultiMap r cap)))
    (hz'b : z'.Bounded w₂)
    (hlow : ∀ j : Fin (multiRegs r (3 * cap)), j.val < r * (3 * cap) + 2 →
      z'.regs (Fin.castAdd 3 (Fin.castAdd r j)) = z.regs (Fin.castAdd 3 (Fin.castAdd r j)))
    (hsz : z'.regs (rSizeReg r cap) = z.regs (rSizeReg r cap))
    (hfr : z'.frontier = z.frontier) (hmem : z'.mem = z.mem) :
    RMultiRel r (3 * cap) base w₁ w₂ src (z'.comap (rBidirMultiMap r cap)) := by
  have hd := rData_comap_castAdd r cap z ▸ hrel.data_rel
  refine ⟨hrel.src_bounded, hz'b.comap _, ?_, hfr.trans hrel.frontier_eq, ?_⟩
  · rw [rData_comap_castAdd]
    exact multiRel_frame_ge hd (hz'b.1.comap _) hlow hmem
  · simpa only [RData.comap, Function.comp_apply, rBidirMultiMap_size, hsz] using hrel.size_eq

private theorem rMultiRel_congr_mem {r cap base w₁ w₂ : ℕ} (hw₂ : 0 < w₂) {src : RData r}
    {z z' : RData (rBidirRegs r cap)}
    (hrel : RMultiRel r (3 * cap) base w₁ w₂ src (z.comap (rBidirMultiMap r cap)))
    (hz'b : z'.Bounded w₂)
    (hlow : ∀ j : Fin (multiRegs r (3 * cap)),
      z'.regs (Fin.castAdd 3 (Fin.castAdd r j)) = z.regs (Fin.castAdd 3 (Fin.castAdd r j)))
    (hsz : z'.regs (rSizeReg r cap) = z.regs (rSizeReg r cap))
    (hfr : z'.frontier = z.frontier)
    (hmem : ∀ a, base ≤ a → a < base + packedWords src.frontier w₁ w₂ → z'.mem a = z.mem a) :
    RMultiRel r (3 * cap) base w₁ w₂ src (z'.comap (rBidirMultiMap r cap)) := by
  have hd := rData_comap_castAdd r cap z ▸ hrel.data_rel
  refine ⟨hrel.src_bounded, hz'b.comap _, ?_, hfr.trans hrel.frontier_eq, ?_⟩
  · rw [rData_comap_castAdd]
    refine ⟨hz'b.1.comap _, hd.src_regs_lt, (hlow _).trans hd.base_eq,
      (hlow _).trans hd.width_eq, fun i j hj => by
        simpa only [Data.comap_regs, Function.comp_apply, RData.toData_regs, hlow j] using
          hd.limbs_bounded i j hj,
      fun i => (value_congr fun j _ => hlow j).trans (hd.reg_eq i),
      hd.packed.congr hw₂ fun a hlo hhi => (hmem a hlo hhi).symm⟩
  · simpa only [RData.comap, Function.comp_apply, rBidirMultiMap_size, hsz] using hrel.size_eq

/-! ## Deterministic Resizable `SubroutineCode` and `StateTransitionImpl` -/

/-- Per-source-step instruction dilation of deterministic `compileRCode`. -/
abbrev rDetStepFactor (C w₁ w₂ maxBits : ℕ) : ℕ :=
  if w₁ ≤ w₂ then rSingleStepFactor else multiStepFactor C maxBits

/-- Per-call runtime-dispatch, lane I/O, and canonical register-clearing overhead of
`adjustRSubroutineCode`. -/
abbrev rDetBodyOverhead (r C w₁ w₂ k_in k_out : ℕ) : ℕ :=
  detBodyOverhead r C w₁ w₂ + ioOverhead (3 * C) k_in k_out + rBidirRegs r C

/-- Instruction count of the uniform initialization prefix recording `base` (`1` step via
`const` when `baseZero = true`, `2` steps via `.grow`/`.shrink` when `baseZero = false`), zeroing
the logical frontier and `r * (3 * C)` multi-limb registers, and packing `k_init` parameter lanes.
Independent of `base`, `w₁`, and `w₂`. -/
abbrev rDetInitPrefixSteps (r C k_init : ℕ) (baseZero : Bool := false) : ℕ :=
  (if baseZero then 1 else 2) + 1 + uniformInitPrefixSteps r (3 * C) k_init

/-- Additive initialization instruction overhead of `adjustRSubroutineCode` (`baseZero = false`)
and `adjustRSubroutineCodeBaseZero` (`baseZero = true`), independent of `base`. -/
abbrev rDetInitOverhead (r C k_init w₁ w₂ : ℕ) (baseZero : Bool := false) : ℕ :=
  rDetInitPrefixSteps r C k_init baseZero + detBodyOverhead r C w₁ w₂ + rBidirRegs r C

private def liftBidirR {r C : ℕ} (c : Code .exact (bidirRegs r C)) :
    RCode .exact (rBidirRegs r C) :=
  RCode.ofCode (c.rename (Fin.castAdd 3))

private theorem liftBidirR_exec {r C w₂ L_peak T : ℕ} {c : Code .exact (bidirRegs r C)}
    {x : RData (rBidirRegs r C)} {y : Data (bidirRegs r C)}
    (hL : x.frontier ≤ L_peak) (hc : IsRegOnlyCode c)
    (hx : ExecWithin w₂ c (x.toData.comap (Fin.castAdd 3)) y T) :
    RDemonicExec w₂ L_peak (liftBidirR c) x T
      (· = ⟨(y.extend (Fin.castAdd 3) x.toData).regs, y.mem, x.frontier⟩) :=
  RDemonicExec.of_execWithin_regOnly hL (isRegOnlyCode_rename _ _ hc)
    (hx.rename (Fin.castAdd_injective (bidirRegs r C) 3))

private def isKeptR (r C : ℕ) (outRegs : List (Fin r)) (q : Fin (rBidirRegs r C)) : Bool :=
  decide (q.val < r * (3 * C) + 2 ∨ q.val = bidirRegs r C ∨ ∃ i ∈ outRegs, rLane r C i = q)

private def nonKeptRegsR (r C : ℕ) (outRegs : List (Fin r)) : List (Fin (rBidirRegs r C)) :=
  (List.finRange (rBidirRegs r C)).filter fun q => !isKeptR r C outRegs q

private def canonicalRData (r C base w₁ w₂ : ℕ) (outRegs : List (Fin r))
    (bgMem : ℕ → ℕ) (src : RData r) : RData (rBidirRegs r C) where
  regs q :=
    if h : q.val < r * (3 * C) then
      let i : Fin r := ⟨q.val / (3 * C), Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      (src.regs i / radix w₂ ^ (q.val % (3 * C))) % radix w₂
    else if q.val = r * (3 * C) then base
    else if q.val = r * (3 * C) + 1 then w₁
    else if q.val = bidirRegs r C then src.frontier
    else if h₂ : multiRegs r (3 * C) ≤ q.val ∧ q.val < bidirRegs r C then
      let i : Fin r := ⟨q.val - multiRegs r (3 * C), by dsimp [bidirRegs] at h₂; omega⟩
      if i ∈ outRegs then min (src.regs i) (2 ^ w₂ - 1) else 0
    else 0
  mem a :=
    if a < base + packedWords src.frontier w₁ w₂ then
      packMemPrefix base src.frontier w₁ w₂ src.mem bgMem src.frontier a
    else 0
  frontier := base + packedWords src.frontier w₁ w₂

private theorem eq_canonicalRData {r C base w₁ w₂ : ℕ} {outRegs : List (Fin r)}
    {bgMem : ℕ → ℕ} {src : RData r} {y : RData (rBidirRegs r C)} (hw₂ : 2 ≤ w₂)
    (hyb : y.Bounded w₂)
    (hrel : RMultiRel r (3 * C) base w₁ w₂ src (y.comap (rBidirMultiMap r C)))
    (hbg : ∀ a < base, y.mem a = bgMem a)
    (hout : ∀ i ∈ outRegs, y.regs (rLane r C i) = min (src.regs i) (2 ^ w₂ - 1))
    (hclr : ∀ q, isKeptR r C outRegs q = false → y.regs q = 0) :
    y = canonicalRData r C base w₁ w₂ outRegs (fun a => if a < base then bgMem a else 0) src := by
  have hd := rData_comap_castAdd r C y ▸ hrel.data_rel
  have hbg_fit (a : ℕ) : Fits w₂ (if a < base then bgMem a else 0) := by
    split_ifs with ha
    · exact hbg a ha ▸ hyb.mem_fits a
    · exact fits_zero w₂
  obtain ⟨hpm, _, hpre⟩ := packMemPrefix_spec (base := base) (by omega)
    (fun i _ => hrel.src_bounded.mem_fits i) hbg_fit src.frontier le_rfl
  ext q
  · dsimp only [canonicalRData]
    split_ifs with h1 h2 h3 h4 h5 hi
    · have hd_pos : 0 < 3 * C := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1
      let i : Fin r := ⟨q.val / (3 * C), Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let k : Fin (3 * C) := ⟨q.val % (3 * C), Nat.mod_lt _ hd_pos⟩
      have hq : Fin.castAdd 3 (Fin.castAdd r (multiLimb r (3 * C) i k)) = q :=
        Fin.ext (by
          dsimp [multiLimb, i, k]
          stride_omega)
      change y.regs q = (src.toData.regs i / radix w₂ ^ k.val) % radix w₂
      rw [← hq, ← hd.reg_eq i]
      simpa only [value, multiLimbList, List.map_ofFn, Function.comp_def, Data.comap_regs,
        RData.toData_regs] using (Nat.ofDigits_ofFn_div_mod (B := radix w₂)
        (fun m => y.regs (Fin.castAdd 3 (Fin.castAdd r (multiLimb r (3 * C) i m))))
        (fun m => hd.limbs_bounded i _ (List.mem_ofFn.mpr ⟨m, rfl⟩)) k).symm
    · exact (congrArg y.regs (Fin.ext (by simpa [rBaseReg, multiBaseReg] using h2))).trans
        hd.base_eq
    · exact (congrArg y.regs (Fin.ext (by simpa [rWidthReg, multiWidthReg] using h3))).trans
        hd.width_eq
    · have hq : q = rSizeReg r C := Fin.ext h4
      exact (congrArg y.regs hq).trans
        (by simpa [RData.comap, rBidirMultiMap_size] using hrel.size_eq)
    · let i : Fin r := ⟨q.val - multiRegs r (3 * C), by fin_index [bidirRegs]⟩
      exact (congrArg y.regs (Fin.ext (by fin_index [rLane, lane, i]))).trans (hout i hi)
    · refine hclr q (decide_eq_false fun hk => ?_)
      rcases hk with ha | ha | ⟨j, hj, rfl⟩
      · fin_index [multiRegs]
      · omega
      · exact hi (by
          convert hj using 1
          fin_index [rLane, lane])
    · refine hclr q (decide_eq_false fun hk => ?_)
      rcases hk with ha | ha | ⟨j, _, rfl⟩
      · omega
      · omega
      · fin_index [rLane, lane, bidirRegs]
  · dsimp only [canonicalRData]
    split_ifs with hlt
    · by_cases hlo : q < base
      · exact (hbg q hlo).trans (by simpa [hlo] using (hpre q (Or.inl hlo)).symm)
      · exact hd.packed.unique ⟨fun i hi => by simpa [hi] using hpm.read_eq i hi,
          hpm.mem_lt, hpm.trailing⟩ (by omega) hlt
    · exact hyb.zero_above (hrel.frontier_eq ▸ Nat.not_lt.mp hlt)
  · exact hrel.frontier_eq

/-- Lift a `w₂`-bounded `Data (bidirRegs r C)` satisfying `MultiRel` to `RData (rBidirRegs r C)`
satisfying `RMultiRel` by extending across the three trailing resizable auxiliary registers. -/
theorem rMultiRel_of_extend {r C base w₁ w₂ : ℕ} {src : RData r}
    {x : RData (rBidirRegs r C)} {z : Data (bidirRegs r C)} (hsrc : src.Bounded w₁)
    (hx : x.Bounded w₂) (hz : z.Bounded w₂) (hm : z.mem = x.mem)
    (hrel : MultiRel r (3 * C) base src.frontier w₁ w₂ src.toData (z.comap (Fin.castAdd r)))
    (hfr : x.frontier = base + packedWords src.frontier w₁ w₂)
    (hsz : x.regs (rSizeReg r C) = src.frontier) :
    let u : RData (rBidirRegs r C) := ⟨(z.extend (Fin.castAdd 3) x.toData).regs, z.mem, x.frontier⟩
    u.Bounded w₂ ∧ RMultiRel r (3 * C) base w₁ w₂ src (u.comap (rBidirMultiMap r C)) := by
  have hinj := Fin.castAdd_injective (bidirRegs r C) 3
  have hub : RData.Bounded w₂ ⟨(z.extend (Fin.castAdd 3) x.toData).regs, z.mem, x.frontier⟩ :=
    ⟨⟨fun q => by
      by_cases hlt : q.val < bidirRegs r C
      · have hq : q = Fin.castAdd 3 ⟨q.val, hlt⟩ := Fin.ext rfl
        dsimp only [RData.toData]
        rw [hq, Data.extend_regs_of_eq hinj _ _ _ _ rfl]
        exact hz.1 ⟨q.val, hlt⟩
      · change Fits w₂ ((z.extend (Fin.castAdd 3) x.toData).regs q)
        rw [Data.extend_regs_of_forall_ne _ _ _ fun j h => by fin_index]
        exact hx.regs_fits q,
      hz.2⟩, hx.2.1, fun a ha => hm ▸ hx.zero_above ha⟩
  refine ⟨hub, hsrc, hub.comap _, ?_, hfr, ?_⟩
  · rw [rData_comap_castAdd]
    have hcm : (⟨(z.extend (Fin.castAdd 3) x.toData).regs, z.mem, x.frontier⟩ :
        RData (rBidirRegs r C)).toData.comap (Fin.castAdd 3 ∘ Fin.castAdd r) =
        z.comap (Fin.castAdd r) := by
      ext j
      · exact hinj.extend_apply z.regs x.regs (Fin.castAdd r j)
      · rfl
    rwa [hcm]
  · simp only [RData.comap, Function.comp_apply, rBidirMultiMap_size]
    rw [Data.extend_regs_of_forall_ne _ _ _ fun j h => by fin_index [rSizeReg]]
    exact hsz

private theorem probeBase_exec {B : Basis} {r w₂ L_peak : ℕ} {dst : Fin r} {x : RData r}
    (hx : x.Bounded w₂) (hL : x.frontier + 1 ≤ L_peak) (hfit : Fits w₂ (x.frontier + 1)) :
    RDemonicExec (B := B) w₂ L_peak (.seq (.grow dst) .shrink) x 2 (· = x.set dst x.frontier) :=
  RDemonicExec.grow_seq (T := 1) hL hfit fun _ hm =>
    RDemonicExec.shrink hL (Nat.le_add_left 1 _) (by simp [clear_demonicGrow_eq hx hm, RData.set])

private def rInitPrefixCode (baseZero : Bool) (r C k_init : ℕ)
    (initParams : Fin k_init → Fin r) : RCode .exact (rBidirRegs r C) :=
  .seq (if baseZero then .op (.const (rBaseReg r C) 0)
    else .seq (.grow (rBaseReg r C)) .shrink) <|
  .seq (.op (.const (rSizeReg r C) 0))
    (liftBidirR (uniformInitPrefix r (3 * C) k_init initParams))

private theorem rInitPrefixCode_exec {baseZero : Bool} {r C k_init base w₁ w₂ L_peak : ℕ}
    (initParams : Fin k_init ↪ Fin r) (params : Fin k_init → ℕ)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    {x₀ : RData (rBidirRegs r C)} (hx₀ : x₀.Bounded w₂) (hfr₀ : x₀.frontier = base)
    (hbase : if baseZero then base = 0 else base + 1 ≤ L_peak ∧ Fits w₂ (base + 1))
    (hpar : ∀ j, x₀.regs (rUniformInitParams C initParams j) =
      Fin.snoc (α := fun _ => ℕ) params w₁ j) :
    ∃ (u : RData (rBidirRegs r C)) (src₀ : RData r),
      RDemonicExec w₂ L_peak (rInitPrefixCode baseZero r C k_init initParams) x₀
        (rDetInitPrefixSteps r C k_init baseZero) (· = u) ∧
      u.Bounded w₂ ∧ u.mem = x₀.mem ∧ u.frontier = base ∧
      RMultiRel r (3 * C) base w₁ w₂ src₀ (u.comap (rBidirMultiMap r C)) ∧
      src₀.frontier = 0 ∧ ∀ j, src₀.regs (initParams j) = params j := by
  have hL : base ≤ L_peak := by
    cases baseZero
    · exact Nat.le_of_succ_le hbase.1
    · exact (show base = 0 from hbase) ▸ Nat.zero_le _
  let u₁ := x₀.set (rBaseReg r C) base
  have hbase_exec : RDemonicExec (B := .exact) w₂ L_peak
      (if baseZero then .op (.const (rBaseReg r C) 0) else .seq (.grow (rBaseReg r C)) .shrink)
      x₀ (if baseZero then 1 else 2) (· = u₁) := by
    cases baseZero
    · simpa [u₁, hfr₀] using probeBase_exec hx₀ (hfr₀ ▸ hbase.1) (hfr₀ ▸ hbase.2)
    · simpa [u₁, show base = 0 from hbase] using
        RDemonicExec.const (d := rBaseReg r C) (hfr₀ ▸ hL) (fits_zero w₂)
  let u₂ := u₁.set (rSizeReg r C) 0
  have hu₂_bdd : u₂.Bounded w₂ := (hx₀.set (hfr₀ ▸ hx₀.2.1)).set (fits_zero w₂)
  have hb₂ : (u₂.toData.comap (Fin.castAdd 3)).regs (subBaseReg r (3 * C)) = base :=
    (Function.update_of_ne (by fin_index [rSizeReg, bidirRegs, rBaseReg, multiBaseReg,
      multiRegs]) _ _).trans (Function.update_self ..)
  have hw₂_eq : (u₂.toData.comap (Fin.castAdd 3)).regs (subWidthReg r (3 * C)) = w₁ :=
    (Function.update_of_ne (by fin_index [rSizeReg, bidirRegs, subWidthReg, multiWidthReg,
      multiRegs]) _ _).trans <|
    (Function.update_of_ne ((Fin.castAdd_injective _ 3).ne (subWidthReg_disjoint r (3 * C)).1)
      _ _).trans
      (by simpa only [rUniformInitParams_last, Fin.snoc_last] using hpar (Fin.last k_init))
  have hpar₂ (j : Fin k_init) :
      (u₂.toData.comap (Fin.castAdd 3)).regs (lane r (3 * C) (initParams j)) = params j :=
    (Function.update_of_ne (by fin_index [rSizeReg, bidirRegs]) _ _).trans <|
    (Function.update_of_ne
      (by simpa only [rUniformInitParams_castSucc] using
        rUniformInitParams_ne_rBaseReg C initParams (Fin.castSucc j)) _ _).trans
      (by simpa only [rUniformInitParams_castSucc, Fin.snoc_castSucc] using hpar (Fin.castSucc j))
  obtain ⟨z, srcD, hz, hzb, hzm, hzr, hsrcb, _, hsrcp, hsrcm⟩ :=
    uniformInitPrefix_exec initParams hw₂ (two_pow_le_radix_pow (width_le_three_mul_half hw₂ hC))
      hparams_w₁ (hu₂_bdd.1.comap _) hb₂ hw₂_eq hpar₂
  have he := hbase_exec.seq_eq <|
    (RDemonicExec.const (d := rSizeReg r C) (hfr₀ ▸ hL) (fits_zero w₂)).seq_eq <|
    liftBidirR_exec (hfr₀ ▸ hL) (uniformInitPrefix_isRegOnlyCode ..) hz
  obtain ⟨hub, hru⟩ := rMultiRel_of_extend (src := ⟨srcD.regs, srcD.mem, 0⟩)
    ⟨hsrcb, fits_zero w₁, fun a _ => congrFun hsrcm a⟩ hu₂_bdd hzb hzm hzr
    (by simp [u₂, u₁, hfr₀, packedWords_zero]) (by simp [u₂])
  exact ⟨_, _, he.mono (by simp [rDetInitPrefixSteps, Nat.add_assoc]) fun _ => id,
    hub, hzm, hfr₀, hru, rfl, hsrcp⟩

/-- Uniform compiled initialization routine for `adjustRSubroutineCode` (`baseZero = false`,
recording `base` in `2` steps via `.grow`/`.shrink`) and `adjustRSubroutineCodeBaseZero`
(`baseZero = true`, writing `0` in `1` step via `const`), reading `w₁` from `rWidthReg r C` with
constant prefix length `rDetInitPrefixSteps` independent of `(base, w₁, w₂)`. Specified by
`rDetInit_exec`. -/
def rInitCode (baseZero isExact : Bool) (C k_init : ℕ) {r : ℕ}
    (initParams : Fin k_init → Fin r) (initCode : RCode (wordBasis isExact) r) :
    RCode .exact (rBidirRegs r C) :=
  .seq (rInitPrefixCode baseZero r C k_init initParams) <|
  .seq (compileRCode isExact C initCode) <|
  RCode.ofCode (clearCode (nonKeptRegsR r C []))

/-- Compiled operation body wrapper for `adjustRSubroutineCode` (uniform in `(w₁, w₂, base)`).
Packs `inRegs` from caller-facing lanes, executes `compileRCode isExact C c`, unpacks `outRegs`,
and zeroes non-kept registers. Specified by `rDetStep_exec`. -/
def wrapRBidirBody (isExact : Bool) (C : ℕ) {r : ℕ} (inRegs outRegs : List (Fin r))
    (c : RCode (wordBasis isExact) r) : RCode .exact (rBidirRegs r C) :=
  .seq (liftBidirR (packSelectedRegs r (3 * C) inRegs)) <|
  .seq (compileRCode isExact C c) <|
  .seq (liftBidirR (unpackSelectedRegs r (3 * C) outRegs)) <|
  RCode.ofCode (clearCode (nonKeptRegsR r C outRegs))

/-- Input-register mask over `rBidirRegs r C` marking caller-facing `rLane` argument slots. -/
@[expose] def rLaneInput (r C : ℕ) (input : Fin r → Bool) (q : Fin (rBidirRegs r C)) : Bool :=
  if h : q.val < bidirRegs r C then laneInput r (3 * C) input ⟨q.val, h⟩ else false

/-- Standalone argument encoder over `rBidirRegs r C` placing arguments in caller-facing lanes. -/
@[expose] def rLaneEncode {O : Type*} (r C : ℕ) (encode : O → Fin r → ℕ)
    (o : O) (q : Fin (rBidirRegs r C)) : ℕ :=
  if h : q.val < bidirRegs r C then laneEncode r (3 * C) encode o ⟨q.val, h⟩ else 0

/-- Uniform bidirectionally word-size-adjusted deterministic Resizable Word RAM `SubroutineCode`
for arbitrary `base`, completely independent of `(w₁, w₂, base)`. Reads `w₁` from its trailing
initialization parameter `rWidthReg r_ds C` and discovers `base` in `2` steps via
`.grow (rBaseReg r_ds C); .shrink` (preserving the exact initialization peak frontier
`base + packedWords (cert.spaceBound s₀) w₁ w₂` whenever `1 ≤ cert.spaceBound s₀` and `1 ≤ w₁`; in
`rDetInit_exec` and `adjustRStateTransition`, `1 ≤ w₁` is derived from `2 ≤ w₂`,
`1 ≤ cert.spaceBound s₀`, and `hfit₀_w₁`). Compose with
`Resizable.SubroutineCode.bindLastInitParam` to drop the trailing parameter via a 2-register width
rule. -/
@[expose] def adjustRSubroutineCode (isExact : Bool) (C : ℕ) {r_ds k_init : ℕ}
    (P : SubroutineCode (wordBasis isExact) r_ds k_init) (inRegs outRegs : List (Fin r_ds)) :
    SubroutineCode .exact (rBidirRegs r_ds C) (k_init + 1) where
  baseReg := rBaseReg r_ds C
  initParams := rUniformInitParams C P.initParams
  input := rLaneInput r_ds C P.input
  input_baseReg_false := by
    have hlt : (rBaseReg r_ds C).val < bidirRegs r_ds C := by
      dsimp [rBaseReg, multiBaseReg, bidirRegs, multiRegs]
      omega
    simp only [rLaneInput, hlt, ↓reduceDIte]
    exact laneInput_castAdd r_ds (3 * C) P.input (multiBaseReg r_ds (3 * C))
  initCode := rInitCode false isExact C k_init P.initParams P.initCode
  code := wrapRBidirBody isExact C inRegs outRegs P.code

/-- Uniform base-zero variant of `adjustRSubroutineCode`, writing `0` into `rBaseReg r_ds C` in `1`
step via `const` instead of probing `base` with `.grow`/`.shrink` (avoiding the
`1 ≤ cert.spaceBound s₀` guard needed for general `base`). -/
@[expose] def adjustRSubroutineCodeBaseZero (isExact : Bool) (C : ℕ) {r_ds k_init : ℕ}
    (P : SubroutineCode (wordBasis isExact) r_ds k_init) (inRegs outRegs : List (Fin r_ds)) :
    SubroutineCode .exact (rBidirRegs r_ds C) (k_init + 1) :=
  { adjustRSubroutineCode isExact C P inRegs outRegs with
    initCode := rInitCode true isExact C k_init P.initParams P.initCode }

/-- Representation invariant for deterministic `adjustRStateTransition` and
`adjustRStateTransitionBaseZero`. -/
@[expose] def rBidirRep {State : Type u} {r C : ℕ} (base w₁ w₂ : ℕ)
    (rep : State → RData r → Prop) (s : State) (z : RData (rBidirRegs r C)) : Prop :=
  z.Bounded w₂ ∧
    RMultiRel r (3 * C) base w₁ w₂ (rDecode r C base w₁ w₂ z) (z.comap (rBidirMultiMap r C)) ∧
    rep s (rDecode r C base w₁ w₂ z)

private theorem clearNonKept_exec {r C base w₁ w₂ L_peak : ℕ} (outRegs : List (Fin r))
    {bgMem : ℕ → ℕ} {src : RData r} {v : RData (rBidirRegs r C)} (hw₂ : 2 ≤ w₂)
    (hvb : v.Bounded w₂) (hvfr : v.frontier ≤ L_peak)
    (hvr : RMultiRel r (3 * C) base w₁ w₂ src (v.comap (rBidirMultiMap r C)))
    (hbg : ∀ a < base, v.mem a = bgMem a)
    (hout : ∀ i ∈ outRegs, v.regs (rLane r C i) = min (src.regs i) (2 ^ w₂ - 1)) :
    let yCan := canonicalRData r C base w₁ w₂ outRegs (fun a => if a < base then bgMem a else 0) src
    RDemonicExec w₂ L_peak (RCode.ofCode (clearCode (nonKeptRegsR r C outRegs))) v
      (rBidirRegs r C) fun z =>
      z = yCan ∧ z.Bounded w₂ ∧
        RMultiRel r (3 * C) base w₁ w₂ src (z.comap (rBidirMultiMap r C)) ∧
        (∀ i ∈ outRegs, z.regs (rLane r C i) = min (src.regs i) (2 ^ w₂ - 1)) ∧
        ∀ a < base, z.mem a = bgMem a := by
  let qs := nonKeptRegsR r C outRegs
  obtain ⟨zD, hzD, hz0, hzm, hzf⟩ := exec_clearCode (w := w₂) qs v.toData
  have hlen : qs.length ≤ rBidirRegs r C := (List.length_filter_le _ _).trans (by simp)
  refine (RDemonicExec.of_execWithin_regOnly hvfr (isRegOnly_clearCode qs) hzD).mono hlen ?_
  rintro z rfl
  have hzb : (⟨zD.regs, zD.mem, v.frontier⟩ : RData (rBidirRegs r C)).Bounded w₂ :=
    ⟨⟨fun q => by
      by_cases hq : q ∈ qs
      · simpa only [RData.toData_regs, hz0 q hq] using fits_zero w₂
      · simpa only [RData.toData_regs, hzf q hq] using hvb.regs_fits q,
      hzm ▸ hvb.1.2⟩, hvb.2.1, fun a ha => hzm ▸ hvb.2.2 a ha⟩
  have hzr := rMultiRel_frame_low hvr hzb
    (fun j hj => hzf _ (by simp [qs, nonKeptRegsR, isKeptR, hj]))
    (hzf _ (by simp [qs, nonKeptRegsR, isKeptR])) rfl hzm
  have hzout : ∀ i ∈ outRegs, zD.regs (rLane r C i) = min (src.regs i) (2 ^ w₂ - 1) := fun i hi =>
    (hzf _ (by simp [qs, nonKeptRegsR, isKeptR, hi])).trans (hout i hi)
  have hmem : ∀ a < base, zD.mem a = bgMem a := fun a ha => (congrFun hzm a).trans (hbg a ha)
  exact ⟨eq_canonicalRData hw₂ hzb hzr hmem hzout fun q hq =>
      hz0 q (by simp [qs, nonKeptRegsR, hq]),
    hzb, hzr, hzout, hmem⟩

/-- Tight frontier-bounded demonic initialization specification for `rInitCode`, backing
`adjustRStateTransition` (`baseZero = false`, requiring `1 ≤ cert.spaceBound s₀`, which together
with `hw₂` and `hfit₀_w₁` implies `1 ≤ w₁`) and `adjustRStateTransitionBaseZero` (`baseZero = true`,
requiring `base = 0`). Reads `w₁` from `rWidthReg r_ds C` (so `Fits w₂ w₁` is derived from `hx₀`
and implicit for non-vacuity) and guards `hparams_w₁` and `hfit₀_w₁` by `w₁ < w₂ →`. -/
theorem rDetInit_exec {baseZero isExact : Bool} {C r_ds k_init base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Resizable.StateTransitionImpl P D w₁ 0 params s₀)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hbase : if baseZero then base = 0 else 1 ≤ cert.spaceBound s₀)
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hfit₀_w₁ : w₁ < w₂ → Fits w₁ (cert.spaceBound s₀)) {x₀ : RData (rBidirRegs r_ds C)}
    (hx₀ : x₀.Bounded w₂) (hfr₀ : x₀.frontier = base)
    (hpar : ∀ j, x₀.regs (rUniformInitParams C P.initParams j) =
      Fin.snoc (α := fun _ => ℕ) params w₁ j)
    (hfit₀ : Fits w₂ (base + packedWords (cert.spaceBound s₀) w₁ w₂)) :
    let Lp := base + packedWords (cert.spaceBound s₀) w₁ w₂
    let T := rDetStepFactor C w₁ w₂ (rMaxConstBits P.initCode) * cert.initTime +
      rDetInitOverhead r_ds C k_init w₁ w₂ baseZero
    ∃ y : RData (rBidirRegs r_ds C),
      RDemonicExec w₂ Lp (rInitCode baseZero isExact C k_init P.initParams P.initCode) x₀ T
        (· = y) ∧
      rBidirRep base w₁ w₂ cert.rep s₀ y ∧
      rDetStepFactor C w₁ w₂ (rMaxConstBits P.code) * cert.potential (rDecode r_ds C base w₁ w₂ y) ≤
        rDetStepFactor C w₁ w₂ (rMaxConstBits P.code) * cert.initPotential ∧
      ∀ addr < base, y.mem addr = x₀.mem addr := by
  have hfit₀' := fits_src_of_packed_guard (by omega) hfit₀ hfit₀_w₁
  have hbase' : if baseZero then base = 0
      else base + 1 ≤ base + packedWords (cert.spaceBound s₀) w₁ w₂ ∧ Fits w₂ (base + 1) := by
    cases baseZero
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      have hw₁_pos : 1 ≤ w₁ := Nat.pos_of_ne_zero fun h0 => by
        subst h0
        exact Nat.not_lt.mpr hbase (hfit₀_w₁ (by omega))
      have hmul : 1 ≤ cert.spaceBound s₀ * w₁ := Nat.mul_pos hbase hw₁_pos
      have hpw : 1 ≤ packedWords (cert.spaceBound s₀) w₁ w₂ := Nat.div_pos (by omega) (by omega)
      exact ⟨by omega, by fits⟩
    · exact hbase
  obtain ⟨u, src₀, hpre, hub, hmu, _, hru, hsfr₀, hspar₀⟩ :=
    rInitPrefixCode_exec P.initParams params hw₂ hC hparams_w₁ hx₀ hfr₀ hbase' hpar
  obtain ⟨ySrc, hyExec, hyRep, hyPot, _⟩ := cert.init_exec hru.src_bounded hsfr₀ hspar₀
    (by simpa using hfit₀')
  have hcomp := compileRCode_exec (isExact := isExact) (C := C) (base := base)
    (S_peak := cert.spaceBound s₀) hw₂ hC hfit₀ hub hru (by simpa using hyExec)
  have hstrong := (hpre.seq_eq (hcomp.post_frontier_le.seq fun v ⟨⟨_, hs', hvb, hvr, hvm⟩, hvfr⟩ =>
    clearNonKept_exec [] hw₂ hvb hvfr (hs' ▸ hvr)
      (fun a ha => (hvm a ha).trans (congrFun hmu a)) (fun _ h => nomatch h))).mono
    (T₂ := rDetStepFactor C w₁ w₂ (rMaxConstBits P.initCode) * cert.initTime +
      rDetInitOverhead r_ds C k_init w₁ w₂ baseZero)
    (by
      dsimp only [rDetStepFactor, rDetInitOverhead, rDetInitPrefixSteps]
      split_ifs <;> omega)
    (fun _ h => h)
  obtain ⟨z, ⟨hz, hzb, hzr, _, hzm⟩, _⟩ := hstrong.exists_post_frontier_le
  have hdec := rDecode_eq hzr
  exact ⟨z, hstrong.mono le_rfl fun _ h => h.1.trans hz.symm, ⟨hzb, hdec ▸ hzr, hdec ▸ hyRep⟩,
    hdec ▸ Nat.mul_le_mul_left _ hyPot, hzm⟩

/-- Tight frontier-bounded demonic single-step specification for `wrapRBidirBody`, backing
`adjustRStateTransition` and `adjustRStateTransitionBaseZero`. Scopes `hout_cov` and `hout_fit_w₂`
to the designated `(s, o)` step, guarding `hpeak_w₁` by `w₁ < w₂ →` and `hout_fit_w₂` by
`w₂ < w₁ →`. -/
theorem rDetStep_exec {isExact : Bool} {C r_ds k_init base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Resizable.StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    {s : D.State} {z : RData (rBidirRegs r_ds C)} (o : D.Op)
    (hout_cov : ∀ (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_fit_w₂ : w₂ < w₁ → ∀ {x y n}, cert.rep s x → cert.argMatch o x.regs →
      RDemonicExec w₁ (cert.peakSpaceBound s o) P.code x n (· = y) →
      ∀ i ∈ outRegs, Fits w₂ (y.regs i))
    (hr : rBidirRep base w₁ w₂ cert.rep s z) (hv : D.valid s o)
    (harg : laneArgMatch r_ds (3 * C) w₁ P.input cert.encode cert.argMatch o
      (z.toData.comap (Fin.castAdd 3)).regs)
    (hpeak_w₁ : w₁ < w₂ → Fits w₁ (cert.peakSpaceBound s o))
    (hfit : Fits w₂ (base + packedWords (cert.peakSpaceBound s o) w₁ w₂)) :
    let Lp := base + packedWords (cert.peakSpaceBound s o) w₁ w₂
    let F := rDetStepFactor C w₁ w₂ (rMaxConstBits P.code)
    let ov := rDetBodyOverhead r_ds C w₁ w₂ inRegs.length outRegs.length
    ∃ (y : RData (rBidirRegs r_ds C)) (s' : D.State) (a : D.Result o) (n' : ℕ),
      RDemonicExec w₂ Lp (wrapRBidirBody isExact C inRegs outRegs P.code) z n' (· = y) ∧
      D.step s o s' a ∧
      laneDecode r_ds (3 * C) outRegs cert.decode o (y.toData.comap (Fin.castAdd 3)).regs =
        some a ∧
      rBidirRep base w₁ w₂ cert.rep s' y ∧
      (∀ addr < base, y.mem addr = z.mem addr) ∧
      n' + F * cert.potential (rDecode r_ds C base w₁ w₂ y) ≤
        F * cert.charge s o + ov + F * cert.potential (rDecode r_ds C base w₁ w₂ z) := by
  let src := rDecode r_ds C base w₁ w₂ z
  let xInD := updateFromLanes r_ds (3 * C) inRegs (z.toData.comap (Fin.castAdd 3)).regs src.toData
  let xIn : RData r_ds := ⟨xInD.regs, src.mem, src.frontier⟩
  have hfit_in := laneArgMatch_fits harg (cert.arguments_fit o hv) hin_only
  obtain ⟨hxIn_persist, hxIn_d⟩ :=
    updateFromLanes_frame_bounded hin_only hfit_in (cert.bounded hr.2.2).1
  have hxIn_bdd : xIn.Bounded w₁ := ⟨hxIn_d, (cert.bounded hr.2.2).2.1, (cert.bounded hr.2.2).2.2⟩
  have hxIn_rep := cert.rep_supported (x := src) (x' := xIn) hxIn_persist rfl
    (fun _ _ _ => rfl) hxIn_bdd hr.2.2
  have hxIn_pot := cert.potential_supported (x := src) (x' := xIn) hxIn_persist rfl
    (fun _ _ _ => rfl) hr.2.2
  have hxIn_arg := laneArgMatch_update harg hin_cov src.toData
  have hpeak' := fits_src_of_packed_guard (by omega) hfit hpeak_w₁
  obtain ⟨ySrc, s', a, n, hex, hstep, hdec, hrep', _, hpot⟩ :=
    cert.step_exec o hxIn_rep hv hxIn_arg (by simpa using hpeak')
  have hfr_le := (packed_frontier_bounds (S := cert.peakSpaceBound s o) hr.2.1
    (by simpa using hex.frontier_le)).2
  obtain ⟨pD, hpD, hpDb, hpDm, _, hpDr⟩ := packSelectedRegs_exec hw₂
    (two_pow_le_radix_pow (width_le_three_mul_half hw₂ hC)) inRegs (hr.1.1.comap _)
    (rData_comap_castAdd r_ds C z ▸ hr.2.1.data_rel) hfit_in
  obtain ⟨hub, hru⟩ := rMultiRel_of_extend hxIn_bdd hr.1 hpDb hpDm hpDr hr.2.1.frontier_eq
    (by simpa [RData.comap, rBidirMultiMap_size] using hr.2.1.size_eq)
  have h1 := liftBidirR_exec hfr_le (packSelectedRegs_isRegOnlyCode r_ds (3 * C) inRegs) hpD
  have h2 := compileRCode_exec (isExact := isExact) (C := C) (base := base)
    (S_peak := cert.peakSpaceBound s o) hw₂ hC hfit hub hru (by simpa using hex)
  let n' := rDetStepFactor C w₁ w₂ (rMaxConstBits P.code) * n +
    rDetBodyOverhead r_ds C w₁ w₂ inRegs.length outRegs.length
  have hstrong := (h1.seq_eq (h2.post_frontier_le.seq fun v ⟨⟨_, ht', hvb, hvr, hvm⟩, hvfr⟩ => by
    rw [ht'] at hvr
    obtain ⟨qD, hqD, hqDb, hqDm, hqDr, hqOut, _⟩ := unpackSelectedRegs_exec hw₂ outRegs
      (hvb.1.comap _) (rData_comap_castAdd r_ds C v ▸ hvr.data_rel)
    obtain ⟨hwb, hwr⟩ := rMultiRel_of_extend hvr.src_bounded hvb hqDb hqDm hqDr hvr.frontier_eq
      (by simpa [RData.comap, rBidirMultiMap_size] using hvr.size_eq)
    exact (liftBidirR_exec hvfr (unpackSelectedRegs_isRegOnlyCode r_ds (3 * C) outRegs) hqD).seq_eq
      (clearNonKept_exec outRegs hw₂ hwb hvfr hwr
        (fun a ha => (congrFun hqDm a).trans ((hvm a ha).trans (congrFun hpDm a)))
        fun i hi => ((Fin.castAdd_injective _ _).extend_apply qD.regs v.regs _).trans
          (hqOut i hi)))).mono
    (T₂ := n')
    (by
      dsimp only [n', rDetStepFactor, rDetBodyOverhead, ioOverhead]
      split_ifs <;> omega)
    (fun _ h => h)
  obtain ⟨y, ⟨hy, hyb, hyr, hyout, hym⟩, _⟩ := hstrong.exists_post_frontier_le
  have hdec_y := rDecode_eq hyr
  have hF := Nat.mul_le_mul_left (rDetStepFactor C w₁ w₂ (rMaxConstBits P.code)) hpot
  simp only [Nat.mul_add] at hF
  refine ⟨y, s', a, n', hstrong.mono le_rfl fun _ h => h.1.trans hy.symm, hstep,
    (laneDecode_eq (O := Unit) (Result := fun _ => D.Result o) (decode := fun _ => cert.decode o)
      (fun _ => hout_cov) (o := ()) hyout fun i hi => (le_or_gt w₁ w₂).elim
        (fun h => ((cert.bounded hrep').regs_fits i).mono h)
        fun h => hout_fit_w₂ h hxIn_rep hxIn_arg (by simpa using hex) i hi).trans hdec,
    ⟨hyb, hdec_y ▸ hyr, hdec_y ▸ hrep'⟩, hym, ?_⟩
  rw [hdec_y, ← hxIn_pot]
  omega

private theorem rDecode_congr_of_input {r C base w₁ w₂ : ℕ} {input : Fin r → Bool}
    {z z' : RData (rBidirRegs r C)} (hw₂ : 0 < w₂)
    (hrel : RMultiRel r (3 * C) base w₁ w₂ (rDecode r C base w₁ w₂ z)
      (z.comap (rBidirMultiMap r C)))
    (hreg : ∀ q, rLaneInput r C input q = false → z'.regs q = z.regs q)
    (hmem : ∀ a, base ≤ a → a < z.frontier → z'.mem a = z.mem a) :
    rDecode r C base w₁ w₂ z' = rDecode r C base w₁ w₂ z ∧
      (∀ j : Fin (multiRegs r (3 * C)),
        z'.regs (Fin.castAdd 3 (Fin.castAdd r j)) = z.regs (Fin.castAdd 3 (Fin.castAdd r j))) ∧
      z'.regs (rSizeReg r C) = z.regs (rSizeReg r C) ∧
      (∀ a, base ≤ a → a < base + packedWords (rDecode r C base w₁ w₂ z).frontier w₁ w₂ →
        z'.mem a = z.mem a) := by
  have hlow (j : Fin (multiRegs r (3 * C))) :
      z'.regs (Fin.castAdd 3 (Fin.castAdd r j)) = z.regs (Fin.castAdd 3 (Fin.castAdd r j)) :=
    hreg _ (by
      have hlt : (Fin.castAdd 3 (Fin.castAdd r j)).val < bidirRegs r C := (Fin.castAdd r j).isLt
      simp only [rLaneInput, hlt, ↓reduceDIte]
      exact laneInput_castAdd r (3 * C) input j)
  have hsz := hreg (rSizeReg r C) (by simp [rLaneInput])
  have hmem' (a : ℕ) (hlo : base ≤ a)
      (hhi : a < base + packedWords (rDecode r C base w₁ w₂ z).frontier w₁ w₂) :
      z'.mem a = z.mem a := hmem a hlo (hrel.frontier_eq ▸ hhi)
  exact ⟨rDecode_congr hw₂ hlow hsz hmem', hlow, hsz, hmem'⟩

section AdjustRStateTransition

variable {isExact : Bool} {C r_ds k_init base w₁ w₂ : ℕ}
  {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
  {params : Fin k_init → ℕ} {s₀ : D.State}

/-- Shared `baseZero`-indexed uniform deterministic wrapper lifting a Resizable Word RAM
`StateTransitionImpl` (starting at `srcBase = 0`) bidirectionally from width `w₁` to `w₂`
(`2 ≤ w₂`, `w₁ ≤ C * w₂`), specializing to `adjustRStateTransition` (`baseZero = false`, general
`base` with `1 ≤ cert.spaceBound s₀`) and `adjustRStateTransitionBaseZero` (`baseZero = true`,
`base = 0` without that guard). Because `rWidthReg r_ds C` holds `w₁` in a `w₂`-bounded initial
state (and `rBidirRep` embeds `RMultiRel`), `Fits w₂ w₁` (`w₁ < 2 ^ w₂`) is implicit for
non-vacuity of `init_exec` and `rBidirRep`. -/
@[expose] def adjustRStateTransitionWith (baseZero : Bool)
    (cert : Resizable.StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hbase : if baseZero then base = 0 else 1 ≤ cert.spaceBound s₀)
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hfit₀_w₁ : w₁ < w₂ → Fits w₁ (cert.spaceBound s₀))
    (hpeak_w₁ : w₁ < w₂ → ∀ {s x} (o), cert.rep s x → D.valid s o →
      Fits w₁ (cert.peakSpaceBound s o))
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {s} (o), D.valid s o → ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_fit_w₂ : w₂ < w₁ → ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      cert.argMatch o x.regs → RDemonicExec w₁ (cert.peakSpaceBound s o) P.code x n (· = y) →
      ∀ i ∈ outRegs, Fits w₂ (y.regs i)) :
    Resizable.StateTransitionImpl
      (if baseZero then adjustRSubroutineCodeBaseZero isExact C P inRegs outRegs
        else adjustRSubroutineCode isExact C P inRegs outRegs)
      D w₂ base (Fin.snoc params w₁) s₀ where
  spaceBound s := packedWords (cert.spaceBound s) w₁ w₂
  peakSpaceBound s o := packedWords (cert.peakSpaceBound s o) w₁ w₂
  initTime := rDetStepFactor C w₁ w₂ (rMaxConstBits P.initCode) * cert.initTime +
    rDetInitOverhead r_ds C k_init w₁ w₂ baseZero
  initPotential := rDetStepFactor C w₁ w₂ (rMaxConstBits P.code) * cert.initPotential
  charge s o := rDetStepFactor C w₁ w₂ (rMaxConstBits P.code) * cert.charge s o +
    rDetBodyOverhead r_ds C w₁ w₂ inRegs.length outRegs.length
  rep := rBidirRep base w₁ w₂ cert.rep
  potential z := rDetStepFactor C w₁ w₂ (rMaxConstBits P.code) *
    cert.potential (rDecode r_ds C base w₁ w₂ z)
  encode := rLaneEncode r_ds C cert.encode
  argMatch o regs := laneArgMatch r_ds (3 * C) w₁ P.input cert.encode cert.argMatch o
    (regs ∘ Fin.castAdd 3)
  decode o regs := laneDecode r_ds (3 * C) outRegs cert.decode o (regs ∘ Fin.castAdd 3)
  bounded hr := hr.1
  frontier_le hr := by
    obtain ⟨_, hfr, _⟩ := cert.frontier_le hr.2.2
    have hd := rData_comap_castAdd r_ds C _ ▸ hr.2.1.data_rel
    obtain ⟨hlo, hhi⟩ := packed_frontier_bounds (S := cert.spaceBound _) hr.2.1 (by simpa using hfr)
    cases baseZero <;> exact ⟨hlo, hhi, hd.base_eq⟩
  rep_supported hreg hfr hmem hb' hr := by
    cases baseZero <;>
      · obtain ⟨hd, hlow, hsz, hmem'⟩ := rDecode_congr_of_input (by omega) hr.2.1 hreg hmem
        exact ⟨hb', hd ▸ rMultiRel_congr_mem (by omega) hr.2.1 hb' hlow hsz hfr hmem', hd ▸ hr.2.2⟩
  potential_supported hreg _ hmem hr := by
    cases baseZero <;>
      rw [(rDecode_congr_of_input (by omega) hr.2.1 hreg hmem).1]
  arguments_fit o hv q hq := by
    cases baseZero <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, adjustRSubroutineCodeBaseZero,
          adjustRSubroutineCode, rLaneInput, rLaneEncode] at hq ⊢
        split_ifs at hq ⊢ with hlt
        exact laneEncode_fit (fun i hi => (le_or_gt w₁ w₂).elim
          (fun h => (cert.arguments_fit o hv i hi).mono h) fun h => hin_fit_w₂ h o hv i hi) hq
  encode_matches o regs := by
    cases baseZero <;>
      · dsimp only [Bool.false_eq_true, ↓reduceIte, adjustRSubroutineCodeBaseZero,
          adjustRSubroutineCode]
        convert laneEncode_matches cert.encode_matches o (regs ∘ Fin.castAdd 3) using 1
        funext q
        simp [rLaneInput, rLaneEncode, q.isLt]
  init_exec := by
    cases baseZero <;>
      exact rDetInit_exec cert hw₂ hC hbase hparams_w₁ hfit₀_w₁
  step_exec o hr hv harg hfit := by
    cases baseZero <;>
      exact rDetStep_exec cert inRegs outRegs hw₂ hC hin_cov hin_only
        o (hout_cov o) (fun h {_ _ _} hr' => hout_fit_w₂ h o hr' hv) hr hv harg
        (fun hlt => hpeak_w₁ hlt o hr.2.2 hv) hfit

/-- Uniform deterministic wrapper lifting a Resizable Word RAM `StateTransitionImpl` (starting at
`srcBase = 0`) bidirectionally from width `w₁` to any `w₂` satisfying `2 ≤ w₂` and `w₁ ≤ C * w₂`
at arbitrary `base`, achieving tight packed resting and peak frontiers
`base + packedWords S w₁ w₂` over `Basis.exact` for single-word lane arguments and decoded outputs
fitting in `min w₁ w₂` bits.

Both `initCode` and `code` are uniform in `(w₁, w₂, base)`: `initCode` reads `w₁` from its trailing
initialization parameter `rWidthReg r_ds C` (`Fin.snoc params w₁`) and records `base` in `2` steps
via `.grow (rBaseReg r_ds C); .shrink`, keeping zero trailing slack words under
`hpos : 1 ≤ cert.spaceBound s₀` (which together with `hw₂` and `hfit₀_w₁` implies `1 ≤ w₁`). For
`base = 0` without `hpos`, use `adjustRStateTransitionBaseZero`. Because `rWidthReg r_ds C` holds
`w₁` in a `w₂`-bounded initial state (and `rBidirRep` embeds `RMultiRel`), `Fits w₂ w₁`
(`w₁ < 2 ^ w₂`) is implicit for non-vacuity of `init_exec` and `rBidirRep`. Compose with
`Resizable.StateTransitionImpl.bindLastInitParam` (using `scratch := rBaseReg r_ds C` via
`rUniformInitParams_ne_rBaseReg`) to remove the trailing `w₁` parameter back to `k_init`, and with
`.toStandard` to lift to `Basis.standard`.

Width-fit premises are guarded by their nontrivial regime: `hparams_w₁`, `hfit₀_w₁`, and `hpeak_w₁`
by `w₁ < w₂ →`, and `hin_fit_w₂` and `hout_fit_w₂` by `w₂ < w₁ →`. In the growing regime
(`w₁ < w₂`), `hpeak_w₁` quantifies over all represented states `cert.rep s x` and valid operations
`D.valid s o` at fixed source width `w₁`. -/
abbrev adjustRStateTransition (cert : Resizable.StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hpos : 1 ≤ cert.spaceBound s₀)
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hfit₀_w₁ : w₁ < w₂ → Fits w₁ (cert.spaceBound s₀))
    (hpeak_w₁ : w₁ < w₂ → ∀ {s x} (o), cert.rep s x → D.valid s o →
      Fits w₁ (cert.peakSpaceBound s o))
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {s} (o), D.valid s o → ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_fit_w₂ : w₂ < w₁ → ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      cert.argMatch o x.regs → RDemonicExec w₁ (cert.peakSpaceBound s o) P.code x n (· = y) →
      ∀ i ∈ outRegs, Fits w₂ (y.regs i)) :
    Resizable.StateTransitionImpl (adjustRSubroutineCode isExact C P inRegs outRegs)
      D w₂ base (Fin.snoc params w₁) s₀ :=
  adjustRStateTransitionWith (base := base) false cert inRegs outRegs hw₂ hC hpos
    hparams_w₁ hfit₀_w₁ hpeak_w₁ hin_cov hin_only hin_fit_w₂ hout_cov hout_fit_w₂

/-- Uniform base-zero counterpart of `adjustRStateTransition` targeting
`adjustRSubroutineCodeBaseZero`. Uses `.op (.const (rBaseReg r_ds C) 0)` instead of
`.grow`/`.shrink`, dropping `1 ≤ cert.spaceBound s₀` while keeping `initCode` and `code`
independent of `(w₁, w₂)`. As in `adjustRStateTransition`, `Fits w₂ w₁` (`w₁ < 2 ^ w₂`) is implicit
for non-vacuity of `init_exec` and `rBidirRep`. -/
abbrev adjustRStateTransitionBaseZero (cert : Resizable.StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hfit₀_w₁ : w₁ < w₂ → Fits w₁ (cert.spaceBound s₀))
    (hpeak_w₁ : w₁ < w₂ → ∀ {s x} (o), cert.rep s x → D.valid s o →
      Fits w₁ (cert.peakSpaceBound s o))
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {s} (o), D.valid s o → ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_fit_w₂ : w₂ < w₁ → ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      cert.argMatch o x.regs → RDemonicExec w₁ (cert.peakSpaceBound s o) P.code x n (· = y) →
      ∀ i ∈ outRegs, Fits w₂ (y.regs i)) :
    Resizable.StateTransitionImpl (adjustRSubroutineCodeBaseZero isExact C P inRegs outRegs)
      D w₂ 0 (Fin.snoc params w₁) s₀ :=
  adjustRStateTransitionWith (base := 0) true cert inRegs outRegs hw₂ hC rfl
    hparams_w₁ hfit₀_w₁ hpeak_w₁ hin_cov hin_only hin_fit_w₂ hout_cov hout_fit_w₂

end AdjustRStateTransition

end Cslib.DataStructure.WordRAM.Resizable.WordSize

end
