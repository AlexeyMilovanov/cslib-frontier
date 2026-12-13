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
import CslibFrontier.Tactic.StrideOmega

/-!
# Deterministic Resizable Word RAM Data-Structure Word-Size Adjustment

Bidirectional word-size adjustment for deterministic (demonic-growth-resilient) data structures on
the word-granular **Resizable Word RAM** (`Cslib.WordRAM.Resizable`), mapping source word width
`w₁` to any target width `w₂` with `2 ≤ w₂`, `w₁ ≤ C * w₂`, and `Fits w₂ w₁` (`w₁ < 2 ^ w₂`) while
tightly packing every logical prefix `[0, S)` into `packedWords S w₁ w₂ = (S * w₁ + w₂ - 1) / w₂`
contiguous `w₂`-bit words starting at `base` (zero trailing slack words beyond ceiling division)
and preserving caller memory `[0, base)`.

1. **Shared resizable bidirectional register layout and decoding (`rBaseReg`, `rSizeReg`, `rLane`,
   `rLaneEmb`, `rDecode`, `rBidirMultiMap_size`, `rData_comap_castAdd`, `rDecode_eq`,
   `fits_src_of_packed_guard`):** Persistent multi-limb state, `base`, `w₁`, and the logical
   frontier sit in the dedicated prefix/frontier slots of `rBidirRegs r_ds C` (`bidirRegs r_ds C +
   3`), while caller-facing single-word initialization parameters, inputs, and outputs reuse the
   upper `r_ds` lanes (carrying values fitting in `min w₁ w₂` bits). Shared helpers are reused by
   the companion register-reduction and randomized modules.
2. **Fixed-parameter deterministic `SubroutineCode` and `StateTransitionImpl` (`rInitCode`,
   `wrapRBidirBody`, `adjustRSubroutineCode`, `rDetInit_exec`, `rDetStep_exec`,
   `adjustRStateTransition`):** Wraps `Resizable.SubroutineCode (wordBasis isExact) r_ds`
   and `Resizable.StateTransitionImpl` (starting at `srcBase = 0`) using `compileRCode` over
   `Basis.exact` (compose with `Resizable.StateTransitionImpl.toStandard` for `Basis.standard`),
   zeroing non-kept registers after unpacking `outRegs` so demonic `.grow` residue never violates
   the unique post-state contract `RDemonicExec ... (· = y)`.
   - **Fixed-parameter `(base, w₁)` `initCode`:** While compiled operation body execution (`code` /
     `wrapRBidirBody`) is uniform in `(w₁, w₂, base)`, `initCode` specializes to fixed compile-time
     `(base, w₁)` via `loadWordConstCode` (adding `Θ(log base + log w₁)` constant-loading code size
     alongside clearing `r * (3 * C)` limbs and packing `k_init` lanes, totaling
     `rDetInitPrefixSteps` steps while preserving the strict `base + packedWords S_peak w₁ w₂` peak
     frontier without a speculative `.grow`/`.shrink` probe of `base`). Fully uniform runtime
     initialization is tracked on `#13297`.
   - **Regime-guarded width fits (`hw₁_fit`, `hparams_w₁`, `hfit₀_w₁`, `hpeak_w₁`, `hin_fit_w₂`,
     `hout_fit_w₂`):** Whenever `w₂ ≤ w₁`, `Fits w₁ S` follows directly from `0 < w₂` and
     `Fits w₂ (base + packedWords S w₁ w₂)` and `Fits w₁ (params j)` follows from `x₀.Bounded w₂`,
     so `hparams_w₁`, `hfit₀_w₁`, and `hpeak_w₁` are guarded by `w₁ < w₂ →`. Symmetrically,
     `hw₁_fit`, `hin_fit_w₂`, and `hout_fit_w₂` follow automatically when `w₁ ≤ w₂` and are guarded
     by `w₂ < w₁ →`. In the growing regime (`w₁ < w₂`), `hpeak_w₁` on
     `adjustRStateTransition` quantifies over all valid `(s, o)` at fixed source width `w₁`
     (covering fixed-width bounded-capacity instances with `cert.peakSpaceBound s o < 2 ^ w₁`, not
     asymptotically unbounded `D.State`).
3. **Companion module:** Base-zero combined word-size and register-count reduction lives in
   `CslibFrontier.DataStructure.WordRAM.Resizable.WordSizeRegisterReduce` (general-`base` reduction
   awaiting `compileRCode_execAbove` is tracked on `#13297`).

## Main definitions

* `Cslib.DataStructure.WordRAM.Resizable.WordSize.rBaseReg`, `rSizeReg`, `rLane`, `rLaneEmb`,
  `rDecode`, `rLaneInput`, `rLaneEncode`, `rBidirRep`: shared resizable bidirectional layout,
  lane calling-convention adapters, decoder, and representation invariant.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.rDetStepFactor`, `rDetBodyOverhead`,
  `rDetInitPrefixSteps`, `rDetInitOverhead`: step dilation and additive overhead constants.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.rInitCode`, `wrapRBidirBody`,
  `adjustRSubroutineCode`, `adjustRStateTransition`: fixed-parameter `(base, w₁)` deterministic
  bidirectional wrappers for `Resizable.SubroutineCode` and `Resizable.StateTransitionImpl`.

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

private abbrev rWidthReg (r cap : ℕ) : Fin (rBidirRegs r cap) :=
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

/-- Instruction count of the fixed-parameter `(base, w₁)` initialization prefix writing `base`,
`w₁`, logical frontier `0`, and packed `initParams` (scales as `Θ(log base + log w₁)`). -/
abbrev rDetInitPrefixSteps (r C k_init base w₁ : ℕ) : ℕ :=
  r * (3 * C) + 3 * (Nat.log 2 base + 1) + 3 * (Nat.log 2 w₁ + 1) + 1 + packSteps (3 * C) k_init

/-- Additive initialization instruction overhead of `adjustRSubroutineCode`. -/
abbrev rDetInitOverhead (r C k_init base w₁ w₂ : ℕ) : ℕ :=
  rDetInitPrefixSteps r C k_init base w₁ + detBodyOverhead r C w₁ w₂ + rBidirRegs r C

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

private def bidirInitPrefix (r C k_init base w₁ : ℕ) (initParams : Fin k_init → Fin r) :
    Code .exact (bidirRegs r C) :=
  .seq (clearCode (List.ofFn (Fin.castLE (show r * (3 * C) ≤ bidirRegs r C by
    dsimp [bidirRegs, multiRegs]
    omega)))) <|
  .seq (loadWordConstCode (subBaseReg r (3 * C)) (subCurReg r (3 * C)) base) <|
  .seq (loadWordConstCode (Fin.castAdd r (multiWidthReg r (3 * C))) (subCurReg r (3 * C)) w₁) <|
  packSelectedRegs r (3 * C) (List.ofFn initParams)

private def rInitPrefixCode (r C k_init base w₁ : ℕ) (initParams : Fin k_init → Fin r) :
    RCode .exact (rBidirRegs r C) :=
  .seq (.op (.const (rSizeReg r C) 0)) (liftBidirR (bidirInitPrefix r C k_init base w₁ initParams))

private theorem rInitPrefixCode_exec {r C k_init base w₁ w₂ L_peak : ℕ}
    (initParams : Fin k_init ↪ Fin r) (params : Fin k_init → ℕ)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁)
    (hparams_w₁ : ∀ j, Fits w₁ (params j)) {x₀ : RData (rBidirRegs r C)}
    (hx₀ : x₀.Bounded w₂) (hfr₀ : x₀.frontier = base) (hL : base ≤ L_peak)
    (hpar : ∀ j, x₀.regs (rLane r C (initParams j)) = params j) :
    ∃ (u : RData (rBidirRegs r C)) (src₀ : RData r),
      RDemonicExec w₂ L_peak (rInitPrefixCode r C k_init base w₁ initParams) x₀
        (rDetInitPrefixSteps r C k_init base w₁) (· = u) ∧
      u.Bounded w₂ ∧ u.mem = x₀.mem ∧ u.frontier = base ∧
      RMultiRel r (3 * C) base w₁ w₂ src₀ (u.comap (rBidirMultiMap r C)) ∧
      src₀.frontier = 0 ∧ ∀ j, src₀.regs (initParams j) = params j := by
  let u₀ := x₀.set (rSizeReg r C) 0
  have hu₀_bdd : u₀.Bounded w₂ := hx₀.set (fits_zero w₂)
  let clearDs : List (Fin (bidirRegs r C)) := List.ofFn
    (Fin.castLE (show r * (3 * C) ≤ bidirRegs r C by fin_index [bidirRegs, multiRegs]))
  obtain ⟨z₁, h1, hclr₁, hm₁, hkp₁⟩ := exec_clearCode (w := w₂) clearDs
    (u₀.toData.comap (Fin.castAdd 3))
  obtain ⟨z₂, h2, hb₂, hm₂, hr₂⟩ := loadWordConstCode_exec (dst := subBaseReg r (3 * C))
    (tmp := subCurReg r (3 * C)) (by fin_index [subBaseReg, subCurReg, multiBaseReg, multiScratch])
    base (hfr₀ ▸ hx₀.2.1) z₁
  obtain ⟨z₃, h3, hw₃, hm₃, hr₃⟩ := loadWordConstCode_exec
    (dst := Fin.castAdd r (multiWidthReg r (3 * C))) (tmp := subCurReg r (3 * C))
    (by fin_index [multiWidthReg, subCurReg, multiScratch]) w₁ hw₁_fit z₂
  have hz₃b := h3.bounded (h2.bounded (h1.bounded (hu₀_bdd.1.comap _)))
  have hz₃_reg {q : Fin (bidirRegs r C)} (hw : q ≠ Fin.castAdd r (multiWidthReg r (3 * C)))
      (hc : q ≠ subCurReg r (3 * C)) (hb : q ≠ subBaseReg r (3 * C)) : z₃.regs q = z₁.regs q :=
    (hr₃ q hw hc).trans (hr₂ q hb hc)
  have hz₃_low (i : Fin r) (k : Fin (3 * C)) :
      z₃.regs (Fin.castAdd r (multiLimb r (3 * C) i k)) = 0 :=
    let hlt := multiLimb_lt r (3 * C) i k
    (hz₃_reg (by fin_index [multiWidthReg]) (by fin_index [subCurReg, multiScratch])
      (by fin_index [subBaseReg, multiBaseReg])).trans <|
      hclr₁ _ (List.mem_ofFn.mpr ⟨⟨_, hlt⟩, Fin.ext rfl⟩)
  have hrel₃ :
      MultiRel r (3 * C) base 0 w₁ w₂ ⟨fun _ => 0, fun _ => 0⟩ (z₃.comap (Fin.castAdd r)) :=
    ⟨hz₃b.comap _, fun _ => fits_zero w₁,
      (hr₃ _ (by fin_index [multiBaseReg, multiWidthReg])
        (by fin_index [multiBaseReg, subCurReg, multiScratch])).trans hb₂, hw₃,
      fun i _ hj => let ⟨k, hk⟩ := List.mem_ofFn.mp hj
        hk ▸ hz₃_low i k ▸ Nat.zero_lt_of_lt (one_lt_radix hw₂),
      fun i => value_eq_zero_of_forall fun _ hj => let ⟨k, hk⟩ := List.mem_ofFn.mp hj
        hk ▸ hz₃_low i k,
      packedMem_zero (by omega) fun _ hlo hhi =>
        absurd hlo (Nat.not_le.mpr (by simpa [packedWords_zero] using hhi))⟩
  have hz₃_par (j : Fin k_init) : z₃.regs (lane r (3 * C) (initParams j)) = params j :=
    (hz₃_reg (by fin_index [lane, multiWidthReg, multiRegs, multiScratchCount])
      (by fin_index [lane, subCurReg, multiScratch, multiRegs, multiScratchCount])
      (by fin_index [lane, subBaseReg, multiBaseReg, multiRegs, multiScratchCount])).trans <|
      (hkp₁ _ fun hm => let ⟨k, hk⟩ := List.mem_ofFn.mp hm
        absurd k.isLt (by fin_index [lane, multiRegs])).trans <|
      (Function.update_of_ne (by fin_index [rSizeReg, bidirRegs]) _ _).trans (hpar j)
  obtain ⟨z₄, h4, hz₄b, hm₄, _, hr₄⟩ := packSelectedRegs_exec hw₂
    (two_pow_le_radix_pow (width_le_three_mul_half hw₂ hC)) (List.ofFn initParams) hz₃b hrel₃
    fun _ hi => let ⟨j, hj⟩ := List.mem_ofFn.mp hi
      hj ▸ hz₃_par j ▸ hparams_w₁ j
  have hm_eq := hm₄.trans (hm₃.trans (hm₂.trans hm₁))
  have he := (RDemonicExec.const (d := rSizeReg r C) (hfr₀ ▸ hL) (fits_zero w₂)).seq_eq
    (liftBidirR_exec (c := bidirInitPrefix r C k_init base w₁ initParams) (x := u₀) (hfr₀ ▸ hL)
      ⟨isRegOnly_clearCode _, loadWordConstCode_isRegOnlyCode ..,
        loadWordConstCode_isRegOnlyCode .., packSelectedRegs_isRegOnlyCode ..⟩
      (h1.seq (h2.seq (h3.seq h4))))
  let srcD := updateFromLanes r (3 * C) (List.ofFn initParams) z₃.regs ⟨fun _ => 0, fun _ => 0⟩
  obtain ⟨hub, hru⟩ := rMultiRel_of_extend (src := ⟨srcD.regs, fun _ => 0, 0⟩)
    ⟨⟨hr₄.src_regs_lt, fun _ => fits_zero w₁⟩, fits_zero w₁, fun _ _ => rfl⟩ hu₀_bdd hz₄b hm_eq hr₄
    (by simp [u₀, hfr₀, packedWords_zero]) (by simp [u₀])
  exact ⟨_, _, he.mono (by
      simp [clearDs, rDetInitPrefixSteps]
      omega) fun _ => id,
    hub, hm_eq, hfr₀, hru, rfl, fun j => by simp [srcD, updateFromLanes, hz₃_par j]⟩

/-- Fixed-parameter `(base, w₁)` compiled initialization routine for `adjustRSubroutineCode`.
Materializes `base` and `w₁` at compile time via `loadWordConstCode` (`Θ(log base + log w₁)`
constant-loading code size alongside clearing `r * (3 * C)` limbs and packing `k_init` lanes,
totaling `rDetInitPrefixSteps`); uniform runtime initialization is tracked on `#13297`. Specified by
`rDetInit_exec`. -/
def rInitCode (isExact : Bool) (C k_init base w₁ : ℕ) {r : ℕ}
    (initParams : Fin k_init → Fin r) (initCode : RCode (wordBasis isExact) r) :
    RCode .exact (rBidirRegs r C) :=
  .seq (rInitPrefixCode r C k_init base w₁ initParams) <|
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

/-- Fixed-parameter `(base, w₁)` bidirectionally word-size-adjusted deterministic Resizable Word
RAM `SubroutineCode`. Its compiled operation body `code` is uniform in `(w₁, w₂, base)`, whereas
`initCode` specializes to compile-time `(base, w₁)` via `loadWordConstCode` (adding
`Θ(log base + log w₁)` constant-loading code size alongside clearing `r_ds * (3 * C)` limbs and
packing `k_init` lanes, totaling `rDetInitPrefixSteps` steps while preserving the strict
`base + packedWords S_peak w₁ w₂` peak frontier without a speculative `.grow`/`.shrink` probe of
`base`). Fully uniform runtime initialization is tracked on `#13297`. -/
@[expose] def adjustRSubroutineCode (isExact : Bool) (C base w₁ : ℕ) {r_ds k_init : ℕ}
    (P : SubroutineCode (wordBasis isExact) r_ds k_init) (inRegs outRegs : List (Fin r_ds)) :
    SubroutineCode .exact (rBidirRegs r_ds C) k_init where
  baseReg := rBaseReg r_ds C
  initParams := P.initParams.trans (rLaneEmb r_ds C)
  input := rLaneInput r_ds C P.input
  input_baseReg_false := by
    have hlt : (rBaseReg r_ds C).val < bidirRegs r_ds C := by
      dsimp [rBaseReg, multiBaseReg, bidirRegs, multiRegs]
      omega
    simp only [rLaneInput, hlt, ↓reduceDIte]
    exact laneInput_castAdd r_ds (3 * C) P.input (multiBaseReg r_ds (3 * C))
  initCode := rInitCode isExact C k_init base w₁ P.initParams P.initCode
  code := wrapRBidirBody isExact C inRegs outRegs P.code

/-- Representation invariant for deterministic `adjustRStateTransition`. -/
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
`adjustRStateTransition`. Guards `hparams_w₁` and `hfit₀_w₁` by `w₁ < w₂ →` and `hw₁_fit` by
`w₂ < w₁ →`. -/
theorem rDetInit_exec {isExact : Bool} {C r_ds k_init base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Resizable.StateTransitionImpl P D w₁ 0 params s₀)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hw₁_fit : w₂ < w₁ → Fits w₂ w₁) (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hfit₀_w₁ : w₁ < w₂ → Fits w₁ (cert.spaceBound s₀)) {x₀ : RData (rBidirRegs r_ds C)}
    (hx₀ : x₀.Bounded w₂) (hfr₀ : x₀.frontier = base)
    (hpar : ∀ j, x₀.regs (rLane r_ds C (P.initParams j)) = params j)
    (hfit₀ : Fits w₂ (base + packedWords (cert.spaceBound s₀) w₁ w₂)) :
    let Lp := base + packedWords (cert.spaceBound s₀) w₁ w₂
    let T := rDetStepFactor C w₁ w₂ (rMaxConstBits P.initCode) * cert.initTime +
      rDetInitOverhead r_ds C k_init base w₁ w₂
    ∃ y : RData (rBidirRegs r_ds C),
      RDemonicExec w₂ Lp (rInitCode isExact C k_init base w₁ P.initParams P.initCode) x₀ T
        (· = y) ∧
      rBidirRep base w₁ w₂ cert.rep s₀ y ∧
      rDetStepFactor C w₁ w₂ (rMaxConstBits P.code) * cert.potential (rDecode r_ds C base w₁ w₂ y) ≤
        rDetStepFactor C w₁ w₂ (rMaxConstBits P.code) * cert.initPotential ∧
      ∀ addr < base, y.mem addr = x₀.mem addr := by
  have hw₁' : Fits w₂ w₁ := (le_or_gt w₁ w₂).elim (fun h => lt_of_le_of_lt h Nat.lt_two_pow_self)
    hw₁_fit
  have hpar' : ∀ j, Fits w₁ (params j) := fun j =>
    (lt_or_ge w₁ w₂).elim (fun h => hparams_w₁ h j) fun h => (hpar j ▸ hx₀.regs_fits _).mono h
  have hfit₀' := fits_src_of_packed_guard (by omega) hfit₀ hfit₀_w₁
  obtain ⟨u, src₀, hpre, hub, hmu, _, hru, hsfr₀, hspar₀⟩ :=
    rInitPrefixCode_exec P.initParams params hw₂ hC hw₁' hpar' hx₀ hfr₀
      (Nat.le_add_right _ _) hpar
  obtain ⟨ySrc, hyExec, hyRep, hyPot, _⟩ := cert.init_exec hru.src_bounded hsfr₀ hspar₀
    (by simpa using hfit₀')
  have hcomp := compileRCode_exec (isExact := isExact) (C := C) (base := base)
    (S_peak := cert.spaceBound s₀) hw₂ hC hfit₀ hub hru (by simpa using hyExec)
  have hstrong := (hpre.seq_eq (hcomp.post_frontier_le.seq fun v ⟨⟨_, hs', hvb, hvr, hvm⟩, hvfr⟩ =>
    clearNonKept_exec [] hw₂ hvb hvfr (hs' ▸ hvr)
      (fun a ha => (hvm a ha).trans (congrFun hmu a)) (fun _ h => nomatch h))).mono
    (T₂ := rDetStepFactor C w₁ w₂ (rMaxConstBits P.initCode) * cert.initTime +
      rDetInitOverhead r_ds C k_init base w₁ w₂)
    (by
      dsimp only [rDetStepFactor, rDetInitOverhead, rDetInitPrefixSteps]
      split_ifs <;> omega)
    (fun _ h => h)
  obtain ⟨z, ⟨hz, hzb, hzr, _, hzm⟩, _⟩ := hstrong.exists_post_frontier_le
  have hdec := rDecode_eq hzr
  exact ⟨z, hstrong.mono le_rfl fun _ h => h.1.trans hz.symm, ⟨hzb, hdec ▸ hzr, hdec ▸ hyRep⟩,
    hdec ▸ Nat.mul_le_mul_left _ hyPot, hzm⟩

/-- Tight frontier-bounded demonic single-step specification for `wrapRBidirBody`, backing
`adjustRStateTransition`. Scopes `hout_cov` and `hout_fit_w₂` to the designated `(s, o)` step,
guarding `hpeak_w₁` by `w₁ < w₂ →` and `hout_fit_w₂` by `w₂ < w₁ →`. -/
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

/-- Fixed-parameter `(base, w₁)` deterministic wrapper lifting a Resizable Word RAM
`StateTransitionImpl` (starting at `srcBase = 0`) bidirectionally from width `w₁` to any `w₂`
satisfying `2 ≤ w₂`, `w₁ ≤ C * w₂`, and `Fits w₂ w₁`, achieving tight packed resting and peak
frontiers `base + packedWords S w₁ w₂` over `Basis.exact` for single-word lane arguments and
decoded outputs fitting in `min w₁ w₂` bits.

Its compiled operation body `code` is uniform in `(w₁, w₂, base)`, whereas `initCode` specializes
to compile-time `(base, w₁)` via `loadWordConstCode` (adding `Θ(log base + log w₁)` constant-loading
code size alongside clearing `r_ds * (3 * C)` limbs and packing `k_init` lanes, totaling
`rDetInitPrefixSteps` steps while preserving the strict `base + packedWords S_peak w₁ w₂` peak
frontier without a speculative `.grow`/`.shrink` probe of `base`); fully uniform runtime
initialization is tracked on `#13297`.

Width-fit premises are guarded by their nontrivial regime: `hparams_w₁`, `hfit₀_w₁`, and `hpeak_w₁`
by `w₁ < w₂ →`, and `hw₁_fit`, `hin_fit_w₂`, and `hout_fit_w₂` by `w₂ < w₁ →`. In the growing
regime (`w₁ < w₂`), `hpeak_w₁` quantifies over all valid `(s, o)` at fixed source width `w₁`
(covering fixed-width bounded-capacity instances with `cert.peakSpaceBound s o < 2 ^ w₁`, not
asymptotically unbounded `D.State`). Use `.toStandard` to lift to `Basis.standard`. -/
@[expose] def adjustRStateTransition {isExact : Bool} {C r_ds k_init base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Resizable.StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : w₂ < w₁ → Fits w₂ w₁)
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hfit₀_w₁ : w₁ < w₂ → Fits w₁ (cert.spaceBound s₀))
    (hpeak_w₁ : w₁ < w₂ → ∀ {s} (o), D.valid s o → Fits w₁ (cert.peakSpaceBound s o))
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {s} (o), D.valid s o → ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_fit_w₂ : w₂ < w₁ → ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      cert.argMatch o x.regs → RDemonicExec w₁ (cert.peakSpaceBound s o) P.code x n (· = y) →
      ∀ i ∈ outRegs, Fits w₂ (y.regs i)) :
    Resizable.StateTransitionImpl (adjustRSubroutineCode isExact C base w₁ P inRegs outRegs)
      D w₂ base params s₀ where
  spaceBound s := packedWords (cert.spaceBound s) w₁ w₂
  peakSpaceBound s o := packedWords (cert.peakSpaceBound s o) w₁ w₂
  initTime := rDetStepFactor C w₁ w₂ (rMaxConstBits P.initCode) * cert.initTime +
    rDetInitOverhead r_ds C k_init base w₁ w₂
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
    exact ⟨hlo, hhi, hd.base_eq⟩
  rep_supported hreg hfr hmem hb' hr := by
    obtain ⟨hd, hlow, hsz, hmem'⟩ := rDecode_congr_of_input (by omega) hr.2.1 hreg hmem
    exact ⟨hb', hd ▸ rMultiRel_congr_mem (by omega) hr.2.1 hb' hlow hsz hfr hmem', hd ▸ hr.2.2⟩
  potential_supported hreg _ hmem hr := by
    exact congrArg (fun d => rDetStepFactor C w₁ w₂ (rMaxConstBits P.code) * cert.potential d)
      (rDecode_congr_of_input (by omega) hr.2.1 hreg hmem).1
  arguments_fit o hv q hq := by
    dsimp only [adjustRSubroutineCode, rLaneInput, rLaneEncode] at hq ⊢
    split_ifs at hq ⊢ with hlt
    exact laneEncode_fit (fun i hi => (le_or_gt w₁ w₂).elim
      (fun h => (cert.arguments_fit o hv i hi).mono h) fun h => hin_fit_w₂ h o hv i hi) hq
  encode_matches o regs := by
    dsimp only [adjustRSubroutineCode]
    convert laneEncode_matches cert.encode_matches o (regs ∘ Fin.castAdd 3) using 1
    funext q
    simp [rLaneInput, rLaneEncode, q.isLt]
  init_exec := rDetInit_exec cert hw₂ hC hw₁_fit hparams_w₁ hfit₀_w₁
  step_exec o hr hv harg hfit := rDetStep_exec cert inRegs outRegs hw₂ hC hin_cov hin_only
    o (hout_cov o) (fun h {_ _ _} hr' => hout_fit_w₂ h o hr' hv) hr hv harg
    (fun hlt => hpeak_w₁ hlt o hv) hfit

end Cslib.DataStructure.WordRAM.Resizable.WordSize

end
