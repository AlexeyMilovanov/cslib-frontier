/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.Resizable.WordSize
public import CslibFrontier.DataStructure.WordRAM.Resizable.RegisterReduce

/-!
# Register-Count Reduction Composition for Resizable Word-Size-Adjusted Data Structures

Thin companion module composing `CslibFrontier.DataStructure.WordRAM.Resizable.WordSize` with
`CslibFrontier.DataStructure.WordRAM.Resizable.RegisterReduce` at `base = 0` without pulling
`Resizable.RegisterReduce`'s transitive public imports into deterministic callers of
`Resizable.WordSize`.

Both `initCode` and `code` of `adjustAndReduceRStateTransitionBaseZero` are uniform in `(w₁, w₂)`:
it wraps `adjustRStateTransitionBaseZero` (reading `w₁` from the trailing runtime initialization
parameter `Fin.snoc params w₁` and writing `base = 0` in `1` step via `const`, so
`1 ≤ cert.spaceBound s₀` is not required, and `Fits w₂ w₁` is implicit for non-vacuity of
`init_exec` and `rep`). For register-only 2-register width rules `initRule`,
`adjustAndReduceRStateTransitionBaseZeroWithWidthRule` eliminates the trailing `w₁` parameter back
to `k_init` (yielding `resPhysRegs k_init inRegs.length outRegs.length` physical registers), sharing
the `rLane` adapter helper `reduceRLaneBaseZero`. Width-fit hypotheses are regime-guarded
(`hparams_w₁`, `hfit₀_w₁`, `hpeak_w₁` by `w₁ < w₂ →`, with `hpeak_w₁` quantifying over all
represented states `cert.rep s x` and valid operations `D.valid s o` at fixed source width `w₁`;
`hin_fit_w₂`, `hout_fit_w₂` by `w₂ < w₁ →`). General-`base` composition (awaiting
`compileRCode_execAbove`) is tracked on `#13297`.

## Main definitions

* `Cslib.DataStructure.WordRAM.Resizable.WordSize.reduceRLaneBaseZero`: general base-zero
  register-count reduction adapter for any `rLane`-bridged certificate over `rBidirRegs r_ds C`.
* `Cslib.DataStructure.WordRAM.Resizable.WordSize.adjustAndReduceRStateTransitionBaseZero`:
  base-zero composition of `adjustRStateTransitionBaseZero` with
  `Resizable.RegisterReduce.reduceResizableStateTransitionBaseZero`, paired with
  `adjustAndReduceRStateTransitionBaseZeroWithWidthRule` (eliminating the trailing `w₁` parameter
  back to `k_init`).

## Main results

* `Cslib.DataStructure.WordRAM.Resizable.WordSize.rLane_input_cov`, `rLane_argMatch`,
  `rLane_input_only`, `rLane_decode_congr`: shared `rLane` calling-convention adapter lemmas reused
  by `Resizable.WordSizeRand`.
-/

public section

namespace Cslib.DataStructure.WordRAM.Resizable.WordSize

open Cslib.WordRAM Cslib.WordRAM.WordSize Cslib.WordRAM.Resizable
open Cslib.WordRAM.RegisterReduce (exactAdditiveSimExact arity_le_two_exact)
open Cslib.DataStructure Cslib.DataStructure.WordRAM.WordSize
open Cslib.DataStructure.WordRAM.Resizable

universe u v z

/-- Every active `rLaneInput` slot lies in `inRegs.map (rLane r_ds C)` when `inRegs` covers
`input`. -/
theorem rLane_input_cov {C r_ds : ℕ} {input : Fin r_ds → Bool} {inRegs : List (Fin r_ds)}
    (hin_cov : ∀ i, input i = true → i ∈ inRegs) {q : Fin (rBidirRegs r_ds C)}
    (hq : rLaneInput r_ds C input q = true) : q ∈ inRegs.map (rLane r_ds C) := by
  dsimp only [rLaneInput] at hq
  split_ifs at hq with hlt
  dsimp only [laneInput] at hq
  split_ifs at hq with hge
  let i : Fin r_ds := ⟨q.val - multiRegs r_ds (3 * C), by
    dsimp [bidirRegs] at hlt
    omega⟩
  have hqi : rLane r_ds C i = q := Fin.ext (by
    dsimp [rLane, lane, i]
    omega)
  exact hqi ▸ List.mem_map_of_mem (hin_cov i hq)

/-- Derive `argMatch` from `encode_matches` and agreement on a list `inList` covering `qIn`. -/
theorem rLane_argMatch {ι O : Type*} {qIn : ι → Bool} {encode : O → ι → ℕ}
    {argMatch : O → (ι → ℕ) → Prop}
    (henc : ∀ o (regs : ι → ℕ), argMatch o (fun q => if qIn q then encode o q else regs q))
    (inList : List ι) (hcov : ∀ q, qIn q = true → q ∈ inList) (o : O) (rv : ι → ℕ)
    (hrv : ∀ v ∈ inList, rv v = encode o v) : argMatch o rv := by
  convert henc o rv using 1
  funext q
  split_ifs with hq
  · exact hrv q (hcov q hq)
  · rfl

/-- Every slot in `inRegs.map (rLane r_ds C)` is marked active by `rLaneInput`. -/
theorem rLane_input_only {C r_ds : ℕ} {qIn : Fin (rBidirRegs r_ds C) → Bool}
    {input : Fin r_ds → Bool} {inRegs : List (Fin r_ds)} (hQ_in : qIn = rLaneInput r_ds C input)
    (hin_only : ∀ i ∈ inRegs, input i = true) {v : Fin (rBidirRegs r_ds C)}
    (hv : v ∈ inRegs.map (rLane r_ds C)) : qIn v = true := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  simpa [hQ_in, rLaneInput, rLane, laneInput] using hin_only i hi

/-- `laneDecode` lifted along `Fin.castAdd 3` depends only on `outRegs.map (rLane r_ds C)`. -/
theorem rLane_decode_congr {O : Type*} {Result : O → Type*} {C r_ds : ℕ}
    (outRegs : List (Fin r_ds)) (decode : (o : O) → (Fin r_ds → ℕ) → Option (Result o))
    {dec' : (o : O) → (Fin (rBidirRegs r_ds C) → ℕ) → Option (Result o)}
    (hdec : dec' = fun o regs => laneDecode r_ds (3 * C) outRegs decode o (regs ∘ Fin.castAdd 3))
    (o : O) (r₁ r₂ : Fin (rBidirRegs r_ds C) → ℕ)
    (h : ∀ v ∈ outRegs.map (rLane r_ds C), r₁ v = r₂ v) : dec' o r₁ = dec' o r₂ :=
  hdec ▸ congrArg (decode o) (funext fun i => by
    split_ifs with hi
    · exact h (rLane r_ds C i) (List.mem_map_of_mem hi)
    · rfl)

/-- Base-zero register-count reduction for any `rLane`-bridged certificate over `rBidirRegs r_ds C`,
deriving `argMatch` directly from `adj.encode_matches` (shared by
`adjustAndReduceRStateTransitionBaseZero` and
`adjustAndReduceRStateTransitionBaseZeroWithWidthRule`). -/
abbrev reduceRLaneBaseZero {C r_ds k' w₂ : ℕ}
    {Q : SubroutineCode .exact (rBidirRegs r_ds C) k'} {D : StateTransitionSpec.{u, v, z}}
    {params' : Fin k' → ℕ} {s₀ : D.State}
    (adj : Resizable.StateTransitionImpl Q D w₂ 0 params' s₀)
    (input : Fin r_ds → Bool) (decode : (o : D.Op) → (Fin r_ds → ℕ) → Option (D.Result o))
    (inRegs outRegs : List (Fin r_ds)) (hin_nd : inRegs.Nodup)
    (hQ_in : Q.input = rLaneInput r_ds C input)
    (hadj_dec : adj.decode = fun o regs =>
      laneDecode r_ds (3 * C) outRegs decode o (regs ∘ Fin.castAdd 3))
    (hin_cov : ∀ i, input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, input i = true) :=
  Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.reduceResizableStateTransitionBaseZero
    exactAdditiveSimExact arity_le_two_exact adj
    (inRegs.map (rLane r_ds C)) (outRegs.map (rLane r_ds C))
    (hin_nd.map (rLaneEmb r_ds C).injective)
    (rLane_argMatch adj.encode_matches _ fun _ hq => rLane_input_cov hin_cov (hQ_in ▸ hq))
    (fun _ => rLane_input_only hQ_in hin_only)
    (rLane_decode_congr outRegs decode hadj_dec)

/-- Compose `adjustRStateTransitionBaseZero` with
`Resizable.RegisterReduce.reduceResizableStateTransitionBaseZero` (`2 ≤ w₂`, `w₁ ≤ C * w₂`),
yielding `resPhysRegs (k_init + 1) inRegs.length outRegs.length` physical registers (one persistent
register `resBase`) with resting and peak frontiers shifted by `+ (rBidirRegs r_ds C + 1)` and zero
caller-supplied `RDemonicExecAbove` obligations.

Both `initCode` and `code` are uniform in `(w₁, w₂)`, reading `w₁` from the trailing runtime
initialization parameter (`Fin.snoc params w₁`) and writing `base = 0` via `const` (requiring no
`1 ≤ cert.spaceBound s₀` guard; `Fits w₂ w₁` is implicit for non-vacuity of `init_exec` and `rep`).
Use `adjustAndReduceRStateTransitionBaseZeroWithWidthRule` to bind `w₁` via a register-only width
rule. Width-fit bounds are guarded by their nontrivial regime (`hparams_w₁`, `hfit₀_w₁`, `hpeak_w₁`
by `w₁ < w₂ →`, with `hpeak_w₁` quantifying over all represented states `cert.rep s x` and valid
operations `D.valid s o` at fixed width `w₁`; `hin_fit_w₂`, `hout_fit_w₂` by `w₂ < w₁ →`).
General-`base` lifting via `compileRCode_execAbove` is tracked on `#13297`. -/
abbrev adjustAndReduceRStateTransitionBaseZero {isExact : Bool} {C r_ds k_init w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Resizable.StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hin_nd : inRegs.Nodup)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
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
      ∀ i ∈ outRegs, Fits w₂ (y.regs i)) :=
  reduceRLaneBaseZero
    (adjustRStateTransitionBaseZero cert inRegs outRegs hw₂ hC
      hparams_w₁ hfit₀_w₁ hpeak_w₁ hin_cov hin_only hin_fit_w₂ hout_cov hout_fit_w₂)
    P.input cert.decode inRegs outRegs hin_nd rfl rfl hin_cov hin_only

/-- Width-rule counterpart of `adjustAndReduceRStateTransitionBaseZero`: binds `w₁` via a
register-only 2-register initializer rule `initRule` (using `rBaseReg r_ds C` as scratch) before
register-count reduction, keeping `k_init` initialization parameters and
`resPhysRegs k_init inRegs.length outRegs.length` physical registers (uniform in `w₂` relative to
`initRule`, with no `1 ≤ cert.spaceBound s₀` guard; `Fits w₂ w₁` follows directly from `hinit`
evaluated on the zero `Data 2` via `ExecWithin.bounded`). -/
abbrev adjustAndReduceRStateTransitionBaseZeroWithWidthRule
    {isExact : Bool} {C r_ds k_init w₁ w₂ T_init : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Resizable.StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds)) (initRule : Code .exact 2) (hin_nd : inRegs.Nodup)
    (hreg : IsRegOnlyCode initRule) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hinit : ∀ x : Data 2, x.Bounded w₂ → ∃ y, ExecWithin w₂ initRule x y T_init ∧ y.regs 0 = w₁)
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
      ∀ i ∈ outRegs, Fits w₂ (y.regs i)) :=
  reduceRLaneBaseZero
    ((adjustRStateTransitionBaseZero cert inRegs outRegs hw₂ hC
      hparams_w₁ hfit₀_w₁ hpeak_w₁ hin_cov hin_only hin_fit_w₂ hout_cov
      hout_fit_w₂).bindLastInitParam
      (rBaseReg r_ds C) initRule hreg (rUniformInitParams_ne_rBaseReg C P.initParams) hinit)
    P.input cert.decode inRegs outRegs hin_nd rfl rfl hin_cov hin_only

end Cslib.DataStructure.WordRAM.Resizable.WordSize

end
