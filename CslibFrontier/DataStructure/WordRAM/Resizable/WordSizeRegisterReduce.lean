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

As in `Resizable.WordSize`, the compiled operation body `code` of
`adjustAndReduceRStateTransitionBaseZero` is uniform in `(w₁, w₂, base)`, whereas `initCode`
specializes to fixed compile-time `(0, w₁)` via `loadWordConstCode` (adding `Θ(log w₁)`
constant-loading code size alongside clearing `r_ds * (3 * C)` limbs and packing `k_init` lanes,
totaling `rDetInitPrefixSteps`), and width-fit hypotheses are regime-guarded (`hparams_w₁`,
`hfit₀_w₁`, `hpeak_w₁` by `w₁ < w₂ →`; `hw₁_fit`, `hin_fit_w₂`, `hout_fit_w₂` by `w₂ < w₁ →`, with
`hpeak_w₁` quantifying over all valid `(s, o)` at fixed source width `w₁` in the growing regime).
Both fully uniform runtime initialization and general-`base` composition (awaiting
`compileRCode_execAbove`) are tracked on `#13297`.

## Main definitions

* `Cslib.DataStructure.WordRAM.Resizable.WordSize.adjustAndReduceRStateTransitionBaseZero`:
  base-zero composition of `adjustRStateTransition` with
  `Resizable.RegisterReduce.reduceResizableStateTransitionBaseZero`.
-/

public section

namespace Cslib.DataStructure.WordRAM.Resizable.WordSize

open Cslib.WordRAM Cslib.WordRAM.WordSize Cslib.WordRAM.Resizable
open Cslib.WordRAM.RegisterReduce (exactAdditiveSimExact arity_le_two_exact)
open Cslib.DataStructure Cslib.DataStructure.WordRAM.WordSize
open Cslib.DataStructure.WordRAM.Resizable

universe u v z

/-- Compose `adjustRStateTransition` at `base = 0` with
`Resizable.RegisterReduce.reduceResizableStateTransitionBaseZero` (`2 ≤ w₂`, `w₁ ≤ C * w₂`,
`Fits w₂ w₁`), yielding `resPhysRegs k_init inRegs.length outRegs.length` physical registers (one
persistent register `resBase`) with resting and peak frontiers shifted by `+ (rBidirRegs r_ds C +
1)` and zero caller-supplied `RDemonicExecAbove` obligations.

Its compiled operation body is uniform in `(w₁, w₂)`, while `initCode` specializes to compile-time
`(0, w₁)` via `loadWordConstCode` (`Θ(log w₁)` constant-loading code size alongside limb clearing
and parameter packing, totaling `rDetInitPrefixSteps`). Width-fit bounds are guarded by their
nontrivial regime (`hparams_w₁`, `hfit₀_w₁`, `hpeak_w₁` by `w₁ < w₂ →`, with `hpeak_w₁` quantifying
over all valid `(s, o)` at fixed width `w₁`; `hw₁_fit`, `hin_fit_w₂`, `hout_fit_w₂` by `w₂ < w₁ →`).
Both uniform runtime initialization and general-`base` lifting via `compileRCode_execAbove` are
tracked on `#13297`. -/
abbrev adjustAndReduceRStateTransitionBaseZero {isExact : Bool} {C r_ds k_init w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Resizable.StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hin_nd : inRegs.Nodup)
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
      ∀ i ∈ outRegs, Fits w₂ (y.regs i)) :=
  Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.reduceResizableStateTransitionBaseZero
    exactAdditiveSimExact arity_le_two_exact
    (adjustRStateTransition (base := 0) cert inRegs outRegs hw₂ hC hw₁_fit
      hparams_w₁ hfit₀_w₁ hpeak_w₁ hin_cov hin_only hin_fit_w₂ hout_cov hout_fit_w₂)
    (inRegs.map (rLane r_ds C)) (outRegs.map (rLane r_ds C))
    (hin_nd.map (rLaneEmb r_ds C).injective)
    (fun o rv hrv => laneArgMatch_of_inRegs cert.encode_matches hin_cov o (rv ∘ Fin.castAdd 3)
      fun i hi => (hrv (rLane r_ds C i) (List.mem_map_of_mem hi)).trans (by
        simp [adjustRStateTransition, rLaneEncode, rLane, laneEncode]))
    (fun _ hv => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
      simpa [adjustRSubroutineCode, rLaneInput, rLane, laneInput] using hin_only i hi)
    (fun o r₁ r₂ h => congrArg (cert.decode o) (funext fun i => by
      split_ifs with hi
      · exact h (rLane r_ds C i) (List.mem_map_of_mem hi)
      · rfl))

end Cslib.DataStructure.WordRAM.Resizable.WordSize

end
