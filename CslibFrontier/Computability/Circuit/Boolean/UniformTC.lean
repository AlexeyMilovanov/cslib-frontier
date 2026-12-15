/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC
public import CslibFrontier.Foundations.Data.BitString.Parity

import CslibFrontier.Computability.Circuit.Boolean.DLOGTIMEUniformNC.Basic
import CslibFrontier.Computability.Circuit.Boolean.DLOGTIMEUniformNC.LogSpaceCert
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Tactic.LogSpace

/-!
# `L`-uniform `AC`, `AC[q]`, and `TC` hierarchies and `L`-uniform `TCⁱ ⊆ NCⁱ⁺¹`

Builds on `LogspaceUniformNC`, `LogspaceUniformAC`, `LogspaceUniformTC`, and `LogspaceUniformACMod`
(`UniformDepth.lean`) and `LogspaceUniformNCAll` (`UniformNC.lean`), proving the uniform basis
embeddings, depth reductions, hierarchy equalities, and strict constant-depth separations:

* `LogspaceUniformTC i ⊆ LogspaceUniformNC (i + 1)` and
  `LogspaceUniformACMod q i ⊆ LogspaceUniformNC (i + 1)` via the shared power-of-2 compiler
  (`DLOGTIMEUniformNC.Compiler`) and its deterministic logspace certificate
  (`DLOGTIMEUniformNC.LogSpaceCert`);
* `LogspaceUniformNC i ⊆ LogspaceUniformAC i ⊆ LogspaceUniformTC i` and
  `LogspaceUniformAC i ⊆ LogspaceUniformACMod q i` via logspace gate-list remapping
  (`ComputableInLogSpace.mapWithInput`);
* `LogspaceUniformTC 0 ⊆ LogspaceUniformNC 1 ⊆ L`, `LogspaceUniformTCAll = LogspaceUniformNCAll`,
  `LogspaceUniformACModAll q = LogspaceUniformNCAll`, `LogspaceUniformAC 0 ⊊ LogspaceUniformTC 0`,
  and `LogspaceUniformAC 0 ⊊ LogspaceUniformACMod 2 0`.

## Main definitions

* `Cslib.Circuits.Boolean.LogspaceUniformTCAll`: the union `⋃ i, LogspaceUniformTC i`.
* `Cslib.Circuits.Boolean.LogspaceUniformACModAll`: the union `⋃ i, LogspaceUniformACMod q i`.

## Main results

* `Cslib.Circuits.Boolean.LogspaceUniformNC_subset_LogspaceUniformAC`,
  `Cslib.Circuits.Boolean.LogspaceUniformAC_subset_LogspaceUniformTC`,
  `Cslib.Circuits.Boolean.LogspaceUniformAC_subset_LogspaceUniformACMod`: uniform basis embeddings.
* `Cslib.Circuits.Boolean.LogspaceUniformTC_subset_LogspaceUniformNC_succ`,
  `Cslib.Circuits.Boolean.LogspaceUniformTC_zero_subset_LogspaceUniformNC_one`,
  `Cslib.Circuits.Boolean.LogspaceUniformTC_zero_subset_L`,
  `Cslib.Circuits.Boolean.LogspaceUniformACMod_subset_LogspaceUniformNC_succ`: uniform depth
  reductions and `TC⁰ ⊆ L`.
* `Cslib.Circuits.Boolean.LogspaceUniformTCAll_eq_LogspaceUniformNCAll`,
  `Cslib.Circuits.Boolean.LogspaceUniformACModAll_eq_LogspaceUniformNCAll`: hierarchy equalities.
* `Cslib.Circuits.Boolean.majority_mem_LogspaceUniformTC_zero`,
  `Cslib.Circuits.Boolean.parity_mem_LogspaceUniformACMod_two_zero`,
  `Cslib.Circuits.Boolean.LogspaceUniformAC_zero_ssubset_LogspaceUniformTC_zero`,
  `Cslib.Circuits.Boolean.LogspaceUniformAC_zero_ssubset_LogspaceUniformACMod_two_zero`: concrete
  non-vacuity witnesses and strict constant-depth separations.

## References

* [H. Vollmer, *Introduction to Circuit Complexity*, Chapter 4][Vollmer1999]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 6.7][AroraBarak09]
* [A. K. Chandra, L. Stockmeyer, U. Vishkin, *Constant depth reducibility*]
  [ChandraStockmeyerVishkin1984]
* [A. Borodin, *On Relating Time and Space to Size and Depth*][Borodin1977]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Complexity _root_.Turing.MultiTapeTM

namespace UniformTC

/-! ### Logspace operation remapping on circuit families -/

/-- Map the operations of a logspace-uniform circuit family along a signature homomorphism `φ`
whose operation map is computable in logarithmic space. -/
private theorem computableInLogSpace_mapOpFamily {σ₁ σ₂ : Signature} (φ : σ₁.Hom σ₂)
    {encOp₁ : σ₁.Op ↪ List Bool} {encOp₂ : σ₂.Op ↪ List Bool}
    (hop : ComputableInLogSpace (fun op => φ op) encOp₁ encOp₂)
    {C : ∀ n, Circuit σ₁ n 1}
    (hgen : ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit σ₁ n 1))
      encUnary (Circuit.encCircuit encOp₁ 1)) :
    ComputableInLogSpace (fun n => (⟨n, (C n).mapOp φ⟩ : Σ n, Circuit σ₂ n 1))
      encUnary (Circuit.encCircuit encOp₂ 1) := by
  have hunpack : ComputableInLogSpace (fun n => (n, (C n).code)) encUnary
      (encProd encUnary (encProd (encList (Circuit.encGate encOp₁)) (encList encNat))) :=
    hgen.congr fun _ => rfl
  -- `mapWithInput` lets `fun_prop` apply this operation map to each gate, keeping the wires.
  have hgs := hunpack.snd'.fst'
  have hout := hunpack.snd'.snd'
  have hpair : ComputableInLogSpace
      (fun n => (n, ((C n).code.1.map fun g => (φ g.1, g.2), (C n).code.2)))
      encUnary
      (encProd encUnary (encProd (encList (Circuit.encGate encOp₂)) (encList encNat))) := by
    fun_prop
  refine hpair.congr fun n => ?_
  change encProd encUnary (Circuit.encCode encOp₂) (n, ((C n).mapOp φ).code) = _
  rw [Circuit.code_mapOp]

private def mapUnbToExt (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k % 2 = 1 then 3 * ((k - 1) / 2) + 1 else 3 * ((k - 1) / 2) + 2

private theorem mapUnbToExt_logSpace :
    ComputableInLogSpace mapUnbToExt encUnary encUnary := by
  have hbranch : ComputableInLogSpace
      (fun k : ℕ =>
        if decide (k = 0) then 0
        else if decide (k % 2 = 1) then 3 * ((k - 1) / 2) + 1
        else 3 * ((k - 1) / 2) + 2)
      encUnary encUnary := by
    refine ComputableInLogSpace.ite (by logspace) (by logspace) ?_
    exact ComputableInLogSpace.ite (by logspace) (by logspace) (by logspace)
  refine hbranch.congr_fun fun k => ?_
  dsimp only [mapUnbToExt]
  split_ifs <;> simp_all

private theorem computableInLogSpace_toExtFamily
    {C : ∀ n, Circuit Unbounded.signature n 1}
    (hgen : ComputableInLogSpace
      (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.signature n 1))
      encUnary (Unbounded.encCircuit 1)) :
    ComputableInLogSpace
      (fun n => (⟨n, (C n).mapOp Unbounded.toExt⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1) := by
  refine computableInLogSpace_mapOpFamily Unbounded.toExt ?_ hgen
  have hnum : ComputableInLogSpace Unbounded.Op.toNat Unbounded.encOp encUnary :=
    .of_eq fun _ => rfl
  refine (mapUnbToExt_logSpace.comp' hnum).congr fun op => ?_
  change encUnary (Unbounded.ExtOp.ac op).toNat = encUnary (mapUnbToExt op.toNat)
  apply congrArg encUnary
  cases op <;> dsimp only [Unbounded.Op.toNat, Unbounded.ExtOp.toNat, mapUnbToExt] <;>
    split_ifs <;> omega

end UniformTC

/-! ### Union classes `LogspaceUniformTCAll` and `LogspaceUniformACModAll` -/

/-- **`L`-uniform `TC`**: the union `⋃ i, LogspaceUniformTC i`. -/
@[expose] def LogspaceUniformTCAll : Set (Language Bool) :=
  ⋃ i : ℕ, LogspaceUniformTC i

/-- **`L`-uniform `AC[q]`**: the union `⋃ i, LogspaceUniformACMod q i`. -/
@[expose] def LogspaceUniformACModAll (q : ℕ) : Set (Language Bool) :=
  ⋃ i : ℕ, LogspaceUniformACMod q i

/-- Membership characterization for `LogspaceUniformTCAll`. -/
theorem mem_LogspaceUniformTCAll {L : Language Bool} :
    L ∈ LogspaceUniformTCAll ↔ ∃ i, L ∈ LogspaceUniformTC i :=
  Set.mem_iUnion

/-- Membership characterization for `LogspaceUniformACModAll`. -/
theorem mem_LogspaceUniformACModAll {q : ℕ} {L : Language Bool} :
    L ∈ LogspaceUniformACModAll q ↔ ∃ i, L ∈ LogspaceUniformACMod q i :=
  Set.mem_iUnion

/-! ### Main uniform hierarchy inclusions, equalities, and separations -/

/-! #### Uniform basis embeddings -/

/-- **`L`-uniform `NCⁱ ⊆ ACⁱ`**: every `L`-uniform fan-in-2 De Morgan circuit family embeds
uniformly into the unbounded fan-in basis at the same depth. -/
theorem LogspaceUniformNC_subset_LogspaceUniformAC (i : ℕ) :
    LogspaceUniformNC i ⊆ LogspaceUniformAC i := by
  rintro L ⟨C, hgen, c, hC⟩
  have hgen' := UniformTC.computableInLogSpace_mapOpFamily Unbounded.deMorganToUnbounded
    (encOp₂ := Unbounded.encOp) (.of_finite _) hgen
  refine ⟨fun n => (C n).mapOp Unbounded.deMorganToUnbounded, hgen', c, fun n => ⟨?_, ?_⟩⟩
  · intro x
    rw [Circuit.eval_mapOp (I := interpretation)]
    exact (hC n).1 x
  · rw [Circuit.depth_mapOp]
    exact (hC n).2

/-- **`L`-uniform `ACⁱ ⊆ TCⁱ`**: every `L`-uniform unbounded-fan-in circuit family embeds uniformly
into the majority-extended basis at the same depth. -/
theorem LogspaceUniformAC_subset_LogspaceUniformTC (i : ℕ) :
    LogspaceUniformAC i ⊆ LogspaceUniformTC i := by
  rintro L ⟨C, hgen, c, hC⟩
  refine ⟨fun n => (C n).mapOp Unbounded.toExt,
    UniformTC.computableInLogSpace_toExtFamily hgen, c, fun n => ⟨?_, ?_⟩⟩
  · intro x
    rw [Circuit.eval_mapOp (I := Unbounded.interpretation)]
    exact (hC n).1 x
  · rw [Circuit.depth_mapOp]
    exact (hC n).2

/-- **`L`-uniform `ACⁱ ⊆ ACⁱ[q]`**: every `L`-uniform unbounded-fan-in circuit family embeds
uniformly into the `MOD_q`-extended basis at the same depth. -/
theorem LogspaceUniformAC_subset_LogspaceUniformACMod (q i : ℕ) :
    LogspaceUniformAC i ⊆ LogspaceUniformACMod q i := by
  rintro L ⟨C, hgen, c, hC⟩
  refine ⟨fun n => (C n).mapOp Unbounded.toExt,
    UniformTC.computableInLogSpace_toExtFamily hgen, c, fun n => ⟨?_, ?_⟩⟩
  · intro x
    rw [Circuit.eval_mapOp (I := Unbounded.interpretation)]
    exact (hC n).1 x
  · rw [Circuit.depth_mapOp]
    exact (hC n).2

/-! #### Main uniform depth reductions: `TCⁱ ⊆ NCⁱ⁺¹` and `ACⁱ[q] ⊆ NCⁱ⁺¹` -/

/-- **`L`-uniform `TCⁱ ⊆ NCⁱ⁺¹`** [Vollmer1999, Chapter 4]
[ChandraStockmeyerVishkin1984]: every `L`-uniform majority circuit family of depth `O((log n)^i)`
compiles in deterministic logarithmic space into an equivalent fan-in-2 De Morgan circuit family
of depth `O((log n)^{i+1})`. -/
theorem LogspaceUniformTC_subset_LogspaceUniformNC_succ (i : ℕ) :
    LogspaceUniformTC i ⊆ LogspaceUniformNC (i + 1) :=
  DLOGTIMEUniformNC.LogspaceUniformDepthClass_ext_subset_LogspaceUniformNC_succ .maj i

/-- **`L`-uniform `TC⁰ ⊆ NC¹`**. -/
theorem LogspaceUniformTC_zero_subset_LogspaceUniformNC_one :
    LogspaceUniformTC 0 ⊆ LogspaceUniformNC 1 :=
  LogspaceUniformTC_subset_LogspaceUniformNC_succ 0

/-- **`L`-uniform `TC⁰ ⊆ L`**: every `L`-uniform constant-depth majority circuit family is decided
in deterministic logarithmic space (via `LogspaceUniformTC 0 ⊆ LogspaceUniformNC 1` and Borodin's
simulation `LogspaceUniformNC_one_subset_L`). -/
theorem LogspaceUniformTC_zero_subset_L : LogspaceUniformTC 0 ⊆ L encBits :=
  LogspaceUniformTC_zero_subset_LogspaceUniformNC_one.trans LogspaceUniformNC_one_subset_L

/-- **`L`-uniform `ACⁱ[q] ⊆ NCⁱ⁺¹`**: every `L`-uniform `MOD_q` circuit family of depth
`O((log n)^i)` compiles in deterministic logarithmic space into an equivalent fan-in-2 De Morgan
circuit family of depth `O((log n)^{i+1})`. (Moduli `q = 0, 1` are degenerate under `modGate q`;
the non-degenerate regime is `q ≥ 2`.) -/
theorem LogspaceUniformACMod_subset_LogspaceUniformNC_succ (q i : ℕ) :
    LogspaceUniformACMod q i ⊆ LogspaceUniformNC (i + 1) :=
  DLOGTIMEUniformNC.LogspaceUniformDepthClass_ext_subset_LogspaceUniformNC_succ (.mod q) i

/-! #### Hierarchy equalities -/

/-- **`L`-uniform `TC = NC`**: the `L`-uniform `TC` and `NC` hierarchies have the same union. -/
theorem LogspaceUniformTCAll_eq_LogspaceUniformNCAll :
    LogspaceUniformTCAll = LogspaceUniformNCAll := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun i => ?_
    exact (LogspaceUniformTC_subset_LogspaceUniformNC_succ i).trans
      (Set.subset_iUnion LogspaceUniformNC (i + 1))
  · refine Set.iUnion_subset fun i => ?_
    exact ((LogspaceUniformNC_subset_LogspaceUniformAC i).trans
      (LogspaceUniformAC_subset_LogspaceUniformTC i)).trans
      (Set.subset_iUnion LogspaceUniformTC i)

/-- **`L`-uniform `AC[q] = NC`**: for every modulus `q`, the `L`-uniform `AC[q]` and `NC`
hierarchies have the same union. -/
theorem LogspaceUniformACModAll_eq_LogspaceUniformNCAll (q : ℕ) :
    LogspaceUniformACModAll q = LogspaceUniformNCAll := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun i => ?_
    exact (LogspaceUniformACMod_subset_LogspaceUniformNC_succ q i).trans
      (Set.subset_iUnion LogspaceUniformNC (i + 1))
  · refine Set.iUnion_subset fun i => ?_
    exact ((LogspaceUniformNC_subset_LogspaceUniformAC i).trans
      (LogspaceUniformAC_subset_LogspaceUniformACMod q i)).trans
      (Set.subset_iUnion (LogspaceUniformACMod q) i)

/-! #### Concrete non-vacuity witnesses and strict constant-depth uniform separations -/

/-- **Majority lies in `L`-uniform `TC⁰`**: derived from `majority_mem_DLOGTIMEUniformTC0` via
`DLOGTIMEUniformTC_subset_LogspaceUniformTC`. -/
theorem majority_mem_LogspaceUniformTC_zero : Language.ofSlices majority ∈ LogspaceUniformTC 0 :=
  DLOGTIMEUniformTC_subset_LogspaceUniformTC 0
    (DLOGTIMEUniformTC_zero.symm ▸ majority_mem_DLOGTIMEUniformTC0)

/-- **Parity lies in `L`-uniform `AC⁰[2]`**: derived from `parity_mem_DLOGTIMEUniformACMod_two_zero`
via `DLOGTIMEUniformACMod_subset_LogspaceUniformACMod`. -/
theorem parity_mem_LogspaceUniformACMod_two_zero :
    Language.ofSlices parity ∈ LogspaceUniformACMod 2 0 :=
  DLOGTIMEUniformACMod_subset_LogspaceUniformACMod 2 0 parity_mem_DLOGTIMEUniformACMod_two_zero

/-- **`L`-uniform `AC⁰ ⊊ TC⁰`**: majority witnesses the strict separation of uniform `AC⁰`
from uniform `TC⁰` (via `majority_mem_LogspaceUniformTC_zero` and Furst–Saxe–Sipser / Håstad's
`majority_notMem_AC0`). -/
theorem LogspaceUniformAC_zero_ssubset_LogspaceUniformTC_zero :
    LogspaceUniformAC 0 ⊂ LogspaceUniformTC 0 :=
  (Set.ssubset_iff_of_subset (LogspaceUniformAC_subset_LogspaceUniformTC 0)).2
    ⟨Language.ofSlices majority, majority_mem_LogspaceUniformTC_zero,
      fun h => majority_notMem_AC0 (AC_zero ▸ LogspaceUniformDepthClass.subset_depthClass h)⟩

/-- **`L`-uniform `AC⁰ ⊊ AC⁰[2]`**: parity witnesses the strict separation of uniform `AC⁰`
from uniform `AC⁰[2]` (via `parity_mem_LogspaceUniformACMod_two_zero` and Håstad's
`parity_notMem_AC0`). -/
theorem LogspaceUniformAC_zero_ssubset_LogspaceUniformACMod_two_zero :
    LogspaceUniformAC 0 ⊂ LogspaceUniformACMod 2 0 :=
  (Set.ssubset_iff_of_subset (LogspaceUniformAC_subset_LogspaceUniformACMod 2 0)).2
    ⟨Language.ofSlices parity, parity_mem_LogspaceUniformACMod_two_zero,
      fun h => parity_notMem_AC0 (AC_zero ▸ LogspaceUniformDepthClass.subset_depthClass h)⟩

end Cslib.Circuits.Boolean
