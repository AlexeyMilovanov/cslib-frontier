/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Randomized.ObliviousSequence
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.RegisterReduce
import CslibFrontier.Computability.WordRAM.AddressSpace.RegisterReduceDist
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.SuppCases

/-!
# Randomized 2-register reduction for three-address-space data structures

This module extends `CslibFrontier.DataStructure.WordRAM.AddressSpace.RegisterReduce` to randomized
three-address-space certificates using `compileWithClear_execDist`. It reduces both seed-coupled
`Randomized.StateTransitionImpl` and `Randomized.ObliviousSequenceImpl` certificates from `r` CPU
registers to `2`, uniformly over `resizeMode : ResizeMode`, together with `.full` variants that
prepend `growZeroPrefix` to restore the source `initFrontier`.

All four certificate reductions apply for every `r : ℕ` (including `r = 0`) and every
`initFrontier : ℕ` whenever `B` simulates `exactAdditive`, every operation of `B` has arity at most
`2`, and `w ≤ stateWidth`. They preserve `Seed`, `seedLaw`, `seedSlack`, `singleState` (for
`Randomized.StateTransitionImpl`), `Latent` and `S.Contract` (for
`Randomized.ObliviousSequenceImpl`), and all `.input`/`.output` fields verbatim. Expected-time
bounds are stated in `ℝ≥0∞`, so `⊤` step or initialization times are handled without extra
finiteness hypotheses.

## Main definitions

* `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceRandStateTransition`,
  `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceRandStateTransitionGrow`:
  `r`-to-`2` reductions for `Randomized.StateTransitionImpl`, parameterized by `resizeMode` and
  with entry prefix growth for `.full`.
* `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceObliviousSequence`,
  `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceObliviousSequenceGrow`:
  `r`-to-`2` reductions for `Randomized.ObliviousSequenceImpl`, parameterized by `resizeMode` and
  with entry prefix growth for `.full`.
-/

public section

open scoped ENNReal

namespace Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce

open Cslib.WordRAM Cslib.WordRAM.AddressSpace
open Cslib.WordRAM.AddressSpace.RegisterReduce
open Cslib.WordRAM.RegisterReduce (exactAdditive)
open Cslib.DataStructure (StateTransitionSpec ObliviousSequenceSpec)
open Cslib.DataStructure.SeedCoupled (CoupledState LatentState StepOutcome SeqOutcome)
open Cslib.DataStructure.WordRAM.AddressSpace.Randomized
  (CodeExecStore ObliviousPeakFits latentStatePort)
open Cslib.Probability.PMF
  (tsum_map_mul tsum_mul_affine map_congr_on_support map_map_eq_self)

universe u v z

/-! ## Store-projected distributional lifting -/

private theorem compileWithClear_call_execStore {resizeMode : ResizeMode} {B : Basis}
    {r w L outWidth outLen : ℕ} (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {c : Code (ThreeAddressSpaceSig (.readWrite resizeMode)) B r}
    {st inp : WordRAM.AddressSpace} {T : ℝ≥0∞}
    {μ : PMF (AddressSpaceStore ThreeAddressSpacePort)}
    (hfit : Fits w (L + r)) (hwid : w ≤ st.width)
    (h : CodeExecStore w c (callStore st inp outWidth outLen)
      (threeAddressSpacePeak L inp.frontier outLen) T μ) :
    CodeExecStore w (compileWithClear .state rfl φ c)
      (callStore (prependBank (fun _ : Fin r => 0) st) inp outWidth outLen)
      (threeAddressSpacePeak (L + r) inp.frontier outLen)
      ((dilation : ℝ≥0∞) * T + clearCost r) (μ.map (prependStore r)) := by
  obtain ⟨μ_data, hd, hmap⟩ := h
  have hd' := compileWithClear_execDist .state rfl φ hArity hfit
    (fun _ => fits_zero w) hwid hd
  rw [emb_init_eq, prependStore_callStore, shiftPeak_threeAddressSpacePeak] at hd'
  refine ⟨μ_data.map (embCleared .state), hd', ?_⟩
  rw [PMF.map_comp, ← hmap, PMF.map_comp]
  rfl

private theorem prependGrow_execStore {B : Basis}
    {r w stateWidth initFrontier outWidth initOutLen : ℕ}
    {initInput : WordRAM.AddressSpace}
    {c : Code (ThreeAddressSpaceSig (.readWrite .full)) B 2}
    {pk : ThreeAddressSpacePort → ℕ} {T : ℝ≥0∞}
    {μ : PMF (AddressSpaceStore ThreeAddressSpacePort)}
    (hfit : Fits w (pk .state))
    (h : CodeExecStore w c
      (callStore (zeroAddressSpace stateWidth (initFrontier + r)) initInput outWidth initOutLen)
      pk T μ) :
    CodeExecStore w (.seq (growZeroPrefix .state rfl r) c)
      (callStore (zeroAddressSpace stateWidth initFrontier) initInput outWidth initOutLen)
      pk ((growZeroCost r : ℝ≥0∞) + T) μ := by
  obtain ⟨μ_data, hd, hmap⟩ := h
  have hfr := hd.frontier_le
  have hfr_s : initFrontier + r ≤ pk .state := hfr .state
  have hgrow := CodeExecDist.of_codeExecPeak (B := B)
    ((growZeroPrefix_callStore_execPeak (r := r) (w := w) (stateWidth := stateWidth)
      (initFrontier := initFrontier) (outWidth := outWidth) (initOutLen := initOutLen)
      initInput (by fits)).mono (fun _ _ ⟨hu, hp⟩ => ⟨hu, fun p => (hp p).trans (hfr p)⟩) le_rfl)
  exact ⟨μ_data, hgrow.seq_pure hd, hmap⟩

/-! ## Randomized `StateTransitionImpl` reduction -/

private theorem reduceRand_step_exec {resizeMode : ResizeMode} {B : Basis} {r w stateWidth : ℕ}
    {P : DSCode resizeMode B r} {D : StateTransitionSpec.{u, v, z}} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hwid : w ≤ stateWidth) (C : Randomized.StateTransitionImpl P D w stateWidth s₀)
    (o : D.Op) (ν' : PMF (CoupledState C.Seed D.State WordRAM.AddressSpace))
    (hsingle' : C.singleState → ∃ s, ∀ t ∈ ν'.support, t.state = s)
    (hseed' : ∀ s, (∀ t ∈ ν'.support, t.state = s) →
      ∀ θ, (ν'.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw s θ)
    (hsupp' : ∀ t ∈ ν'.support,
      D.valid t.state o ∧ (HasZeroPrefix r t.data ∧ C.rep t.seed t.state (dropBank r t.data)) ∧
        Fits w (C.peakSpaceBound t.state o + r)) :
    ∃ (μ' : CoupledState C.Seed D.State WordRAM.AddressSpace →
        PMF (CoupledState C.Seed D.State (AddressSpaceStore ThreeAddressSpacePort)))
      (T' : CoupledState C.Seed D.State WordRAM.AddressSpace → ℝ≥0∞),
      (∀ t ∈ ν'.support,
        CodeExecStore w (reduceDSCode φ P).opCode
          (callStore t.data (C.encodeOp o) C.outWidth (C.outLen o))
          (threeAddressSpacePeak (C.peakSpaceBound t.state o + r) (C.encodeOp o).frontier
            (C.outLen o))
          (T' t) ((μ' t).map CoupledState.data) ∧
        ∀ q ∈ (μ' t).support, ∃ a : D.Result o,
          D.step t.state o q.state a ∧
          C.decodeOp o (q.data .output) = some a ∧
          HasZeroPrefix r (q.data .state) ∧ C.rep q.seed q.state (dropBank r (q.data .state))) ∧
      (∀ s', (∀ q ∈ (ν'.bind μ').support, q.state = s') →
        ∀ θ', ((ν'.bind μ').map CoupledState.seed) θ' ≤ C.seedSlack * C.seedLaw s' θ') ∧
      (C.singleState → ∃ s', ∀ q ∈ (ν'.bind μ').support, q.state = s') ∧
      (∑' t, ν' t * (T' t + ∑' q, μ' t q *
          ((dilation * C.potential q.seed (dropBank r (q.data .state)) : ℕ) : ℝ≥0∞))) ≤
        ∑' t, ν' t * (((dilation * C.charge t.state o + clearCost r : ℕ) : ℝ≥0∞) +
          ((dilation * C.potential t.seed (dropBank r t.data) : ℕ) : ℝ≥0∞)) := by
  let dropC (t : CoupledState C.Seed D.State WordRAM.AddressSpace) :
      CoupledState C.Seed D.State WordRAM.AddressSpace :=
    ⟨t.seed, t.state, dropBank r t.data⟩
  let liftQ (q : CoupledState C.Seed D.State (AddressSpaceStore ThreeAddressSpacePort)) :
      CoupledState C.Seed D.State (AddressSpaceStore ThreeAddressSpacePort) :=
    ⟨q.seed, q.state, prependStore r q.data⟩
  obtain ⟨μ, T, hstep, hseed, hsingle, hamort⟩ := C.step_exec o (ν'.map dropC)
    (SeedCoupled.SingleStateSupport.map dropC (fun _ => rfl) hsingle')
    (fun s hs θ => by
      rw [PMF.map_comp]
      exact hseed' s (fun t ht => hs (dropC t) ((PMF.mem_support_map_iff ..).mpr ⟨t, ht, rfl⟩)) θ)
    (fun _ ht => by
      supp_cases ht with ⟨t, ht', rfl⟩
      obtain ⟨hv, ⟨_, hrep⟩, hfit⟩ := hsupp' t ht'
      dsimp only [dropC]
      exact ⟨hv, hrep, by fits⟩)
  let μ' (t : CoupledState C.Seed D.State WordRAM.AddressSpace) := (μ (dropC t)).map liftQ
  let T' (t : CoupledState C.Seed D.State WordRAM.AddressSpace) : ℝ≥0∞ :=
    (dilation : ℝ≥0∞) * T (dropC t) + clearCost r
  have hbind : ν'.bind μ' = ((ν'.map dropC).bind μ).map liftQ := by
    rw [PMF.map_bind, PMF.bind_map]
    rfl
  refine ⟨μ', T', fun t ht => ?_, fun s' hs' θ' => ?_,
    hbind ▸ SeedCoupled.SingleStateSupport.map liftQ (fun _ => rfl) hsingle, ?_⟩
  · obtain ⟨_, ⟨hzp, hrep⟩, hfit⟩ := hsupp' t ht
    obtain ⟨he, hq⟩ := hstep (dropC t) ((PMF.mem_support_map_iff ..).mpr ⟨t, ht, rfl⟩)
    have he' := compileWithClear_call_execStore φ hArity hfit ((C.bounded hrep).2.symm ▸ hwid) he
    rw [hzp.prependBank_dropBank, PMF.map_comp] at he'
    refine ⟨?_, fun _ hq' => ?_⟩
    · dsimp only [μ']
      rw [PMF.map_comp]
      exact he'
    · supp_cases hq' [μ'] with ⟨q, hqm, rfl⟩
      obtain ⟨a, hst, hdec, hrep'⟩ := hq q hqm
      exact ⟨a, hst, by simpa [liftQ, prependStore] using hdec,
        by simpa [liftQ, prependStore] using hasZeroPrefix_prependBank_zero r (q.data .state),
        by simpa [liftQ, prependStore] using hrep'⟩
  · rw [hbind, PMF.map_comp]
    exact hseed s' (fun q hq => hs' (liftQ q)
      (hbind ▸ (PMF.mem_support_map_iff ..).mpr ⟨q, hq, rfl⟩)) θ'
  · have hinner (t : CoupledState C.Seed D.State WordRAM.AddressSpace) :
        T' t + ∑' q', μ' t q' *
            ((dilation * C.potential q'.seed (dropBank r (q'.data .state)) : ℕ) : ℝ≥0∞) =
          (dilation : ℝ≥0∞) * (T (dropC t) +
            ∑' q, μ (dropC t) q * (C.potential q.seed (q.data .state) : ℝ≥0∞)) + clearCost r := by
      have hq := tsum_mul_affine (μ (dropC t))
        (fun q => (C.potential q.seed (q.data .state) : ℝ≥0∞)) (dilation : ℝ≥0∞) 0
      simp only [add_zero] at hq
      simp only [μ', liftQ, T', tsum_map_mul, prependStore, Function.update_self,
        dropBank_prependBank, Nat.cast_mul, hq]
      ring
    rw [tsum_map_mul, tsum_map_mul] at hamort
    simp_rw [hinner]
    rw [tsum_mul_affine]
    refine (add_le_add (mul_le_mul_right hamort _) le_rfl).trans_eq ?_
    rw [← tsum_mul_affine]
    refine tsum_congr fun t => congrArg (ν' t * ·) ?_
    simp only [dropC, Nat.cast_add, Nat.cast_mul]
    ring

/-- Reduce a seed-coupled `Randomized.StateTransitionImpl` from `r` CPU registers to `2`, uniformly
over `resizeMode`. Preserves `Seed`, `seedLaw`, `seedSlack`, `singleState`, and all
`.input`/`.output` fields verbatim, shifts `spaceBound`, `peakSpaceBound`, `initFrontier`, and
`initPeak` by `+ r`, scales potentials and costs by `dilation`, and adds `clearCost r` per call. -/
@[expose] noncomputable def reduceRandStateTransition {resizeMode : ResizeMode} {B : Basis}
    {r w stateWidth : ℕ} {P : DSCode resizeMode B r} {D : StateTransitionSpec.{u, v, z}}
    {s₀ : D.State} (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hwid : w ≤ stateWidth) (C : Randomized.StateTransitionImpl P D w stateWidth s₀) :
    Randomized.StateTransitionImpl (reduceDSCode φ P) D w stateWidth s₀ where
  Seed := C.Seed
  seedLaw := C.seedLaw
  seedSlack := C.seedSlack
  seedSlack_ne_top := C.seedSlack_ne_top
  spaceBound s := C.spaceBound s + r
  peakSpaceBound s o := C.peakSpaceBound s o + r
  initFrontier := C.initFrontier + r
  initPeak := C.initPeak + r
  initTime := (dilation : ℝ≥0∞) * C.initTime + clearCost r
  initPotential := dilation * C.initPotential
  charge s o := dilation * C.charge s o + clearCost r
  rep θ s st' := HasZeroPrefix r st' ∧ C.rep θ s (dropBank r st')
  potential θ st' := dilation * C.potential θ (dropBank r st')
  outWidth := C.outWidth
  initInput := C.initInput
  initOutLen := C.initOutLen
  encodeOp := C.encodeOp
  outLen := C.outLen
  decodeOp := C.decodeOp
  initInput_bounded := C.initInput_bounded
  encodeOp_bounded := C.encodeOp_bounded
  bounded := fun ⟨hzp, hrep⟩ => ⟨hzp.bounded (C.bounded hrep).1, (C.bounded hrep).2⟩
  frontier_le := fun ⟨_, hrep⟩ => Nat.sub_le_iff_le_add.mp (C.frontier_le hrep)
  singleState := C.singleState
  init_exec hfit := by
    obtain ⟨ν₀, he, hseed, hsupp⟩ := C.init_exec (by fits)
    have he' := compileWithClear_call_execStore φ hArity hfit hwid he
    rw [prependBank_zeroAddressSpace, PMF.map_comp] at he'
    refine ⟨ν₀.map fun p => (p.1, prependStore r p.2), ?_, fun θ => ?_, fun _ hp => ?_⟩
    · rw [PMF.map_comp]
      exact he'
    · rw [PMF.map_comp]
      exact hseed θ
    · supp_cases hp with ⟨⟨θ, st⟩, hst, rfl⟩
      obtain ⟨hrep, hpot⟩ := hsupp (θ, st) hst
      exact ⟨⟨by simpa [prependStore] using hasZeroPrefix_prependBank_zero r (st .state),
        by simpa [prependStore] using hrep⟩,
        by simpa [prependStore] using Nat.mul_le_mul_left dilation hpot⟩
  step_exec o ν' hsingle' hseed' hsupp' := by
    exact reduceRand_step_exec φ hArity hwid C o ν' hsingle' hseed' hsupp'

/-- Variant of `reduceRandStateTransition` for `.full` resizable `.state` banks that allocates the
`r` zeroed prefix cells on entry via `growZeroPrefix`, restoring `initFrontier := C.initFrontier`
at expected initialization time `growZeroCost r + (dilation * C.initTime + clearCost r)`. -/
@[expose] noncomputable def reduceRandStateTransitionGrow {B : Basis} {r w stateWidth : ℕ}
    {P : DSCode .full B r} {D : StateTransitionSpec.{u, v, z}} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hwid : w ≤ stateWidth) (C : Randomized.StateTransitionImpl P D w stateWidth s₀) :
    Randomized.StateTransitionImpl (reduceDSCodeGrow φ P) D w stateWidth s₀ :=
  let R := reduceRandStateTransition φ hArity hwid C
  { R with
    initFrontier := C.initFrontier
    initTime := (growZeroCost r : ℝ≥0∞) + ((dilation : ℝ≥0∞) * C.initTime + clearCost r)
    init_exec hfit := by
      obtain ⟨ν₀, he, hseed, hsupp⟩ := R.init_exec hfit
      exact ⟨ν₀, prependGrow_execStore hfit he, hseed, hsupp⟩ }

/-! ## Randomized `ObliviousSequenceImpl` reduction -/

private def dropStore (r : ℕ) (st : AddressSpaceStore ThreeAddressSpacePort) :
    AddressSpaceStore ThreeAddressSpacePort :=
  Function.update st .state (dropBank r (st .state))

private theorem dropStore_prependStore (r : ℕ) (st : AddressSpaceStore ThreeAddressSpacePort) :
    dropStore r (prependStore r st) = st := by
  dsimp only [dropStore]
  simp [prependStore]

private theorem prependStore_dropStore {r : ℕ} {st : AddressSpaceStore ThreeAddressSpacePort}
    (h : HasZeroPrefix r (st .state)) : prependStore r (dropStore r st) = st := by
  dsimp only [dropStore]
  simp [prependStore, h.prependBank_dropBank]

private theorem obliviousPeakFits_of_add {Op : Type u} {w r : ℕ} {peak : List Op → Op → ℕ} :
    ∀ {pref ops : List Op},
      ObliviousPeakFits w (fun p o => peak p o + r) pref ops →
      ObliviousPeakFits w peak pref ops
  | _, [], _ => trivial
  | _, _ :: _, ⟨h₁, h₂⟩ => by
    dsimp only at h₁
    exact ⟨by fits, obliviousPeakFits_of_add h₂⟩

private def liftSeq {Op : Type u} {Result : Op → Type v} {Latent : Type z} (r : ℕ)
    (t : SeqOutcome Latent Result (AddressSpaceStore ThreeAddressSpacePort)) :
    SeqOutcome Latent Result (AddressSpaceStore ThreeAddressSpacePort) :=
  ⟨t.latent, prependStore r t.data, t.transcript⟩

private theorem lift_execSteps {resizeMode : ResizeMode} {B : Basis} {r w stateWidth outWidth : ℕ}
    {P : DSCode resizeMode B r} {S : ObliviousSequenceSpec.{u, v}} {Latent : Type z}
    {spaceBound : List S.Op → ℕ} {peakSpaceBound : List S.Op → S.Op → ℕ}
    {encodeOp : S.Op → WordRAM.AddressSpace} {outLen : S.Op → ℕ}
    {decodeOp : (o : S.Op) → WordRAM.AddressSpace → Option (S.Result o)}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hwid : w ≤ stateWidth)
    {prefOps remOps : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (AddressSpaceStore ThreeAddressSpacePort))}
    {T_ops : ℝ≥0∞}
    (h : Randomized.ExecSteps P S Latent w stateWidth outWidth spaceBound peakSpaceBound
      encodeOp outLen decodeOp prefOps remOps ν ν_final T_ops)
    (hfit : ObliviousPeakFits w (fun p o => peakSpaceBound p o + r) prefOps remOps) :
    Randomized.ExecSteps (reduceDSCode φ P) S Latent w stateWidth outWidth
      (fun p => spaceBound p + r) (fun p o => peakSpaceBound p o + r)
      encodeOp outLen decodeOp prefOps remOps
      (ν.map (liftSeq r)) (ν_final.map (liftSeq r))
      ((dilation : ℝ≥0∞) * T_ops + ((remOps.length * clearCost r : ℕ) : ℝ≥0∞)) := by
  let dropSeq (t : SeqOutcome Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)) :
      SeqOutcome Latent S.Result (AddressSpaceStore ThreeAddressSpacePort) :=
    ⟨t.latent, dropStore r t.data, t.transcript⟩
  have hdrop (t : SeqOutcome Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)) :
      dropSeq (liftSeq r t) = t :=
    congrArg (fun d => SeqOutcome.mk t.latent d t.transcript) (dropStore_prependStore r t.data)
  induction h with
  | nil pref ν =>
    simpa using SeedCoupled.PrefixExecSteps.nil pref (ν.map (liftSeq r))
  | @cons pref o rest ν _ μ_step T_step T_rest hstep _ ih =>
    let liftStep (q : StepOutcome Latent (S.Result o) (AddressSpaceStore ThreeAddressSpacePort)) :
        StepOutcome Latent (S.Result o) (AddressSpaceStore ThreeAddressSpacePort) :=
      ⟨q.latent, prependStore r q.data, q.result⟩
    let μ' (t' : SeqOutcome Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)) :=
      (μ_step (dropSeq t')).map liftStep
    let T' (t' : SeqOutcome Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)) : ℝ≥0∞ :=
      (dilation : ℝ≥0∞) * T_step (dropSeq t') + clearCost r
    have hnext : (ν.map (liftSeq r)).bind (fun t' => (μ' t').map (t'.appendStep o)) =
        (ν.bind fun t => (μ_step t).map (t.appendStep o)).map (liftSeq r) := by
      rw [PMF.bind_map, PMF.map_bind]
      refine congrArg (ν.bind ·) (funext fun t => ?_)
      dsimp only [Function.comp_apply, μ']
      rw [hdrop t, PMF.map_comp, PMF.map_comp]
      rfl
    have htime : (∑' t', (ν.map (liftSeq r)) t' * T' t') +
          ((dilation : ℝ≥0∞) * T_rest + ((rest.length * clearCost r : ℕ) : ℝ≥0∞)) =
        (dilation : ℝ≥0∞) * ((∑' t, ν t * T_step t) + T_rest) +
          (((o :: rest).length * clearCost r : ℕ) : ℝ≥0∞) := by
      rw [tsum_map_mul]
      simp only [T', hdrop, tsum_mul_affine, List.length_cons, Nat.add_mul, one_mul, Nat.cast_add]
      ring
    rw [← htime]
    refine .cons (μ_step := μ') (T_step := T') (fun _ ht' => ?_) (hnext ▸ ih hfit.2)
    supp_cases ht' with ⟨t, ht, rfl⟩
    obtain ⟨hb, hw, hi, he, hq⟩ := hstep t ht
    have he' := compileWithClear_call_execStore φ hArity hfit.1 (hw.symm ▸ hwid) he
    rw [PMF.map_comp] at he'
    dsimp only [μ', T']
    rw [hdrop t]
    dsimp only [liftSeq]
    refine ⟨by simpa [prependStore] using prependBank_bounded (fun _ => fits_zero _) hb,
      by simpa [prependStore, prependBank] using hw, hi, ?_, fun _ hq' => ?_⟩
    · rw [PMF.map_comp]
      simp only [prependStore, Function.update_self]
      exact he'
    · supp_cases hq' with ⟨q, hqm, rfl⟩
      obtain ⟨hqb, hqw, hqfr, hqdec⟩ := hq q hqm
      exact ⟨by simpa [liftStep, prependStore] using prependBank_bounded (fun _ => fits_zero _) hqb,
        by simpa [liftStep, prependStore, prependBank] using hqw,
        by simpa [liftStep, prependStore, prependBank] using Nat.add_le_add_right hqfr r,
        by simpa [liftStep, prependStore] using hqdec⟩

private theorem reduceObliv_steps_exec {resizeMode : ResizeMode} {B : Basis} {r w stateWidth : ℕ}
    {P : DSCode resizeMode B r} {S : ObliviousSequenceSpec.{u, v}}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hwid : w ≤ stateWidth) (C : Randomized.ObliviousSequenceImpl.{u, v, z} P S w stateWidth)
    (ops : List S.Op)
    (ν₀' : PMF (LatentState C.Latent (AddressSpaceStore ThreeAddressSpacePort)))
    (hv : S.ValidOpSeq ops)
    (hfit : ObliviousPeakFits w (fun p o => C.peakSpaceBound p o + r) [] ops)
    (hinv : ∃ ν, C.initInv ν ∧ ν₀'.map latentStatePort =
      ν.map fun t => ⟨t.latent, prependBank (fun _ : Fin r => 0) t.data⟩) :
    ∃ (ν_final : PMF (SeqOutcome C.Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)))
      (T_ops : ℝ≥0∞),
      Randomized.ExecSteps (reduceDSCode φ P) S C.Latent w stateWidth C.outWidth
        (fun p => C.spaceBound p + r) (fun p o => C.peakSpaceBound p o + r)
        C.encodeOp C.outLen C.decodeOp [] ops (ν₀'.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
      T_ops ≤ ((dilation * C.initPotential : ℕ) : ℝ≥0∞) +
        ((ops.map fun o => dilation * C.charge o + clearCost r).sum : ℝ≥0∞) := by
  obtain ⟨ν, hν, hmap⟩ := hinv
  let dropL (t : LatentState C.Latent (AddressSpaceStore ThreeAddressSpacePort)) :
      LatentState C.Latent (AddressSpaceStore ThreeAddressSpacePort) :=
    ⟨t.latent, dropStore r t.data⟩
  let liftL (t : LatentState C.Latent (AddressSpaceStore ThreeAddressSpacePort)) :
      LatentState C.Latent (AddressSpaceStore ThreeAddressSpacePort) :=
    ⟨t.latent, prependStore r t.data⟩
  let ν₀ := ν₀'.map dropL
  have hport : ν₀.map latentStatePort = ν := by
    have h1 : ν₀.map latentStatePort =
        (ν₀'.map latentStatePort).map fun t => ⟨t.latent, dropBank r t.data⟩ := by
      rw [PMF.map_comp, PMF.map_comp]
      exact congrArg (ν₀'.map ·) (funext fun _ => by
        dsimp only [Function.comp_apply, dropL, dropStore, latentStatePort]
        simp)
    rw [h1, hmap]
    exact map_map_eq_self ν fun _ => by simp [dropBank_prependBank]
  have hrec : ν₀.map liftL = ν₀' := by
    rw [PMF.map_comp]
    refine (map_congr_on_support ν₀' _ id fun t ht => ?_).trans (PMF.map_id ν₀')
    have hmem : latentStatePort t ∈ (ν₀'.map latentStatePort).support :=
      (PMF.mem_support_map_iff ..).mpr ⟨t, ht, rfl⟩
    rw [hmap] at hmem
    supp_cases hmem with ⟨u, _, hu⟩
    have hst : prependBank (fun _ : Fin r => 0) u.data = t.data .state :=
      congrArg LatentState.data hu
    exact congrArg (LatentState.mk t.latent)
      (prependStore_dropStore (hst ▸ hasZeroPrefix_prependBank_zero r u.data))
  obtain ⟨ν_final, T_ops, hex, hcon, hT⟩ :=
    C.steps_exec ops ν₀ hv (obliviousPeakFits_of_add hfit) (hport ▸ hν)
  have hstart : (ν₀.map (SeqOutcome.ofLatentState (Result := S.Result))).map (liftSeq r) =
      ν₀'.map SeqOutcome.ofLatentState := by
    rw [← hrec, PMF.map_comp _ ν₀, PMF.map_comp _ ν₀]
    rfl
  refine ⟨ν_final.map (liftSeq r), _, hstart ▸ lift_execSteps φ hArity hwid hex hfit, ?_, ?_⟩
  · rw [PMF.map_comp]
    exact hcon
  · rw [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate,
      smul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ← add_assoc]
    exact add_le_add ((mul_le_mul_right hT _).trans_eq (by rw [mul_add, Nat.cast_mul])) le_rfl

/-- Reduce a `Randomized.ObliviousSequenceImpl` from `r` CPU registers to `2`, uniformly over
`resizeMode`. Preserves `Latent`, `S.Contract`, and all `.input`/`.output` fields verbatim, shifts
`spaceBound`, `peakSpaceBound`, `initFrontier`, and `initPeak` by `+ r`, scales `initPotential` and
costs by `dilation`, and adds `clearCost r` per call. -/
@[expose] noncomputable def reduceObliviousSequence {resizeMode : ResizeMode} {B : Basis}
    {r w stateWidth : ℕ} {P : DSCode resizeMode B r} {S : ObliviousSequenceSpec.{u, v}}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hwid : w ≤ stateWidth) (C : Randomized.ObliviousSequenceImpl.{u, v, z} P S w stateWidth) :
    Randomized.ObliviousSequenceImpl.{u, v, z} (reduceDSCode φ P) S w stateWidth where
  Latent := C.Latent
  spaceBound p := C.spaceBound p + r
  peakSpaceBound p o := C.peakSpaceBound p o + r
  initFrontier := C.initFrontier + r
  initPeak := C.initPeak + r
  initTime := (dilation : ℝ≥0∞) * C.initTime + clearCost r
  initPotential := dilation * C.initPotential
  charge o := dilation * C.charge o + clearCost r
  initInv ν' :=
    ∃ ν, C.initInv ν ∧ ν' = ν.map fun t => ⟨t.latent, prependBank (fun _ : Fin r => 0) t.data⟩
  outWidth := C.outWidth
  initInput := C.initInput
  initOutLen := C.initOutLen
  encodeOp := C.encodeOp
  outLen := C.outLen
  decodeOp := C.decodeOp
  initInput_bounded := C.initInput_bounded
  bounded hinv _ ht := by
    obtain ⟨ν, hν, rfl⟩ := hinv
    supp_cases ht with ⟨u, hu, rfl⟩
    obtain ⟨hb, hw⟩ := C.bounded hν u hu
    exact ⟨prependBank_bounded (fun _ => fits_zero _) hb, hw⟩
  frontier_le hinv _ ht := by
    obtain ⟨ν, hν, rfl⟩ := hinv
    supp_cases ht with ⟨u, hu, rfl⟩
    exact Nat.add_le_add_right (C.frontier_le hν u hu) r
  init_exec hfit := by
    obtain ⟨ν₀, he, hinv⟩ := C.init_exec (by fits)
    have he' := compileWithClear_call_execStore φ hArity hfit hwid he
    rw [prependBank_zeroAddressSpace, PMF.map_comp] at he'
    refine ⟨ν₀.map fun t => ⟨t.latent, prependStore r t.data⟩, ?_, ν₀.map latentStatePort, hinv, ?_⟩
    · rw [PMF.map_comp]
      exact he'
    · rw [PMF.map_comp, PMF.map_comp]
      exact congrArg (ν₀.map ·) (funext fun _ => by simp [latentStatePort, prependStore])
  steps_exec ops ν₀' hv hfit hinv := by
    exact reduceObliv_steps_exec φ hArity hwid C ops ν₀' hv hfit hinv

/-- Variant of `reduceObliviousSequence` for `.full` resizable `.state` banks that allocates the
`r` zeroed prefix cells on entry via `growZeroPrefix`, restoring `initFrontier := C.initFrontier`
at expected initialization time `growZeroCost r + (dilation * C.initTime + clearCost r)`. -/
@[expose] noncomputable def reduceObliviousSequenceGrow {B : Basis} {r w stateWidth : ℕ}
    {P : DSCode .full B r} {S : ObliviousSequenceSpec.{u, v}}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hwid : w ≤ stateWidth) (C : Randomized.ObliviousSequenceImpl.{u, v, z} P S w stateWidth) :
    Randomized.ObliviousSequenceImpl.{u, v, z} (reduceDSCodeGrow φ P) S w stateWidth :=
  let R := reduceObliviousSequence φ hArity hwid C
  { R with
    initFrontier := C.initFrontier
    initTime := (growZeroCost r : ℝ≥0∞) + ((dilation : ℝ≥0∞) * C.initTime + clearCost r)
    init_exec hfit := by
      obtain ⟨ν₀, he, hinv⟩ := R.init_exec hfit
      exact ⟨ν₀, prependGrow_execStore hfit he, hinv⟩ }

end Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce

end
