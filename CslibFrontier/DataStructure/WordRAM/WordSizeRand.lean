/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.WordSize.Randomized
public import CslibFrontier.DataStructure.WordRAM.WordSize
public import CslibFrontier.DataStructure.WordRAM.WordSizeRegisterReduce
public import CslibFrontier.DataStructure.WordRAM.Randomized.StateTransition
public import CslibFrontier.DataStructure.WordRAM.Randomized.ObliviousSequence
public import CslibFrontier.DataStructure.WordRAM.RegisterReduceRand

import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Pullback
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.SuppCases

/-!
# Bidirectional Word-Size Adjustment for Randomized Fixed-Memory Data Structures

This file lifts the zero-bias bidirectional randomized Word-RAM compiler `compileCodeRand` in
`CslibFrontier.Computability.WordRAM.WordSize.Randomized` (`wordBasis isExact` → `Basis.exact`,
valid for `2 ≤ w₂`, `w₁ ≤ C * w₂`, `Fits w₂ w₁` — implicit for non-vacuity in the subroutine
wrappers since `subWidthReg` carries `w₁` in a `w₂`-bounded state and `fixedRep` / `initInv` embed
`MultiRel` — and arbitrary oversampling exponent `a : ℕ`, with arbitrary non-dyadic `Code.rand`
ranges) to fixed-memory randomized Word-RAM data-structure certificates via
`Cslib.WordRAM.WordSize.compileCodeRand_execCodeDistBounded`, with **uniform runtime
initialization** (`allocSpan`, `initSetup`, and `code` independent of `(w₁, w₂, base, space)`),
and composes the result with `Cslib.DataStructure.WordRAM.RegisterReduce`:

1. **Tight access-bounded randomized body bridge (`wrapRandBidirBody`,
   `wrapRandBidirBody_execCodeDistBounded`):** Instantiates the shared `wrapBidirBodyWith` builder
   with `compileCodeRand` and lifts finite-depth `HasExecRandBounded` derivations to
   `ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)` directly (no dyadic-range restriction),
   certifying both exact memory framing `[base, base + packedWords S w₁ w₂)` and the access bound
   needed to chain register-count reduction.
2. **Uniform `Randomized.StateTransitionImpl` (`adjustRandSubroutineCode`,
   `adjustRandStateTransition`):** Lifts `P.allocSpan` and `P.initSetup` directly at runtime from
   `srcBase = 0` given `hspan_acc : SpanAccessHyp P w₁ params`, reading `w₁` from the trailing
   initialization parameter register `subWidthReg` (`Fin.snoc params w₁`), preserving `Seed`,
   `seedLaw`, `seedSlack`, and `singleState` verbatim at tight packed capacity
   `packedWords cert.space w₁ w₂` (zero trailing slack words). Consumes caller-supplied
   finite-depth `HasExecRandBounded w₁ cert.space` witnesses (`hsetup_rb`, `hstep_rb`;
   `cert.setup_exec` and `cert.step_exec` are not consumed, so unbounded-depth
   `ExecCodeDist.loop_geometric` runs are excluded in both regimes). Compose with
   `Randomized.StateTransitionImpl.bindLastInitParam` to eliminate the extra `w₁` parameter via a
   write-free 2-register width rule (before or after `.toStandard`).
3. **Uniform `Randomized.ObliviousSequenceImpl` (`ExecStepsRandBounded`, `saturatingDecode`,
   `adjustObliviousSequence`):** Instantiates `Randomized.ExecStepsBy` and
   `ObliviousSequenceImpl.HasStepsBy` at finite-depth `ExecRandBounded` witnesses (`hsetup_rb`,
   `hsteps_rb` with per-step `saturatingDecode`; `cert.setup_exec` and `cert.steps_exec` are not
   consumed) together with `hspan_acc : SpanAccessHyp P w₁ params`, lifting multi-operation
   derivations while preserving `S.Contract` verbatim at capacity `packedWords cert.space w₁ w₂`.
   Compose with `Randomized.ObliviousSequenceImpl.bindLastInitParam` to eliminate `w₁` via a
   write-free 2-register width rule.
4. **Combined word-size and register-count reduction (`adjustAndReduceRandStateTransition`,
   `adjustAndReduceRandStateTransitionWithWidthRule`, `adjustAndReduceObliviousSequence`,
   `adjustAndReduceObliviousSequenceWithWidthRule`):** Chains
   `RegisterReduce.reduceRandStateTransition` and `RegisterReduce.reduceObliviousSequence` onto any
   source-indexed `SubroutineLayout` plus a caller-supplied write-free physical span routine
   `srcSpacePhys` (`PhysSrcSpanHyp`), either reading `w₁` from a physical parameter register
   `pWidth` (`k_init + 1` parameters, `r_phys ≥ 6` whenever `w₁ ≠ base`, tight
   `spanTime = srcSpanTime + 22`) or computing `w₁` from a register-only 2-register width rule
   `initW` (`k_init` parameters, compatible with the minimum `r_phys = 5`, tight
   `spanTime = srcSpanTime + (T_w + 19) + 2`), collapsing persistent register state to `L.pBase`
   at capacity `packedWords cert.space w₁ w₂ + (randBidirRegs r_ds C a + 1)`.

Scope note (tracked under `#13297`):
* **Shrinking-regime `IsLoopUntilFree` and finite-depth witnesses:** In the growing regime
  `w₁ ≤ w₂`, full `Code` (including `Code.loopUntil`) is lifted directly with no `IsLoopUntilFree`
  premise, while in the shrinking regime `w₂ < w₁`, `compileCodeRand_execCodeDistBounded` requires
  `IsLoopUntilFree` because `ExecCodeDistBounded` has no `loopUntil` iteration constructor. In
  **both** regimes, all wrappers consume caller-supplied finite-depth `HasExecRandBounded` /
  `ExecStepsRandBounded` witnesses (`hsetup_rb`, `hstep_rb`, `hsteps_rb`, with per-step
  `saturatingDecode` for oblivious sequences) rather than `cert.setup_exec`, `cert.step_exec`, or
  `cert.steps_exec`, excluding unbounded-depth `ExecCodeDist.loop_geometric` runs.

## Main definitions

* `Cslib.DataStructure.WordRAM.WordSize.HasExecRandBounded`, `ExecStepsRandBounded`,
  `saturatingDecode`: finite-depth `ExecRandBounded`-witnessed step predicate, `ExecStepsBy`
  instance, and post-state saturating-lane decoder wrapper.
* `Cslib.DataStructure.WordRAM.WordSize.RandStateSetupHyp`, `RandStateStepHyp`, `OblivSetupHyp`,
  `OblivStepsHyp`: shared `HasExecRandBounded` hypothesis abbreviations for the uniform randomized
  certificate wrappers (`OblivStepsHyp` delegates to `ObliviousSequenceImpl.HasStepsBy`).
* `Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl.bindLastInitParam`,
  `Cslib.DataStructure.WordRAM.Randomized.ExecStepsBy.bindLastInitParam`,
  `Cslib.DataStructure.WordRAM.Randomized.ObliviousSequenceImpl.bindLastInitParam`:
  basis-parametric compositional trailing-parameter binding combinators.
* `Cslib.DataStructure.WordRAM.WordSize.wrapRandBidirBody`, `adjustRandSubroutineCode`,
  `adjustRandStateTransition`, `adjustObliviousSequence`: uniform bidirectional word-size wrappers
  for randomized fixed-memory `StateTransitionImpl` and `ObliviousSequenceImpl`.
* `Cslib.DataStructure.WordRAM.WordSize.adjustAndReduceRandStateTransition`,
  `Cslib.DataStructure.WordRAM.WordSize.adjustAndReduceRandStateTransitionWithWidthRule`,
  `Cslib.DataStructure.WordRAM.WordSize.adjustAndReduceObliviousSequence`,
  `Cslib.DataStructure.WordRAM.WordSize.adjustAndReduceObliviousSequenceWithWidthRule`: combined
  runtime-`w₁` and 5-register width-rule word-size + register-count reduction corollaries.

## Main results

* `Cslib.DataStructure.WordRAM.WordSize.wrapRandBidirBody_execCodeDistBounded`: tight
  `ExecCodeDistBounded` lifting for `wrapRandBidirBody` with arbitrary non-dyadic `Code.rand`
  (`IsLoopUntilFree` required only when `w₂ < w₁`).
-/

public section

open scoped ENNReal

namespace Cslib.DataStructure.WordRAM.Randomized

open Cslib.WordRAM
open Cslib.DataStructure.SeedCoupled (SeqOutcome)

universe u v z

/-- Eliminate the trailing initialization parameter `Fin.last k_init` of any
`Randomized.StateTransitionImpl` via a write-free 2-register initializer rule `initRule`,
preserving `Seed`, `seedLaw`, `seedSlack`, `singleState`, `space`, `charge`, `rep`, and `code`
across arbitrary bases `B`. -/
@[expose] noncomputable def StateTransitionImpl.bindLastInitParam
    {B : Basis} {r_ds k_init w base v T_init : ℕ}
    {P : SubroutineCode B r_ds (k_init + 1)}
    {D : Cslib.DataStructure.StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (C : StateTransitionImpl P D w base (Fin.snoc params v) s₀)
    (initRule : Code B 2)
    (hinit : ∀ x : Data 2, x.Bounded w →
      ∃ y, ExecWithin w initRule x y T_init ∧ y.mem = x.mem ∧ y.regs 0 = v)
    (hlast_base : P.initParams (Fin.last k_init) ≠ P.baseReg)
    (hlast_fr : P.initParams (Fin.last k_init) ≠ P.frontierReg)
    (hlast_par : ∀ j : Fin k_init,
      P.initParams (Fin.last k_init) ≠ P.initParams (Fin.castSucc j)) :
    StateTransitionImpl (P.bindLastInitParam initRule) D w base params s₀ where
  Seed := C.Seed
  seedLaw := C.seedLaw
  seedSlack := C.seedSlack
  seedSlack_ne_top := C.seedSlack_ne_top
  space := C.space
  spanTime := T_init + C.spanTime
  setupTime := (T_init : ℝ≥0∞) + C.setupTime
  initPotential := C.initPotential
  charge := C.charge
  rep := C.rep
  potential := C.potential
  encode := C.encode
  argMatch := C.argMatch
  decode := C.decode
  singleState := C.singleState
  bounded := C.bounded
  arguments_fit := C.arguments_fit
  encode_matches := C.encode_matches
  rep_supported := C.rep_supported
  potential_supported := C.potential_supported
  clear_nodup := C.clear_nodup
  params_not_clear j := C.params_not_clear (Fin.castSucc j)
  incCur_eval := C.incCur_eval
  span_exec hx hfr hpar := P.bindLastInitParam_span_exec C.clear_nodup C.params_not_clear hinit
    hlast_fr hlast_par C.span_exec hx hfr hpar
  setup_exec hx₁ hb₁ hfr₁ hpar₁ hz₁ := by
    obtain ⟨x', hx', hx'b, hm', hb', hfr', hpar', hz'⟩ :=
      P.bindLastInitParam_setup_args C.clear_nodup C.params_not_clear hinit hlast_base hlast_fr
        hlast_par hx₁ hb₁ hfr₁ hpar₁ hz₁
    obtain ⟨ν₀, hy, hseed, hsupp⟩ := C.setup_exec hx'b hb' hfr' hpar' hz'
    exact ⟨ν₀, (ExecCodeDist.of_execWithin hx').seq_pure hy, hseed, fun p hp =>
      let ⟨hfrp, hrep, hpot, hmod⟩ := hsupp p hp
      ⟨hfrp, hrep, hpot, hm' ▸ hmod⟩⟩
  step_exec := C.step_exec

/-- Transport an `ExecStepsBy` derivation across `SubroutineCode.bindLastInitParam` (which leaves
`P.code` and `P.input` unchanged). -/
theorem ExecStepsBy.bindLastInitParam {B : Basis} {r_ds k_init : ℕ}
    {step : Code B r_ds → Data r_ds → PMF (Data r_ds) → ℝ≥0∞ → Prop}
    {P : SubroutineCode B r_ds (k_init + 1)} (initRule : Code B 2)
    {S : Cslib.DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {w base space : ℕ}
    {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    {ops : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (Data r_ds))} {T_ops : ℝ≥0∞}
    (h : ExecStepsBy step P S Latent w base space encode decode ops ν ν_final T_ops) :
    ExecStepsBy step (P.bindLastInitParam initRule) S Latent w base space encode decode
      ops ν ν_final T_ops := by
  induction h with
  | nil ν => exact .nil ν
  | cons hs _ ih => exact .cons hs ih

/-- Eliminate the trailing initialization parameter `Fin.last k_init` of any
`Randomized.ObliviousSequenceImpl` via a write-free 2-register initializer rule `initRule`,
preserving `Latent`, `space`, `charge`, `initInv`, and `code` across arbitrary bases `B`. -/
@[expose] noncomputable def ObliviousSequenceImpl.bindLastInitParam
    {B : Basis} {r_ds k_init w base v T_init : ℕ}
    {P : SubroutineCode B r_ds (k_init + 1)}
    {S : Cslib.DataStructure.ObliviousSequenceSpec.{u, v}}
    {params : Fin k_init → ℕ}
    (C : ObliviousSequenceImpl.{u, v, z} P S w base (Fin.snoc params v))
    (initRule : Code B 2)
    (hinit : ∀ x : Data 2, x.Bounded w →
      ∃ y, ExecWithin w initRule x y T_init ∧ y.mem = x.mem ∧ y.regs 0 = v)
    (hlast_base : P.initParams (Fin.last k_init) ≠ P.baseReg)
    (hlast_fr : P.initParams (Fin.last k_init) ≠ P.frontierReg)
    (hlast_par : ∀ j : Fin k_init,
      P.initParams (Fin.last k_init) ≠ P.initParams (Fin.castSucc j)) :
    ObliviousSequenceImpl.{u, v, z} (P.bindLastInitParam initRule) S w base params where
  Latent := C.Latent
  space := C.space
  spanTime := T_init + C.spanTime
  setupTime := (T_init : ℝ≥0∞) + C.setupTime
  initPotential := C.initPotential
  charge := C.charge
  initInv := C.initInv
  encode := C.encode
  decode := C.decode
  bounded := C.bounded
  clear_nodup := C.clear_nodup
  params_not_clear j := C.params_not_clear (Fin.castSucc j)
  incCur_eval := C.incCur_eval
  span_exec hx hfr hpar := P.bindLastInitParam_span_exec C.clear_nodup C.params_not_clear hinit
    hlast_fr hlast_par C.span_exec hx hfr hpar
  setup_exec hx₁ hb₁ hfr₁ hpar₁ hz₁ := by
    obtain ⟨x', hx', hx'b, hm', hb', hfr', hpar', hz'⟩ :=
      P.bindLastInitParam_setup_args C.clear_nodup C.params_not_clear hinit hlast_base hlast_fr
        hlast_par hx₁ hb₁ hfr₁ hpar₁ hz₁
    obtain ⟨ν₀, hy, hinv, hsupp⟩ := C.setup_exec hx'b hb' hfr' hpar' hz'
    exact ⟨ν₀, (ExecCodeDist.of_execWithin hx').seq_pure hy, hinv, fun t ht =>
      let ⟨htb, hfrt, hmod⟩ := hsupp t ht
      ⟨htb, hfrt, hm' ▸ hmod⟩⟩
  steps_exec ops ν₀ hv hinv :=
    let ⟨νf, T, hex, hc, hcost⟩ := C.steps_exec ops ν₀ hv hinv
    ⟨νf, T, hex.bindLastInitParam initRule, hc, hcost⟩

end Cslib.DataStructure.WordRAM.Randomized

namespace Cslib.DataStructure.WordRAM.WordSize

open Cslib.WordRAM Cslib.WordRAM.WordSize Cslib.WordRAM.Resizable Cslib.WordRAM.RegisterReduce
open Cslib.DataStructure Cslib.DataStructure.WordRAM
open Cslib.DataStructure.SeedCoupled (CoupledState LatentState StepOutcome SeqOutcome)
open Cslib.DataStructure.WordRAM.Randomized (ExecStepsBy)
open Cslib.DataStructure.WordRAM.RegisterReduce (InitParamsCompat SubroutineLayout
  reduceRandStateTransition reduceObliviousSequence ExecStepsBounded)
open Cslib.Probability.PMF (pmfPullback pmfPullback_map_fst pmfPullback_map_snd
  pmfPullback_support map_congr_on_support)
open scoped ENNReal

universe u v z

/-! ## §1. Randomized metrics and tight `ExecCodeDistBounded` body wrapper -/

/-- Per-source-step expected instruction dilation of `compileCodeRand isExact C a c`. -/
abbrev randStepFactor (C a w₁ w₂ maxBits : ℕ) : ℕ :=
  if w₁ ≤ w₂ then singleStepFactor else randMultiStepFactor C a maxBits

/-- Per-call runtime-dispatch and bidirectional conversion overhead of `compileCodeRand`. -/
abbrev randBodyOverhead (r C a w₁ w₂ : ℕ) : ℕ :=
  if w₁ ≤ w₂ then randBidirOverhead r C a else 2

/-- Additive setup overhead of `adjustRandSubroutineCode` outside the scaled `P.allocSpan` and
`P.initSetup` step counts (independent of `base` and `space`, and piecewise-constant across
`w₁ ≤ w₂` vs. `w₂ < w₁`). -/
abbrev randSetupOverhead (r C a k_init w₁ w₂ : ℕ) : ℕ :=
  uniformInitPrefixSteps r (3 * oversampleCap C a) k_init +
    detBodyOverhead r (oversampleCap C a) w₁ w₂ +
    randBodyOverhead r C a w₁ w₂ +
    setFrontierLimbSteps (3 * oversampleCap C a)

/-- Pack `inRegs`, run `compileCodeRand isExact C a c`, and unpack `outRegs` into caller lanes
(uniform in `(w₁, w₂, base, space)`). -/
@[expose] def wrapRandBidirBody (isExact : Bool) (C a : ℕ) {r : ℕ} (inRegs outRegs : List (Fin r))
    (c : Code (wordBasis isExact) r) : Code .exact (randBidirRegs r C a) :=
  wrapBidirBodyWith (3 * oversampleCap C a) (compileCodeRand isExact C a) inRegs outRegs c

/-- Finite-depth `ExecRandBounded` execution predicate matching expected step budget `T`. -/
@[expose] def HasExecRandBounded {B : Basis} {r : ℕ} (w S : ℕ) (c : Code B r) (x : Data r)
    (μ : PMF (Data r)) (T : ℝ≥0∞) : Prop :=
  ∃ m, ExecRandBounded w S c x m ∧ (Prod.fst <$> m).eval = μ ∧
    ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) ≤ T

private theorem execCodeDistBounded_seq_bounded {isExact : Bool} {C a r base S w₁ w₂ T₁ T₃ : ℕ}
    {c₁ c₃ : Code .exact (randBidirRegs r C a)} {c₂ : Code (wordBasis isExact) r}
    {x u : Data (randBidirRegs r C a)} {srcMid : Data r} {μ_src : PMF (Data r)} {T_src : ℝ≥0∞}
    {Post : Data (randBidirRegs r C a) → Data (randBidirRegs r C a) → Prop}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hlf : w₂ < w₁ → IsLoopUntilFree c₂) (hreg₃ : IsRegOnlyCode c₃)
    (h₁ : ExecBounded w₂ (base + packedWords S w₁ w₂) c₁ x u T₁)
    (hub : u.Bounded w₂) (hum : u.mem = x.mem)
    (htail : ∀ k, S ≤ k → srcMid.mem k = 0)
    (hru : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ srcMid (u.comap (Fin.castAdd r)))
    (h₂ : HasExecRandBounded w₁ S c₂ srcMid μ_src T_src)
    (h₃ : ∀ v, v.Bounded w₂ → MultiRel r (3 * oversampleCap C a) base S w₁ w₂
        (fixedDecode r (3 * oversampleCap C a) base S w₁ w₂ v) (v.comap (Fin.castAdd r)) →
        fixedDecode r (3 * oversampleCap C a) base S w₁ w₂ v ∈ μ_src.support →
      ∃ y, ExecWithin w₂ c₃ v y T₃ ∧ y.Bounded w₂ ∧ y.mem = v.mem ∧
        MultiRel r (3 * oversampleCap C a) base S w₁ w₂
          (fixedDecode r (3 * oversampleCap C a) base S w₁ w₂ v) (y.comap (Fin.castAdd r)) ∧
        Post v y) :
    let D := 3 * oversampleCap C a
    let L := base + packedWords S w₁ w₂
    ∃ μ, ExecCodeDistBounded w₂ L (.seq c₁ (.seq (compileCodeRand isExact C a c₂) c₃)) x μ
        ((randStepFactor C a w₁ w₂ (maxConstBits c₂) : ℝ≥0∞) * T_src +
          ((T₁ + randBodyOverhead r C a w₁ w₂ + T₃ : ℕ) : ℝ≥0∞)) ∧
      (∀ z ∈ μ.support, z.Bounded w₂ ∧
        Modifies (Block.mk base (packedWords S w₁ w₂)).footprint x.mem z.mem ∧
        MultiRel r D base S w₁ w₂ (fixedDecode r D base S w₁ w₂ z) (z.comap (Fin.castAdd r)) ∧
        ∃ v, fixedDecode r D base S w₁ w₂ z = fixedDecode r D base S w₁ w₂ v ∧ Post v z) ∧
      μ.map (fixedDecode r D base S w₁ w₂) = μ_src := by
  classical
  set D := 3 * oversampleCap C a
  set L := base + packedWords S w₁ w₂
  obtain ⟨m, hm, hm_eval, hm_exp⟩ := h₂
  obtain ⟨μ_mid, hmid, hsupp_mid, hmap_mid⟩ :=
    compileCodeRand_execCodeDistBounded hw₂ hC hfit hlf hub hru hm
  have hdec_eq (v : Data (randBidirRegs r C a)) :
      decodeMultiData r D base S w₁ w₂ srcMid.mem (v.comap (Fin.castAdd r)) =
        fixedDecode r D base S w₁ w₂ v := by
    ext k
    · rfl
    · dsimp [decodeMultiData, fixedDecode]
      split_ifs with hk
      · rfl
      · exact htail k (Nat.not_lt.mp hk)
  let suf (v : Data (randBidirRegs r C a)) : Data (randBidirRegs r C a) :=
    if hv : v.Bounded w₂ ∧ MultiRel r D base S w₁ w₂ (fixedDecode r D base S w₁ w₂ v)
        (v.comap (Fin.castAdd r)) ∧ fixedDecode r D base S w₁ w₂ v ∈ μ_src.support then
      (h₃ v hv.1 hv.2.1 hv.2.2).choose else v
  have hsuf (v : Data (randBidirRegs r C a)) (hv : v ∈ μ_mid.support) :
      ExecCodeDistBounded w₂ L c₃ v (PMF.pure (suf v)) (T₃ : ℝ≥0∞) ∧ (suf v).Bounded w₂ ∧
        (suf v).mem = v.mem ∧ MultiRel r D base S w₁ w₂ (fixedDecode r D base S w₁ w₂ v)
          ((suf v).comap (Fin.castAdd r)) ∧ Post v (suf v) := by
    obtain ⟨hvb, _, _, hvr⟩ := hsupp_mid v hv
    have hmem : fixedDecode r D base S w₁ w₂ v ∈ μ_src.support := by
      rw [← hm_eval, ← hmap_mid, ← hdec_eq v]
      exact (PMF.mem_support_map_iff ..).mpr ⟨v, hv, rfl⟩
    have hc : v.Bounded w₂ ∧ MultiRel r D base S w₁ w₂ (fixedDecode r D base S w₁ w₂ v)
        (v.comap (Fin.castAdd r)) ∧ fixedDecode r D base S w₁ w₂ v ∈ μ_src.support :=
      ⟨hvb, hdec_eq v ▸ hvr, hmem⟩
    obtain ⟨hy, hrest⟩ := (h₃ v hc.1 hc.2.1 hc.2.2).choose_spec
    simpa only [suf, hc, ↓reduceDIte] using
      ⟨ExecCodeDistBounded.of_execBounded (.of_execWithin_regOnly hreg₃ hy), hrest⟩
  have h1d := ExecCodeDistBounded.of_execBounded h₁
  have hmid' : ExecCodeDistBounded w₂ L (compileCodeRand isExact C a c₂) u μ_mid
      ((randStepFactor C a w₁ w₂ (maxConstBits c₂) : ℝ≥0∞) *
        ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + (randBodyOverhead r C a w₁ w₂ : ℝ≥0∞)) :=
    hmid.mono (le_of_eq (by dsimp only [randStepFactor, randBodyOverhead]; split_ifs <;> simp))
  have hcost : (T₁ : ℝ≥0∞) + (((randStepFactor C a w₁ w₂ (maxConstBits c₂) : ℝ≥0∞) *
        ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + (randBodyOverhead r C a w₁ w₂ : ℝ≥0∞)) +
        ∑' v, μ_mid v * (T₃ : ℝ≥0∞)) ≤
      (randStepFactor C a w₁ w₂ (maxConstBits c₂) : ℝ≥0∞) * T_src +
        ((T₁ + randBodyOverhead r C a w₁ w₂ + T₃ : ℕ) : ℝ≥0∞) := by
    rw [ENNReal.tsum_mul_right, μ_mid.tsum_coe, one_mul]
    simp only [Nat.cast_add]
    exact le_trans (le_of_eq (by ac_rfl)) (add_le_add_left (mul_le_mul_right hm_exp _) _)
  have hfeq {v} (hv : v ∈ μ_mid.support) :
      fixedDecode r D base S w₁ w₂ (suf v) = fixedDecode r D base S w₁ w₂ v :=
    fixedDecode_eq (hsuf v hv).2.2.2.1 fun k hk => by simp [fixedDecode, show ¬k < S by omega]
  refine ⟨μ_mid.map suf, (h1d.seq_pure (hmid'.seq fun v hv => (hsuf v hv).1)).mono hcost,
    fun z hz => ?_, ?_⟩
  · supp_cases hz with ⟨v, hv, rfl⟩
    obtain ⟨_, hlo, hhi, _⟩ := hsupp_mid v hv
    obtain ⟨_, hyb, hym, hry, hpost⟩ := hsuf v hv
    exact ⟨hyb, fun k hk => (congrFun hym k).trans ((modifies_packed hlo hhi k hk).trans
      (congrFun hum k)), hfeq hv ▸ hry, v, hfeq hv, hpost⟩
  · rw [PMF.map_comp, map_congr_on_support μ_mid (fixedDecode r D base S w₁ w₂ ∘ suf) _
      fun v hv => (hfeq hv).trans (hdec_eq v).symm]
    exact hmap_mid.trans hm_eval

/-- Lift a `HasExecRandBounded` execution through `wrapRandBidirBody` under tight
`ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)`. Full `Code` (including `Code.loopUntil`) is
supported when `w₁ ≤ w₂`; `IsLoopUntilFree c` is required only in the shrinking regime `w₂ < w₁`
(tracked under `#13297`). -/
theorem wrapRandBidirBody_execCodeDistBounded {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (inRegs outRegs : List (Fin r)) {c : Code (wordBasis isExact) r}
    (hlf : w₂ < w₁ → IsLoopUntilFree c) {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {μ_src : PMF (Data r)} {T_src : ℝ≥0∞} (htb : tgt.Bounded w₂)
    (htail : ∀ k, S ≤ k → src.mem k = 0)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (hfit_in : ∀ i ∈ inRegs, Fits w₁ (tgt.regs (lane r (3 * oversampleCap C a) i)))
    (h : HasExecRandBounded w₁ S c (updateFromLanes r (3 * oversampleCap C a) inRegs tgt.regs src)
      μ_src T_src) :
    let D := 3 * oversampleCap C a
    let L := base + packedWords S w₁ w₂
    let T_tgt : ℝ≥0∞ := (randStepFactor C a w₁ w₂ (maxConstBits c) : ℝ≥0∞) * T_src +
      ((randBodyOverhead r C a w₁ w₂ + ioOverhead D inRegs.length outRegs.length : ℕ) : ℝ≥0∞)
    ∃ μ, ExecCodeDistBounded w₂ L (wrapRandBidirBody isExact C a inRegs outRegs c) tgt μ T_tgt ∧
      (∀ z ∈ μ.support, z.Bounded w₂ ∧
        Modifies (Block.mk base (packedWords S w₁ w₂)).footprint tgt.mem z.mem ∧
        MultiRel r D base S w₁ w₂ (fixedDecode r D base S w₁ w₂ z) (z.comap (Fin.castAdd r)) ∧
        ∀ i ∈ outRegs, z.regs (lane r D i) =
          min ((fixedDecode r D base S w₁ w₂ z).regs i) (2 ^ w₂ - 1)) ∧
      μ.map (fixedDecode r D base S w₁ w₂) = μ_src := by
  set D := 3 * oversampleCap C a
  have hcap := two_pow_le_radix_pow (width_le_three_mul_half hw₂ (cap_mul_le (a := a) hC))
  obtain ⟨u, hu, hub, hum, _, hru⟩ := packSelectedRegs_exec hw₂ hcap inRegs htb hrel hfit_in
  obtain ⟨μ, hcd, hsupp, hmap⟩ := execCodeDistBounded_seq_bounded hw₂ hC hfit hlf
    (unpackSelectedRegs_isRegOnlyCode r D outRegs)
    (.of_execWithin_regOnly (packSelectedRegs_isRegOnlyCode r D inRegs) hu) hub hum
    (srcMid := updateFromLanes r D inRegs tgt.regs src) htail hru h fun v hvb hvr _ =>
      let ⟨y, hy, hyb, hym, hry, hyout, _⟩ := unpackSelectedRegs_exec hw₂ outRegs hvb hvr
      ⟨y, hy, hyb, hym, hry, hyout⟩
  refine ⟨μ, hcd.mono (le_of_eq (by simp only [ioOverhead, Nat.cast_add]; ac_rfl)),
    fun z hz => ?_, hmap⟩
  obtain ⟨hzb, hmod, hrel', _, hfeq, hyout⟩ := hsupp z hz
  exact ⟨hzb, hmod, hrel', fun i hi => hfeq ▸ hyout i hi⟩

/-! ## §2. Uniform randomized `StateTransitionImpl` and `ObliviousSequenceImpl` -/

/-- Uniform randomized wrapper compiling `P : SubroutineCode (wordBasis isExact) r_ds k_init` onto
`randBidirRegs r_ds C a` registers over `Basis.exact`, lifting `P.allocSpan`, `P.initSetup`, and
`P.code` directly at runtime (`srcBase = 0`) and reading `w₁` from its trailing initialization
parameter register `subWidthReg` (`k_init + 1` parameters; constant AST size across all
`(w₁, w₂, base, space)`). -/
@[expose] def adjustRandSubroutineCode (isExact : Bool) (C a : ℕ)
    {r_ds k_init : ℕ} (P : SubroutineCode (wordBasis isExact) r_ds k_init)
    (inRegs outRegs : List (Fin r_ds)) :
    SubroutineCode .exact (randBidirRegs r_ds C a) (k_init + 1) :=
  adjustSubroutineCodeWith isExact (oversampleCap C a) (compileCodeRand isExact C a) P inRegs
    outRegs

private theorem randSub_setup_exec_gen {isExact : Bool}
    {C a r_ds k_init base space spanTime w₁ w₂ : ℕ} {α : Type z} {params : Fin k_init → ℕ}
    {setupTime : ℝ≥0∞} (P : SubroutineCode (wordBasis isExact) r_ds k_init)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit_end : Fits w₂ (base + packedWords space w₁ w₂))
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_frontier : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hlf_init : w₂ < w₁ → IsLoopUntilFree P.initSetup)
    (hspan_exec : ∀ {x : Data r_ds}, x.Bounded w₁ → x.regs P.frontierReg = 0 →
      (∀ j, x.regs (P.initParams j) = params j) →
      ∃ x₁, ExecWithin w₁ P.allocSpan x x₁ spanTime ∧ x₁.mem = x.mem ∧
        x₁.regs P.baseReg = 0 ∧ x₁.regs P.frontierReg = space ∧
        ∀ j, x₁.regs (P.initParams j) = params j)
    (hspan_acc : SpanAccessHyp P w₁ params)
    (getData : α → Data r_ds) (Propν : PMF α → Prop)
    (hsetup_rb : ∀ {x₁ : Data r_ds},
      x₁.Bounded w₁ → x₁.regs P.baseReg = 0 → x₁.regs P.frontierReg = space →
      (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ k ∈ (Block.mk 0 space).footprint, x₁.mem k = 0) →
      ∃ ν₀ : PMF α, HasExecRandBounded w₁ space P.initSetup x₁ (ν₀.map getData) setupTime ∧
        (∀ q ∈ ν₀.support, (getData q).regs P.frontierReg = space) ∧ Propν ν₀)
    {x₂ : Data (randBidirRegs r_ds C a)} (hx₂ : x₂.Bounded w₂)
    (hb₂ : x₂.regs (subBaseReg r_ds (3 * oversampleCap C a)) = base)
    (hpar₂ : ∀ j, x₂.regs (uniformInitParams (3 * oversampleCap C a) P.initParams j) =
      Fin.snoc (α := fun _ => ℕ) params w₁ j)
    (hz₂ : ∀ k ∈ (Block.mk base (packedWords space w₁ w₂)).footprint, x₂.mem k = 0) :
    let D := 3 * oversampleCap C a
    let P' := adjustRandSubroutineCode isExact C a P inRegs outRegs
    ∃ π : PMF (α × Data (randBidirRegs r_ds C a)),
      ExecCodeDistBounded w₂ (base + packedWords space w₁ w₂) P'.initSetup x₂ (π.map Prod.snd)
        ((randStepFactor C a w₁ w₂ (maxConstBits P.initSetup) : ℝ≥0∞) * setupTime +
          ((detStepFactor (oversampleCap C a) w₁ w₂ (maxConstBits P.allocSpan) * spanTime +
            randSetupOverhead r_ds C a k_init w₁ w₂ : ℕ) : ℝ≥0∞)) ∧
      π.map Prod.fst ∈ {ν | Propν ν} ∧
      ∀ p ∈ π.support, p.2.Bounded w₂ ∧
        p.2.regs (subFrontierReg r_ds D) = base + packedWords space w₁ w₂ ∧
        MultiRel r_ds D base space w₁ w₂ (getData p.1) (p.2.comap (Fin.castAdd r_ds)) ∧
        fixedDecode r_ds D base space w₁ w₂ p.2 = getData p.1 ∧
        Modifies (Block.mk base (packedWords space w₁ w₂)).footprint x₂.mem p.2.mem := by
  set D := 3 * oversampleCap C a
  obtain ⟨u, xV, hpre, hub, hum, hru, hxVb, hxVb_r, hxVf_r, hxVp_r, hxVm⟩ :=
    uniformSpanPrefix_execBounded (cap := oversampleCap C a) (S := space) P hw₂
      (cap_mul_le (a := a) hC) hparams_w₁ hpar_frontier hspan_exec hspan_acc hx₂ hb₂ hpar₂ hz₂
  obtain ⟨ν₀, hrb, hfr_all, hprop⟩ :=
    hsetup_rb hxVb hxVb_r hxVf_r hxVp_r fun _ _ => congrFun hxVm _
  obtain ⟨μ, hcd, hsupp, hmap_eq⟩ := execCodeDistBounded_seq_bounded hw₂ hC hfit_end.le hlf_init
    (setFrontierFromLimb_isRegOnlyCode r_ds D P.frontierReg) hpre hub hum
    (fun k _ => congrFun hxVm k) hru hrb fun v hvb hvr hvmem => by
      obtain ⟨q, hq, hqd⟩ := (PMF.mem_support_map_iff ..).mp hvmem
      obtain ⟨y, hy, hyb, hym, hfr, hry, _⟩ := setFrontierFromLimb_exec P.frontierReg hw₂
        hfit_end hvb hvr (hqd ▸ hfr_all q hq)
      exact ⟨y, hy, hyb, hym, hry, hfr⟩
  let π := pmfPullback ν₀ μ getData (fixedDecode r_ds D base space w₁ w₂)
  refine ⟨π, hcd.congr_dist (pmfPullback_map_snd ..).symm (le_of_eq (by
      congr 1
      exact congrArg Nat.cast (by
        dsimp only [randSetupOverhead]
        omega))),
    by rwa [pmfPullback_map_fst _ _ _ _ hmap_eq], fun p hp => ?_⟩
  obtain ⟨_, hp2, hfg⟩ := pmfPullback_support hmap_eq hp
  obtain ⟨hzb, hmod, hrel, _, _, hfr⟩ := hsupp p.2 hp2
  exact ⟨hzb, hfr, hfg.symm ▸ hrel, hfg.symm, hmod⟩

/-- Finite-depth `HasExecRandBounded` setup witness consumed by `adjustRandStateTransition` and
`adjustAndReduceRandStateTransition` (in place of `cert.setup_exec`). -/
abbrev RandStateSetupHyp {B : Basis} {r_ds k_init w₁ : ℕ}
    {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Randomized.StateTransitionImpl P D w₁ 0 params s₀) : Prop :=
  ∀ {x₁ : Data r_ds},
    x₁.Bounded w₁ → x₁.regs P.baseReg = 0 → x₁.regs P.frontierReg = cert.space →
    (∀ j, x₁.regs (P.initParams j) = params j) →
    (∀ k ∈ (Block.mk 0 cert.space).footprint, x₁.mem k = 0) →
    ∃ ν₀ : PMF (cert.Seed × Data r_ds),
      HasExecRandBounded w₁ cert.space P.initSetup x₁ (ν₀.map Prod.snd) cert.setupTime ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ cert.seedSlack * cert.seedLaw θ) ∧
      ∀ p ∈ ν₀.support, p.2.regs P.frontierReg = cert.space ∧
        cert.rep p.1 s₀ p.2 ∧ cert.potential p.1 p.2 ≤ cert.initPotential

/-- Finite-depth `HasExecRandBounded` step witness consumed by `adjustRandStateTransition` and
`adjustAndReduceRandStateTransition` (in place of `cert.step_exec`), requiring `Fits w₂` on the
unpacked output registers listed in `outRegs` for reachable post-states only in the shrinking
regime `w₂ < w₁`. -/
abbrev RandStateStepHyp {B : Basis} {r_ds k_init w₁ : ℕ}
    {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Randomized.StateTransitionImpl P D w₁ 0 params s₀)
    (w₂ : ℕ) (outRegs : List (Fin r_ds)) : Prop :=
  ∀ (o : D.Op) (ν : PMF (CoupledState cert.Seed D.State (Data r_ds))),
    (cert.singleState → ∃ s, ∀ t ∈ ν.support, t.state = s) →
    (∀ θ, (ν.map CoupledState.seed) θ ≤ cert.seedSlack * cert.seedLaw θ) →
    (∀ t ∈ ν.support, D.valid t.state o ∧ cert.rep t.seed t.state t.data ∧
      cert.argMatch o t.data.regs) →
    ∃ (μ_step : CoupledState cert.Seed D.State (Data r_ds) →
        PMF (CoupledState cert.Seed D.State (Data r_ds)))
      (T_step : CoupledState cert.Seed D.State (Data r_ds) → ℝ≥0∞),
      (∀ t ∈ ν.support,
        HasExecRandBounded w₁ cert.space P.code t.data
          ((μ_step t).map CoupledState.data) (T_step t) ∧
        ∀ q ∈ (μ_step t).support, ∃ res : D.Result o, D.step t.state o q.state res ∧
          cert.decode o q.data.regs = some res ∧ cert.rep q.seed q.state q.data ∧
          (w₂ < w₁ → ∀ i ∈ outRegs, Fits w₂ (q.data.regs i))) ∧
      (∀ θ', ((ν.bind μ_step).map CoupledState.seed) θ' ≤ cert.seedSlack * cert.seedLaw θ') ∧
      (cert.singleState → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
      (∑' t, ν t * (T_step t + ∑' q, μ_step t q * (cert.potential q.seed q.data : ℝ≥0∞))) ≤
        ∑' t, ν t * ((cert.charge t.state o : ℝ≥0∞) + (cert.potential t.seed t.data : ℝ≥0∞))

private theorem randSub_setup_execBounded {isExact : Bool}
    {C a r_ds k_init base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Randomized.StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit_end : Fits w₂ (base + packedWords cert.space w₁ w₂))
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_frontier : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hlf_init : w₂ < w₁ → IsLoopUntilFree P.initSetup)
    (hspan_acc : SpanAccessHyp P w₁ params)
    (hsetup_rb : RandStateSetupHyp cert)
    {x₂ : Data (randBidirRegs r_ds C a)} (hx₂ : x₂.Bounded w₂)
    (hb₂ : x₂.regs (subBaseReg r_ds (3 * oversampleCap C a)) = base)
    (hpar₂ : ∀ j, x₂.regs (uniformInitParams (3 * oversampleCap C a) P.initParams j) =
      Fin.snoc (α := fun _ => ℕ) params w₁ j)
    (hz₂ : ∀ k ∈ (Block.mk base (packedWords cert.space w₁ w₂)).footprint, x₂.mem k = 0) :
    let d := 3 * oversampleCap C a
    let S := cert.space
    let F := randStepFactor C a w₁ w₂ (maxConstBits P.code)
    let P' := adjustRandSubroutineCode isExact C a P inRegs outRegs
    ∃ ν₀' : PMF (cert.Seed × Data (randBidirRegs r_ds C a)),
      ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂) P'.initSetup x₂ (ν₀'.map Prod.snd)
        ((randStepFactor C a w₁ w₂ (maxConstBits P.initSetup) : ℝ≥0∞) * cert.setupTime +
          ((detStepFactor (oversampleCap C a) w₁ w₂ (maxConstBits P.allocSpan) * cert.spanTime +
            randSetupOverhead r_ds C a k_init w₁ w₂ : ℕ) : ℝ≥0∞)) ∧
      (∀ θ, (ν₀'.map Prod.fst) θ ≤ cert.seedSlack * cert.seedLaw θ) ∧
      ∀ p ∈ ν₀'.support, p.2.regs (subFrontierReg r_ds d) = base + packedWords S w₁ w₂ ∧
        fixedRep r_ds d base S w₁ w₂ (cert.rep p.1) s₀ p.2 ∧
        F * cert.potential p.1 (fixedDecode r_ds d base S w₁ w₂ p.2) ≤ F * cert.initPotential ∧
        Modifies (Block.mk base (packedWords S w₁ w₂)).footprint x₂.mem p.2.mem := by
  obtain ⟨π, hex, ⟨hseed, hrep_all⟩, hsupp⟩ := randSub_setup_exec_gen P inRegs outRegs hw₂ hC
    hfit_end hparams_w₁ hpar_frontier hlf_init
    (fun hx hfr hp => by simpa using cert.span_exec hx hfr hp) hspan_acc Prod.snd
    (fun ν => (∀ θ, (ν.map Prod.fst) θ ≤ cert.seedSlack * cert.seedLaw θ) ∧
      ∀ p ∈ ν.support, cert.rep p.1 s₀ p.2 ∧ cert.potential p.1 p.2 ≤ cert.initPotential)
    (fun hx hb hf hp hz =>
      let ⟨ν, hrb, hs, hq⟩ := hsetup_rb hx hb hf hp hz
      ⟨ν, hrb, fun p hp => (hq p hp).1, hs, fun p hp => (hq p hp).2⟩)
    hx₂ hb₂ hpar₂ hz₂
  refine ⟨π.map fun p => (p.1.1, p.2), by simpa only [PMF.map_comp, Function.comp_def] using hex,
    fun θ => by simpa only [PMF.map_comp, Function.comp_def] using hseed θ, fun q hq => ?_⟩
  supp_cases hq with ⟨⟨⟨θ, y⟩, z⟩, hp, rfl⟩
  obtain ⟨hzb, hfr, hrel, hdec, hmod⟩ := hsupp _ hp
  obtain ⟨hr, hpot⟩ := hrep_all (θ, y) ((PMF.mem_support_map_iff ..).mpr ⟨_, hp, rfl⟩)
  exact ⟨hfr, ⟨hzb, hdec.symm ▸ hrel, hdec.symm ▸ hr⟩, hdec.symm ▸ Nat.mul_le_mul_left _ hpot, hmod⟩

private theorem pullbackFixedBody {isExact : Bool} {α β : Type*} {C a r base S w₁ w₂ : ℕ}
    {c : Code (wordBasis isExact) r} (inRegs outRegs : List (Fin r))
    (proj : α → Data r) (mk : α → Data (randBidirRegs r C a) → β) (dec : β → α)
    (getData : β → Data (randBidirRegs r C a))
    (hdec : ∀ q z, proj q = fixedDecode r (3 * oversampleCap C a) base S w₁ w₂ z → dec (mk q z) = q)
    (hdata : ∀ q z, getData (mk q z) = z)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hlf : w₂ < w₁ → IsLoopUntilFree c) {z₀ : Data (randBidirRegs r C a)} (hz₀ : z₀.Bounded w₂)
    (hrel₀ : MultiRel r (3 * oversampleCap C a) base S w₁ w₂
      (fixedDecode r (3 * oversampleCap C a) base S w₁ w₂ z₀) (z₀.comap (Fin.castAdd r)))
    (hfit_in : ∀ i ∈ inRegs, Fits w₁ (z₀.regs (lane r (3 * oversampleCap C a) i)))
    {μ_s : PMF α} {T : ℝ≥0∞}
    (hex : HasExecRandBounded w₁ S c
      (updateFromLanes r (3 * oversampleCap C a) inRegs z₀.regs
        (fixedDecode r (3 * oversampleCap C a) base S w₁ w₂ z₀))
      (μ_s.map proj) T) :
    let d := 3 * oversampleCap C a
    ∃ μ' : PMF β,
      μ'.map dec = μ_s ∧
      ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
        (wrapRandBidirBody isExact C a inRegs outRegs c) z₀ (μ'.map getData)
        ((randStepFactor C a w₁ w₂ (maxConstBits c) : ℝ≥0∞) * T +
          ((randBodyOverhead r C a w₁ w₂ + ioOverhead d inRegs.length outRegs.length : ℕ) :
            ℝ≥0∞)) ∧
      ∀ b ∈ μ'.support, ∃ q ∈ μ_s.support,
        dec b = q ∧ proj q = fixedDecode r d base S w₁ w₂ (getData b) ∧ (getData b).Bounded w₂ ∧
        Modifies (Block.mk base (packedWords S w₁ w₂)).footprint z₀.mem (getData b).mem ∧
        MultiRel r d base S w₁ w₂ (fixedDecode r d base S w₁ w₂ (getData b))
          ((getData b).comap (Fin.castAdd r)) ∧
        ∀ i ∈ outRegs, (getData b).regs (lane r d i) = min ((proj q).regs i) (2 ^ w₂ - 1) := by
  let d := 3 * oversampleCap C a
  obtain ⟨μz, hcd, hsz, hmz⟩ := wrapRandBidirBody_execCodeDistBounded hw₂ hC hfit inRegs outRegs hlf
    hz₀ (fun k hk => by simp [fixedDecode, show ¬k < S by omega]) hrel₀ hfit_in hex
  let pb := pmfPullback μ_s μz proj (fixedDecode r d base S w₁ w₂)
  refine ⟨pb.map fun p => mk p.1 p.2, ?_, hcd.congr_dist (by
      simpa [PMF.map_comp, Function.comp_def, hdata] using (pmfPullback_map_snd μ_s μz proj
        (fixedDecode r d base S w₁ w₂)).symm) le_rfl, fun b hb => ?_⟩
  · rw [PMF.map_comp, ← pmfPullback_map_fst μ_s μz proj (fixedDecode r d base S w₁ w₂) hmz]
    exact map_congr_on_support pb _ _ fun p hp => hdec p.1 p.2 (pmfPullback_support hmz hp).2.2
  · obtain ⟨⟨q, z⟩, hp, rfl⟩ := (PMF.mem_support_map_iff ..).mp hb
    obtain ⟨hqm, hzm, hfg⟩ := pmfPullback_support hmz hp
    obtain ⟨hzb, hmod, hrel, hout⟩ := hsz z hzm
    rw [hdata]
    exact ⟨q, hqm, hdec q z hfg, hfg, hzb, hmod, hrel, fun i hi => by simpa [← hfg] using hout i hi⟩

private theorem randSub_step_execBounded {isExact : Bool} {C a r_ds k_init base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Randomized.StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit_end : base + packedWords cert.space w₁ w₂ ≤ 2 ^ w₂)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hlf_code : w₂ < w₁ → IsLoopUntilFree P.code) (hstep_rb : RandStateStepHyp cert w₂ outRegs)
    (o : D.Op) (ν' : PMF (CoupledState cert.Seed D.State (Data (randBidirRegs r_ds C a))))
    (hsingle' : cert.singleState → ∃ s, ∀ t ∈ ν'.support, t.state = s)
    (hseed' : ∀ θ, (ν'.map CoupledState.seed) θ ≤ cert.seedSlack * cert.seedLaw θ)
    (hsupp' : ∀ t ∈ ν'.support, D.valid t.state o ∧
      fixedRep r_ds (3 * oversampleCap C a) base cert.space w₁ w₂ (cert.rep t.seed)
        t.state t.data ∧
      laneArgMatch r_ds (3 * oversampleCap C a) w₁ P.input cert.encode cert.argMatch o
        t.data.regs) :
    let d := 3 * oversampleCap C a
    let S := cert.space
    let F := randStepFactor C a w₁ w₂ (maxConstBits P.code)
    let ov := randBodyOverhead r_ds C a w₁ w₂ + ioOverhead d inRegs.length outRegs.length
    let P' := adjustRandSubroutineCode isExact C a P inRegs outRegs
    ∃ (μ' : CoupledState cert.Seed D.State (Data (randBidirRegs r_ds C a)) →
        PMF (CoupledState cert.Seed D.State (Data (randBidirRegs r_ds C a))))
      (T' : CoupledState cert.Seed D.State (Data (randBidirRegs r_ds C a)) → ℝ≥0∞),
      (∀ t ∈ ν'.support,
        ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂) P'.code t.data
          ((μ' t).map CoupledState.data) (T' t) ∧
        ∀ q ∈ (μ' t).support, ∃ res : D.Result o, D.step t.state o q.state res ∧
          laneDecode r_ds d outRegs cert.decode o q.data.regs = some res ∧
          fixedRep r_ds d base S w₁ w₂ (cert.rep q.seed) q.state q.data ∧
          Modifies (Block.mk base (packedWords S w₁ w₂)).footprint t.data.mem q.data.mem) ∧
      (∀ θ', ((ν'.bind μ').map CoupledState.seed) θ' ≤ cert.seedSlack * cert.seedLaw θ') ∧
      (cert.singleState → ∃ s', ∀ q ∈ (ν'.bind μ').support, q.state = s') ∧
      (∑' t, ν' t * (T' t + ∑' q, μ' t q *
          ((F * cert.potential q.seed (fixedDecode r_ds d base S w₁ w₂ q.data) : ℕ) : ℝ≥0∞))) ≤
        ∑' t, ν' t * (((F * cert.charge t.state o + ov : ℕ) : ℝ≥0∞) +
          ((F * cert.potential t.seed (fixedDecode r_ds d base S w₁ w₂ t.data) : ℕ) : ℝ≥0∞)) := by
  classical
  set d := 3 * oversampleCap C a
  set S := cert.space
  set F := randStepFactor C a w₁ w₂ (maxConstBits P.code)
  set ov := randBodyOverhead r_ds C a w₁ w₂ + ioOverhead d inRegs.length outRegs.length
  let lower (t' : CoupledState cert.Seed D.State (Data (randBidirRegs r_ds C a))) :
      CoupledState cert.Seed D.State (Data r_ds) :=
    ⟨t'.seed, t'.state, updateFromLanes r_ds d inRegs t'.data.regs
      (fixedDecode r_ds d base S w₁ w₂ t'.data)⟩
  let ν := ν'.map lower
  have hlow (t' : _) (ht' : t' ∈ ν'.support) : cert.rep t'.seed t'.state (lower t').data ∧
      cert.potential t'.seed (lower t').data =
        cert.potential t'.seed (fixedDecode r_ds d base S w₁ w₂ t'.data) ∧
      ∀ i ∈ inRegs, Fits w₁ (t'.data.regs (lane r_ds d i)) := by
    obtain ⟨hv, hr, harg⟩ := hsupp' t' ht'
    have hfi := laneArgMatch_fits harg (cert.arguments_fit o hv) hin_only
    obtain ⟨hreg, hbdd⟩ := updateFromLanes_frame_bounded hin_only hfi (cert.bounded hr.2.2)
    exact ⟨cert.rep_supported hreg (fun _ _ => rfl) hbdd hr.2.2,
      cert.potential_supported hreg (fun _ _ => rfl) hr.2.2, hfi⟩
  obtain ⟨μ_step, T_step, hstep, hseed, hsingle, hamort⟩ := hstep_rb o ν
    (fun hs => let ⟨s, h⟩ := hsingle' hs; ⟨s, fun _ ht => by supp_cases ht [ν]; exact h _ ‹_›⟩)
    (fun θ => by simpa [ν, PMF.map_comp, Function.comp_def] using hseed' θ)
    (fun _ ht => by
      supp_cases ht [ν] with ⟨t', ht', rfl⟩
      exact ⟨(hsupp' t' ht').1, (hlow t' ht').1, laneArgMatch_update (hsupp' t' ht').2.2 hin_cov _⟩)
  let decCS (q : CoupledState cert.Seed D.State (Data (randBidirRegs r_ds C a))) :
      CoupledState cert.Seed D.State (Data r_ds) :=
    ⟨q.seed, q.state, fixedDecode r_ds d base S w₁ w₂ q.data⟩
  let build (t' : _) (ht' : t' ∈ ν'.support) :=
    pullbackFixedBody inRegs outRegs CoupledState.data (fun q z => ⟨q.seed, q.state, z⟩)
      decCS CoupledState.data (fun ⟨_, _, _⟩ _ h => by simpa [decCS] using h.symm) (fun _ _ => rfl)
      hw₂ hC hfit_end hlf_code (hsupp' t' ht').2.1.1 (hsupp' t' ht').2.1.2.1 (hlow t' ht').2.2
      (hstep (lower t') ((PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩)).1
  let μ' t' := if ht' : t' ∈ ν'.support then (build t' ht').choose else PMF.pure t'
  have hμ_low {t'} (ht' : t' ∈ ν'.support) : (μ' t').map decCS = μ_step (lower t') := by
    simpa only [μ', ht', ↓reduceDIte] using (build t' ht').choose_spec.1
  refine ⟨μ', fun t' => (F : ℝ≥0∞) * T_step (lower t') + (ov : ℝ≥0∞),
    fun t' ht' => ?_, fun θ' => ?_, fun hs => ?_, ?_⟩
  · obtain ⟨_, hcd, hsupp_q⟩ := (build t' ht').choose_spec
    have hhq := (hstep (lower t') ((PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩)).2
    refine ⟨hcd.congr_dist (by simp only [μ', ht', ↓reduceDIte]) le_rfl, fun q' hq' => ?_⟩
    simp only [μ', ht', ↓reduceDIte] at hq'
    obtain ⟨q, hqm, hdeq, hfg, hzb, hmod_z, hrel_z, hout_z⟩ := hsupp_q q' hq'
    obtain ⟨res, hst, hdec, hrep_q, hfit_q⟩ := hhq q hqm
    have hout_fit : ∀ i ∈ outRegs, Fits w₂ (q.data.regs i) := fun i hi =>
      (le_or_gt w₁ w₂).elim (fun h => ((cert.bounded hrep_q).1 i).mono h) fun h => hfit_q h i hi
    exact ⟨res, congrArg CoupledState.state hdeq.symm ▸ hst,
      (laneDecode_eq hout_cov hout_z hout_fit).trans hdec,
      ⟨hzb, hrel_z, congrArg CoupledState.seed hdeq.symm ▸
        congrArg CoupledState.state hdeq.symm ▸ hfg ▸ hrep_q⟩, hmod_z⟩
  · have heq : (ν'.bind μ').map CoupledState.seed = (ν.bind μ_step).map CoupledState.seed := by
      rw [PMF.bind_map, PMF.map_bind, PMF.map_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support ν' _ _ fun t' ht' => ?_
      dsimp only [Function.comp_apply]
      rw [← hμ_low ht', PMF.map_comp]
      rfl
    exact heq ▸ hseed θ'
  · obtain ⟨s', hs'⟩ := hsingle hs
    exact ⟨s', fun q' hq' => by
      supp_cases hq' with ⟨t', ht', hqt'⟩
      exact hs' (decCS q') <| (PMF.mem_support_bind_iff ..).mpr
        ⟨lower t', (PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩,
          hμ_low ht' ▸ (PMF.mem_support_map_iff ..).mpr ⟨q', hqt', rfl⟩⟩⟩
  · have hstep_eq := Cslib.Probability.PMF.tsum_mul_congr_support ν' fun t' ht' =>
      let h1 : (∑' q', μ' t' q' *
          ((F * cert.potential q'.seed (fixedDecode r_ds d base S w₁ w₂ q'.data) : ℕ) : ℝ≥0∞)) =
          (F : ℝ≥0∞) * ∑' q, μ_step (lower t') q * (cert.potential q.seed q.data : ℝ≥0∞) := by
        rw [← hμ_low ht', Cslib.Probability.PMF.tsum_map_mul]
        simpa [Nat.cast_mul, decCS] using Cslib.Probability.PMF.tsum_mul_affine (μ' t')
          (fun q' => (cert.potential q'.seed (fixedDecode r_ds d base S w₁ w₂ q'.data) : ℕ))
          (F : ℝ≥0∞) 0
      (congrArg _ h1).trans ((add_right_comm ((F : ℝ≥0∞) * T_step (lower t')) _ _).trans
        (congrArg (· + (ov : ℝ≥0∞)) (mul_add ..).symm))
    rw [hstep_eq, Cslib.Probability.PMF.tsum_mul_affine ν' _ (F : ℝ≥0∞) (ov : ℝ≥0∞),
      ← Cslib.Probability.PMF.tsum_map_mul (p := ν') (g := lower)
        (k := fun t => T_step t + ∑' q, μ_step t q * (cert.potential q.seed q.data : ℝ≥0∞))]
    refine (add_le_add_left (mul_le_mul_right hamort (F : ℝ≥0∞)) (ov : ℝ≥0∞)).trans_eq ?_
    rw [Cslib.Probability.PMF.tsum_map_mul (p := ν') (g := lower),
      ← Cslib.Probability.PMF.tsum_mul_affine]
    exact Cslib.Probability.PMF.tsum_mul_congr_support ν' fun t' ht' => by
      simp only [ov, d, lower, (hlow t' ht').2.1, Nat.cast_add, Nat.cast_mul]
      ring

/-- Uniform wrapper lifting a `Randomized.StateTransitionImpl` (at `srcBase = 0`) bidirectionally
from `w₁` to `w₂` (`2 ≤ w₂`, `w₁ ≤ C * w₂`, arbitrary oversampling exponent `a : ℕ`) over
`Basis.exact` at tight packed capacity `packedWords cert.space w₁ w₂`, preserving `Seed`,
`seedLaw`, `seedSlack`, and `singleState` verbatim. The compiled `SubroutineCode`
(`adjustRandSubroutineCode isExact C a P inRegs outRegs`) is completely independent of
`(w₁, w₂, base, cert.space)` and reads `w₁` from its trailing initialization parameter register
`subWidthReg` (`Fin.snoc params w₁`). `Fits w₂ w₁` is implicit for non-vacuity. Requires
`hspan_acc : SpanAccessHyp P w₁ params` and caller-supplied finite-depth `HasExecRandBounded`
witnesses `hsetup_rb`/`hstep_rb` in place of `cert.setup_exec`/`cert.step_exec` (excluding
unbounded-depth `ExecCodeDist.loop_geometric` runs in both regimes; `IsLoopUntilFree` is required
only when `w₂ < w₁`, tracked under `#13297`). Compose with
`Randomized.StateTransitionImpl.bindLastInitParam` to eliminate `w₁` via a write-free 2-register
width rule, and use `.toStandard` to lift to `Basis.standard`. -/
@[expose] noncomputable def adjustRandStateTransition {isExact : Bool}
    {C a r_ds k_init base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Randomized.StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit_end : Fits w₂ (base + packedWords cert.space w₁ w₂))
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_frontier : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {s} (o), D.valid s o → ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hlf_init : w₂ < w₁ → IsLoopUntilFree P.initSetup)
    (hlf_code : w₂ < w₁ → IsLoopUntilFree P.code)
    (hspan_acc : SpanAccessHyp P w₁ params)
    (hsetup_rb : RandStateSetupHyp cert) (hstep_rb : RandStateStepHyp cert w₂ outRegs) :
    Randomized.StateTransitionImpl
      (adjustRandSubroutineCode isExact C a P inRegs outRegs)
      D w₂ base (Fin.snoc params w₁) s₀ where
  Seed := cert.Seed
  seedLaw := cert.seedLaw
  seedSlack := cert.seedSlack
  seedSlack_ne_top := cert.seedSlack_ne_top
  space := packedWords cert.space w₁ w₂
  spanTime := detStepFactor (oversampleCap C a) w₁ w₂ (maxConstBits P.allocSpan) * cert.spanTime +
    uniformSpanOverhead r_ds (oversampleCap C a) k_init w₁ w₂
  setupTime := (randStepFactor C a w₁ w₂ (maxConstBits P.initSetup) : ℝ≥0∞) * cert.setupTime +
    ((detStepFactor (oversampleCap C a) w₁ w₂ (maxConstBits P.allocSpan) * cert.spanTime +
      randSetupOverhead r_ds C a k_init w₁ w₂ : ℕ) : ℝ≥0∞)
  initPotential := randStepFactor C a w₁ w₂ (maxConstBits P.code) * cert.initPotential
  charge s o := randStepFactor C a w₁ w₂ (maxConstBits P.code) * cert.charge s o +
    (randBodyOverhead r_ds C a w₁ w₂ + ioOverhead (3 * oversampleCap C a) inRegs.length
      outRegs.length)
  rep θ := fixedRep r_ds (3 * oversampleCap C a) base cert.space w₁ w₂ (cert.rep θ)
  potential θ z := randStepFactor C a w₁ w₂ (maxConstBits P.code) *
    cert.potential θ (fixedDecode r_ds (3 * oversampleCap C a) base cert.space w₁ w₂ z)
  encode := laneEncode r_ds (3 * oversampleCap C a) cert.encode
  argMatch := laneArgMatch r_ds (3 * oversampleCap C a) w₁ P.input cert.encode cert.argMatch
  decode := laneDecode r_ds (3 * oversampleCap C a) outRegs cert.decode
  singleState := cert.singleState
  bounded hr := hr.1
  arguments_fit o hv _ hq := laneEncode_fit (fun i hi =>
    (le_or_gt w₁ w₂).elim (fun h => (cert.arguments_fit o hv i hi).mono h)
      fun h => hin_fit_w₂ h o hv i hi) hq
  encode_matches := laneEncode_matches cert.encode_matches
  rep_supported := fixedRep_supported (by omega)
  potential_supported hreg hmem _ :=
    congrArg (fun d => randStepFactor C a w₁ w₂ (maxConstBits P.code) * cert.potential _ d)
      (fixedDecode_congr (by omega) hreg hmem)
  clear_nodup := subClear_nodup r_ds (3 * oversampleCap C a)
  params_not_clear := subParams_not_clear P.initParams
  incCur_eval := subIncCur_eval
  span_exec hx hfr hpar :=
    let ⟨x₁, he, hrest⟩ := uniformAllocSpan_exec (cap := oversampleCap C a) P hw₂
      (cap_mul_le (a := a) hC) hfit_end hparams_w₁ hpar_frontier
      (fun hx' hfr' hp' => by simpa using cert.span_exec hx' hfr' hp') hspan_acc hx hfr hpar
    ⟨x₁, he.toExecWithin, hrest⟩
  setup_exec hx₂ hb₂ _ hpar₂ hz₂ := by
    obtain ⟨ν₀', hex, hseed, hsupp⟩ := randSub_setup_execBounded cert inRegs outRegs hw₂ hC
      hfit_end hparams_w₁ hpar_frontier hlf_init hspan_acc hsetup_rb hx₂ hb₂ hpar₂ hz₂
    exact ⟨ν₀', hex.toExecCodeDist, hseed, hsupp⟩
  step_exec o ν' hsingle hseed hsupp := by
    obtain ⟨μ', T', hstep, hseed', hsingle', hamort⟩ := randSub_step_execBounded cert inRegs outRegs
      hw₂ hC hfit_end.le hin_cov hin_only hout_cov hlf_code hstep_rb o ν' hsingle hseed hsupp
    exact ⟨μ', T', fun t ht => ⟨(hstep t ht).1.toExecCodeDist, (hstep t ht).2⟩, hseed', hsingle',
      hamort⟩

/-- Runtime-`w₁` wrapper composing `adjustRandStateTransition` with
`RegisterReduce.reduceRandStateTransition` on a source-indexed `SubroutineLayout` plus a physical
width parameter register `pWidth` and caller-supplied write-free `r_phys`-register span routine
`srcSpacePhys` (`PhysSrcSpanHyp`; the reduced outer `allocSpan` wraps `srcSpacePhys` with
`packedEndReg` rather than compiling `P.allocSpan`), collapsing persistent register state to
`L.pBase` at capacity `packedWords cert.space w₁ w₂ + (randBidirRegs r_ds C a + 1)` and tight
`spanTime = srcSpanTime + 22`. Relative to parameter-independent `srcSpacePhys`, the compiled
`SubroutineCode` is independent of `(w₁, w₂, base, cert.space)`. `Fits w₂ w₁` is implicit for
non-vacuity. Requires `hspan_acc : SpanAccessHyp P w₁ params` and finite-depth
`HasExecRandBounded` witnesses `hsetup_rb`/`hstep_rb` in place of `cert.setup_exec`/`cert.step_exec`
(excluding unbounded-depth `ExecCodeDist.loop_geometric` runs in both regimes; `IsLoopUntilFree` is
required only when `w₂ < w₁`, tracked under `#13297`). -/
noncomputable abbrev adjustAndReduceRandStateTransition {isExact : Bool}
    {C a r_ds k_init r_phys base w₁ w₂ srcSpanTime : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Randomized.StateTransitionImpl P D w₁ 0 params s₀)
    (L : SubroutineLayout r_ds k_init r_phys) (pWidth : Fin r_phys)
    (hpw_clear : pWidth ∉ [L.pCur, L.p0, L.p1]) (hpw_fr : pWidth ≠ L.pFrontier)
    (srcSpacePhys : Code .exact r_phys)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit_total : Fits w₂ (base + (packedWords cert.space w₁ w₂ + (randBidirRegs r_ds C a + 1))))
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_inj : ∀ j₁ j₂, P.initParams j₁ = P.initParams j₂ → params j₁ = params j₂)
    (hpar_fr0 : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hsrcSpan : PhysSrcSpanHyp L.pBase L.pFrontier (Fin.snoc L.initPhys pWidth) srcSpacePhys w₂
      base cert.space srcSpanTime (Fin.snoc params w₁))
    (hin_cov : ∀ i, P.input i = true → ∃ p ∈ L.inPairs, p.2 = i)
    (hin_only : ∀ p ∈ L.inPairs, P.input p.2 = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {s} (o), D.valid s o → ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ p ∈ L.outPairs, r₁ p.1 = r₂ p.1) →
      cert.decode o r₁ = cert.decode o r₂)
    (hlf_init : w₂ < w₁ → IsLoopUntilFree P.initSetup)
    (hlf_code : w₂ < w₁ → IsLoopUntilFree P.code)
    (hspan_acc : SpanAccessHyp P w₁ params)
    (hsetup_rb : RandStateSetupHyp cert)
    (hstep_rb : RandStateStepHyp cert w₂ (L.outPairs.map Prod.fst)) :=
  let d := 3 * oversampleCap C a
  let inRegs := L.inPairs.map Prod.snd
  let outRegs := L.outPairs.map Prod.fst
  let packed := packedWords cert.space w₁ w₂
  let hfit_end : Fits w₂ (base + packed) := by fits
  let hin_cov' := laneInput_cov_map hin_cov
  let hin_only' := laneInput_only_map hin_only
  let hout_cov' : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂ := fun o _ _ h =>
    hout_cov o _ _ fun p hp => h p.1 (List.mem_map_of_mem hp)
  let C_adj := adjustRandStateTransition cert inRegs outRegs hw₂ hC hfit_end hparams_w₁
    hpar_fr0 hin_cov' hin_only' hin_fit_w₂ hout_cov' hlf_init hlf_code hspan_acc hsetup_rb hstep_rb
  let L' := liftSubroutineLayoutUniform d L pWidth hpw_clear hpw_fr
  reduceRandStateTransition (L_addr := base + packed) exactAdditiveSimExact arity_le_two_exact
    C_adj L' (uniformAllocSpanPhys L' srcSpacePhys)
    (laneArgMatch_of_inPairs cert.encode_matches hin_cov)
    (laneInput_lift_only hin_only)
    (fun o _ _ h => laneDecode_congr_outPairs cert.decode o h)
    (subInitParamsCompat hpar_inj rfl rfl rfl)
    (FitsLayout.of_bound (base := base) (by omega) (by fits) (by
      rw [fits_iff] at hfit_total
      omega))
    hfit_total (spanTimePhys := srcSpanTime + 20)
    (fun hx hfr hpar => uniformAllocSpanPhys_exec L' srcSpacePhys (by omega) hfit_end hsrcSpan hx
      hfr hpar)
    (fun hx₂ hb₂ _ hpar₂ hz₂ => by
      exact randSub_setup_execBounded cert inRegs outRegs hw₂ hC hfit_end hparams_w₁
        hpar_fr0 hlf_init hspan_acc hsetup_rb hx₂ hb₂ hpar₂ hz₂)
    (fun o ν' hs hse hsu => by
      exact randSub_step_execBounded cert inRegs outRegs hw₂ hC hfit_end.le hin_cov' hin_only'
        hout_cov' hlf_code hstep_rb o ν' hs hse hsu)

private theorem randSub_setup_execBounded_withWidthRule {isExact : Bool}
    {C a r_ds k_init base w₁ w₂ T_w : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Randomized.StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds)) (initW : Code .exact 2)
    (hreg : IsRegOnlyCode initW) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hinitW : ∀ x : Data 2, x.Bounded w₂ → ∃ y, ExecWithin w₂ initW x y T_w ∧ y.regs 0 = w₁)
    (hfit_end : Fits w₂ (base + packedWords cert.space w₁ w₂))
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_fr0 : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hlf_init : w₂ < w₁ → IsLoopUntilFree P.initSetup)
    (hspan_acc : SpanAccessHyp P w₁ params)
    (hsetup_rb : RandStateSetupHyp cert)
    {x₂ : Data (randBidirRegs r_ds C a)} (hx₂ : x₂.Bounded w₂)
    (hb₂ : x₂.regs (subBaseReg r_ds (3 * oversampleCap C a)) = base)
    (hfr₂ : x₂.regs (subFrontierReg r_ds (3 * oversampleCap C a)) =
      base + packedWords cert.space w₁ w₂)
    (hpar₂ : ∀ j, x₂.regs (((adjustRandSubroutineCode isExact C a P inRegs
      outRegs).bindLastInitParam initW).initParams j) = params j)
    (hz₂ : ∀ k ∈ (Block.mk base (packedWords cert.space w₁ w₂)).footprint, x₂.mem k = 0) :
    let d := 3 * oversampleCap C a
    let S := cert.space
    let F := randStepFactor C a w₁ w₂ (maxConstBits P.code)
    let P' := (adjustRandSubroutineCode isExact C a P inRegs outRegs).bindLastInitParam initW
    ∃ ν₀' : PMF (cert.Seed × Data (randBidirRegs r_ds C a)),
      ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂) P'.initSetup x₂ (ν₀'.map Prod.snd)
        ((T_w : ℝ≥0∞) +
          ((randStepFactor C a w₁ w₂ (maxConstBits P.initSetup) : ℝ≥0∞) * cert.setupTime +
            ((detStepFactor (oversampleCap C a) w₁ w₂ (maxConstBits P.allocSpan) * cert.spanTime +
              randSetupOverhead r_ds C a k_init w₁ w₂ : ℕ) : ℝ≥0∞))) ∧
      (∀ θ, (ν₀'.map Prod.fst) θ ≤ cert.seedSlack * cert.seedLaw θ) ∧
      ∀ p ∈ ν₀'.support, p.2.regs (subFrontierReg r_ds d) = base + packedWords S w₁ w₂ ∧
        fixedRep r_ds d base S w₁ w₂ (cert.rep p.1) s₀ p.2 ∧
        F * cert.potential p.1 (fixedDecode r_ds d base S w₁ w₂ p.2) ≤ F * cert.initPotential ∧
        Modifies (Block.mk base (packedWords S w₁ w₂)).footprint x₂.mem p.2.mem := by
  obtain ⟨x', hx', hx'b, hm', hb', _, hpar', hz'⟩ :=
    adjustSubroutineCodeWith_bindLastInitParam_setup_args_bounded hreg hinitW hx₂ hb₂ hfr₂ hpar₂ hz₂
  obtain ⟨ν₀', hex, hseed, hsupp⟩ := randSub_setup_execBounded cert inRegs outRegs hw₂ hC
    hfit_end hparams_w₁ hpar_fr0 hlf_init hspan_acc hsetup_rb hx'b hb' hpar' hz'
  exact ⟨ν₀', (ExecCodeDistBounded.of_execBounded hx').seq_pure hex, hseed, fun p hp =>
    let ⟨hfrp, hrep, hpot, hmod⟩ := hsupp p hp; ⟨hfrp, hrep, hpot, hm' ▸ hmod⟩⟩

/-- Width-rule wrapper composing `Randomized.StateTransitionImpl.bindLastInitParam` +
`adjustRandStateTransition` with `RegisterReduce.reduceRandStateTransition` on a `k_init`-parameter
`SubroutineLayout` (compatible with the minimum `r_phys = 5`, without needing a 6th physical width
register). Takes a caller-supplied register-only 2-register width rule `initW` (`hinitW`) and
write-free `r_phys`-register span routine `srcSpacePhys` (`PhysSrcSpanHyp`; the reduced outer
`allocSpan` wraps `srcSpacePhys` with `packedEndWithWidthRule` rather than compiling `P.allocSpan`),
giving tight `spanTime = srcSpanTime + (T_w + 19) + 2`. Relative to parameter-independent `initW`
and `srcSpacePhys`, the compiled `SubroutineCode` is independent of `(w₁, w₂, base, cert.space)`.
`Fits w₂ w₁` is implicit for non-vacuity. Requires `hspan_acc : SpanAccessHyp P w₁ params` and
finite-depth `HasExecRandBounded` witnesses `hsetup_rb`/`hstep_rb` in place of
`cert.setup_exec`/`cert.step_exec` (excluding unbounded-depth `ExecCodeDist.loop_geometric` runs in
both regimes; `IsLoopUntilFree` is required only when `w₂ < w₁`, tracked under `#13297`). -/
noncomputable abbrev adjustAndReduceRandStateTransitionWithWidthRule {isExact : Bool}
    {C a r_ds k_init r_phys base w₁ w₂ srcSpanTime T_w : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Randomized.StateTransitionImpl P D w₁ 0 params s₀)
    (L : SubroutineLayout r_ds k_init r_phys) (initW : Code .exact 2)
    (srcSpacePhys : Code .exact r_phys)
    (hreg : IsRegOnlyCode initW) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hinitW : ∀ x : Data 2, x.Bounded w₂ → ∃ y, ExecWithin w₂ initW x y T_w ∧ y.regs 0 = w₁)
    (hfit_total : Fits w₂ (base + (packedWords cert.space w₁ w₂ + (randBidirRegs r_ds C a + 1))))
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_inj : ∀ j₁ j₂, P.initParams j₁ = P.initParams j₂ → params j₁ = params j₂)
    (hpar_fr0 : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hsrcSpan : PhysSrcSpanHyp L.pBase L.pFrontier L.initPhys srcSpacePhys w₂ base cert.space
      srcSpanTime params)
    (hin_cov : ∀ i, P.input i = true → ∃ p ∈ L.inPairs, p.2 = i)
    (hin_only : ∀ p ∈ L.inPairs, P.input p.2 = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {s} (o), D.valid s o → ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ p ∈ L.outPairs, r₁ p.1 = r₂ p.1) →
      cert.decode o r₁ = cert.decode o r₂)
    (hlf_init : w₂ < w₁ → IsLoopUntilFree P.initSetup)
    (hlf_code : w₂ < w₁ → IsLoopUntilFree P.code)
    (hspan_acc : SpanAccessHyp P w₁ params)
    (hsetup_rb : RandStateSetupHyp cert)
    (hstep_rb : RandStateStepHyp cert w₂ (L.outPairs.map Prod.fst)) :=
  let d := 3 * oversampleCap C a
  let inRegs := L.inPairs.map Prod.snd
  let outRegs := L.outPairs.map Prod.fst
  let packed := packedWords cert.space w₁ w₂
  let hfit_end : Fits w₂ (base + packed) := by fits
  let hin_cov' := laneInput_cov_map hin_cov
  let hin_only' := laneInput_only_map hin_only
  let hout_cov' : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂ := fun o _ _ h =>
    hout_cov o _ _ fun p hp => h p.1 (List.mem_map_of_mem hp)
  let hdisj := subWidthReg_disjoint r_ds d
  let C_bind := (adjustRandStateTransition cert inRegs outRegs hw₂ hC hfit_end hparams_w₁
      hpar_fr0 hin_cov' hin_only' hin_fit_w₂ hout_cov' hlf_init hlf_code hspan_acc hsetup_rb
      hstep_rb).bindLastInitParam
    initW (fun x hx => let ⟨y, hy, hy0⟩ := hinitW x hx
      ⟨y, hy, execWithin_mem_eq_of_isRegOnlyCode hreg hy, hy0⟩)
    (by simpa only [adjustRandSubroutineCode, adjustSubroutineCodeWith, uniformInitParams,
      Fin.snoc_last] using hdisj.1)
    (by simpa only [adjustRandSubroutineCode, adjustSubroutineCodeWith, uniformInitParams,
      Fin.snoc_last] using hdisj.2.1)
    (fun j => by simpa only [adjustRandSubroutineCode, adjustSubroutineCodeWith, uniformInitParams,
      Fin.snoc_last, Fin.snoc_castSucc] using hdisj.2.2 (P.initParams j))
  let L' := liftSubroutineLayout d L
  reduceRandStateTransition (L_addr := base + packed) exactAdditiveSimExact arity_le_two_exact
    C_bind L' (uniformAllocSpanPhysWithWidthRule L' initW srcSpacePhys)
    (laneArgMatch_of_inPairs cert.encode_matches hin_cov)
    (laneInput_lift_only hin_only)
    (fun o _ _ h => laneDecode_congr_outPairs cert.decode o h)
    ((subInitParamsCompat (w₁ := w₁) hpar_inj rfl rfl rfl).bindLastInitParam initW)
    (FitsLayout.of_bound (base := base) (by omega) (by fits) (by
      rw [fits_iff] at hfit_total
      omega))
    hfit_total (spanTimePhys := srcSpanTime + (T_w + 19))
    (fun hx hfr hpar => uniformAllocSpanPhysWithWidthRule_exec L' initW srcSpacePhys hreg
      (by omega) hinitW hfit_end hsrcSpan hx hfr hpar)
    (fun hx₂ hb₂ hfr₂ hpar₂ hz₂ => by
      exact randSub_setup_execBounded_withWidthRule cert inRegs outRegs initW hreg hw₂ hC hinitW
        hfit_end hparams_w₁ hpar_fr0 hlf_init hspan_acc hsetup_rb hx₂ hb₂ hfr₂ hpar₂ hz₂)
    (fun o ν' hs hse hsu => by
      exact randSub_step_execBounded cert inRegs outRegs hw₂ hC hfit_end.le hin_cov' hin_only'
        hout_cov' hlf_code hstep_rb o ν' hs hse hsu)

/-! ## §3. Uniform `Randomized.ObliviousSequenceImpl` -/

/-- Multi-operation execution relation instantiating `Randomized.ExecStepsBy` with finite-depth
`HasExecRandBounded w S`. -/
abbrev ExecStepsRandBounded {B : Basis} {r_ds k_init : ℕ}
    (P : SubroutineCode B r_ds k_init) (S_spec : DataStructure.ObliviousSequenceSpec.{u, v})
    (Latent : Type z) (w S_mem srcBase space : ℕ) (encode : S_spec.Op → Fin r_ds → ℕ)
    (decode : (o : S_spec.Op) → (Fin r_ds → ℕ) → Option (S_spec.Result o)) :
    List S_spec.Op → PMF (SeqOutcome Latent S_spec.Result (Data r_ds)) →
      PMF (SeqOutcome Latent S_spec.Result (Data r_ds)) → ℝ≥0∞ → Prop :=
  ExecStepsBy (HasExecRandBounded w S_mem) P S_spec Latent w srcBase space encode decode

open scoped Classical in
/-- Restrict `decode` to register files whose output is preserved after masking to `outRegs` and
saturating each listed register to `2 ^ w₂ - 1`. Used per reachable post-state in
`OblivStepsHyp` so total decoders and register-independent operations need no global width bound. -/
noncomputable abbrev saturatingDecode {O : Type u} {Result : O → Type v} {r : ℕ}
    (w₂ : ℕ) (outRegs : List (Fin r))
    (decode : (o : O) → (Fin r → ℕ) → Option (Result o))
    (o : O) (regs : Fin r → ℕ) : Option (Result o) :=
  if decode o (fun i => if i ∈ outRegs then min (regs i) (2 ^ w₂ - 1) else 0) = decode o regs then
    decode o regs
  else none

/-- Finite-depth `HasExecRandBounded` setup witness consumed by `adjustObliviousSequence` and
`adjustAndReduceObliviousSequence` (in place of `cert.setup_exec`). -/
abbrev OblivSetupHyp {B : Basis} {r_ds k_init w₁ : ℕ}
    {P : SubroutineCode B r_ds k_init} {S_spec : DataStructure.ObliviousSequenceSpec.{u, v}}
    {params : Fin k_init → ℕ}
    (cert : Randomized.ObliviousSequenceImpl.{u, v, z} P S_spec w₁ 0 params) : Prop :=
  ∀ {x₁ : Data r_ds},
    x₁.Bounded w₁ → x₁.regs P.baseReg = 0 → x₁.regs P.frontierReg = cert.space →
    (∀ j, x₁.regs (P.initParams j) = params j) →
    (∀ k ∈ (Block.mk 0 cert.space).footprint, x₁.mem k = 0) →
    ∃ ν₀ : PMF (LatentState cert.Latent (Data r_ds)),
      HasExecRandBounded w₁ cert.space P.initSetup x₁ (ν₀.map LatentState.data) cert.setupTime ∧
      (∀ t ∈ ν₀.support, t.data.regs P.frontierReg = cert.space) ∧ cert.initInv ν₀

/-- Finite-depth `ExecStepsRandBounded` sequence witness consumed by `adjustObliviousSequence` and
`adjustAndReduceObliviousSequence` (in place of `cert.steps_exec`), delegating to
`ObliviousSequenceImpl.HasStepsBy` and checking output preservation after masking to `outRegs` and
saturating to `w₂` bits only on reached post-states via `saturatingDecode`. -/
abbrev OblivStepsHyp {B : Basis} {r_ds k_init w₁ : ℕ}
    {P : SubroutineCode B r_ds k_init} {S_spec : DataStructure.ObliviousSequenceSpec.{u, v}}
    {params : Fin k_init → ℕ}
    (cert : Randomized.ObliviousSequenceImpl.{u, v, z} P S_spec w₁ 0 params)
    (w₂ : ℕ) (outRegs : List (Fin r_ds)) : Prop :=
  cert.HasStepsBy (ExecStepsRandBounded P S_spec cert.Latent w₁ cert.space 0
    cert.space cert.encode (saturatingDecode w₂ outRegs cert.decode))

private theorem lift_execStepsRand {isExact : Bool}
    {C a r_ds k_init base space w₁ w₂ : ℕ}
    {S_spec : DataStructure.ObliviousSequenceSpec.{u, v}} {Latent : Type z}
    (P : SubroutineCode (wordBasis isExact) r_ds k_init) (inRegs outRegs : List (Fin r_ds))
    (encode : S_spec.Op → Fin r_ds → ℕ)
    (decode : (o : S_spec.Op) → (Fin r_ds → ℕ) → Option (S_spec.Result o))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit_end : base + packedWords space w₁ w₂ ≤ 2 ^ w₂)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hlf_code : w₂ < w₁ → IsLoopUntilFree P.code)
    {ops : List S_spec.Op} {ν ν_final : PMF (SeqOutcome Latent S_spec.Result (Data r_ds))}
    {T_ops : ℝ≥0∞}
    (hin_fit_w₂ : w₂ < w₁ → ∀ o ∈ ops, ∀ i, P.input i = true → Fits w₂ (encode o i))
    (hex : ExecStepsRandBounded P S_spec Latent w₁ space 0 space encode
      (saturatingDecode w₂ outRegs decode) ops ν ν_final T_ops)
    {ν' : PMF (SeqOutcome Latent S_spec.Result (Data (randBidirRegs r_ds C a)))}
    (hmap : ν'.map (fun t' => (⟨t'.latent,
        fixedDecode r_ds (3 * oversampleCap C a) base space w₁ w₂ t'.data,
        t'.transcript⟩ : SeqOutcome Latent S_spec.Result (Data r_ds))) = ν)
    (hsupp' : ∀ t' ∈ ν'.support, t'.data.Bounded w₂ ∧
      MultiRel r_ds (3 * oversampleCap C a) base space w₁ w₂
        (fixedDecode r_ds (3 * oversampleCap C a) base space w₁ w₂ t'.data)
        (t'.data.comap (Fin.castAdd r_ds))) :
    let d := 3 * oversampleCap C a
    let ov := randBodyOverhead r_ds C a w₁ w₂ + ioOverhead d inRegs.length outRegs.length
    let P' := adjustRandSubroutineCode isExact C a P inRegs outRegs
    ∃ (ν_final' : PMF (SeqOutcome Latent S_spec.Result (Data (randBidirRegs r_ds C a))))
      (T_ops' : ℝ≥0∞),
      ExecStepsBounded P' S_spec Latent w₂ (base + packedWords space w₁ w₂) base
        (packedWords space w₁ w₂) (laneEncode r_ds d encode)
        (laneDecode r_ds d outRegs decode) ops ν' ν_final' T_ops' ∧
      ν_final'.map SeqOutcome.transcript = ν_final.map SeqOutcome.transcript ∧
      T_ops' = (randStepFactor C a w₁ w₂ (maxConstBits P.code) : ℝ≥0∞) * T_ops +
        ((ops.length * ov : ℕ) : ℝ≥0∞) := by
  classical
  set d := 3 * oversampleCap C a
  set F := randStepFactor C a w₁ w₂ (maxConstBits P.code)
  set ov := randBodyOverhead r_ds C a w₁ w₂ + ioOverhead d inRegs.length outRegs.length
  set P' := adjustRandSubroutineCode isExact C a P inRegs outRegs
  let lowerS (t' : SeqOutcome Latent S_spec.Result (Data (randBidirRegs r_ds C a))) :
      SeqOutcome Latent S_spec.Result (Data r_ds) :=
    ⟨t'.latent, fixedDecode r_ds d base space w₁ w₂ t'.data, t'.transcript⟩
  induction hex generalizing ν' with
  | nil _ => exact ⟨ν', 0, .nil ν', by rw [← hmap, PMF.map_comp]; rfl, by simp⟩
  | @cons o rest ν_cur ν_end μ_step T_step T_rest hstep _ ih =>
    let decSt (q : StepOutcome Latent (S_spec.Result o) (Data (randBidirRegs r_ds C a))) :
        StepOutcome Latent (S_spec.Result o) (Data r_ds) :=
      ⟨q.latent, fixedDecode r_ds d base space w₁ w₂ q.data, q.result⟩
    have hts (t' : _) (ht' : t' ∈ ν'.support) :=
      hstep (lowerS t') (hmap ▸ (PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩)
    have ho_fit (t' : _) (ht' : t' ∈ ν'.support) : ∀ i, P.input i = true → Fits w₂ (encode o i) :=
      fun i hi => (le_or_gt w₁ w₂).elim (fun h => ((hts t' ht').2.1 i hi).mono h)
        fun h => hin_fit_w₂ h o List.mem_cons_self i hi
    have hprep (t' : _) (ht' : t' ∈ ν'.support) :=
      prepare_lane_spec hin_cov hin_only o (hsupp' t' ht').1 (hsupp' t' ht').2 (ho_fit t' ht')
    have hprep_dec {t'} (ht' : t' ∈ ν'.support) := fixedDecode_eq (hprep t' ht').2.1
      fun k hk => by simp [fixedDecode, show ¬k < space by omega]
    let build t' (ht' : t' ∈ ν'.support) :=
      pullbackFixedBody inRegs outRegs StepOutcome.data (fun q z => ⟨q.latent, z, q.result⟩)
        decSt StepOutcome.data (fun ⟨_, _, _⟩ _ h => by simpa [decSt] using h.symm) (fun _ _ => rfl)
        hw₂ hC hfit_end hlf_code (hprep t' ht').1 (hprep_dec ht' ▸ (hprep t' ht').2.1)
        (fun i hi => by
          simpa [Data.prepare, hin_only i hi] using (hts t' ht').2.1 i (hin_only i hi))
        (by rw [hprep_dec ht', (hprep t' ht').2.2]; exact (hts t' ht').2.2.2.1)
    let μ' t' := if ht' : t' ∈ ν'.support then (build t' ht').choose
      else PMF.pure ⟨t'.latent, t'.data, ((μ_step (lowerS t')).support_nonempty.choose).result⟩
    have hstep' (t' : _) (ht' : t' ∈ ν'.support) : (t'.data.Bounded w₂ ∧
        (∀ q, P'.input q = true → Fits w₂ (laneEncode r_ds d encode o q)) ∧
        (P'.prepare (laneEncode r_ds d encode) o t'.data).Bounded w₂ ∧
        ExecCodeDistBounded w₂ (base + packedWords space w₁ w₂) P'.code
          (P'.prepare (laneEncode r_ds d encode) o t'.data) ((μ' t').map StepOutcome.data)
          ((F : ℝ≥0∞) * T_step (lowerS t') + (ov : ℝ≥0∞))) ∧
        ∀ q' ∈ (μ' t').support, q'.data.Bounded w₂ ∧
          laneDecode r_ds d outRegs decode o q'.data.regs = some q'.result ∧
          Modifies (Block.mk base (packedWords space w₁ w₂)).footprint t'.data.mem q'.data.mem ∧
          MultiRel r_ds d base space w₁ w₂ (fixedDecode r_ds d base space w₁ w₂ q'.data)
            (q'.data.comap (Fin.castAdd r_ds)) := by
      obtain ⟨_, hcd, hsq⟩ := (build t' ht').choose_spec
      refine ⟨⟨(hsupp' t' ht').1, fun _ => laneEncode_fit (ho_fit t' ht'), (hprep t' ht').1,
        hcd.congr_dist (by simp only [μ', ht', ↓reduceDIte]) le_rfl⟩, fun q' hq' => ?_⟩
      simp only [μ', ht', ↓reduceDIte] at hq'
      obtain ⟨q, hqm, hdeq, _, hzb, hmod, hrel, hout⟩ := hsq q' hq'
      obtain ⟨_, hdec, _⟩ := (hts t' ht').2.2.2.2 q hqm
      dsimp only [saturatingDecode] at hdec
      split_ifs at hdec with hsat
      exact ⟨hzb, (congrArg (decode o) (funext fun i => by split_ifs with hi; exacts [hout i hi,
        rfl])).trans (hsat.trans (congrArg StepOutcome.result hdeq.symm ▸ hdec)), hmod, hrel⟩
    have hmap_next : (ν'.bind fun t' => (μ' t').map (t'.appendStep o)).map lowerS =
        ν_cur.bind fun t => (μ_step t).map (t.appendStep o) := by
      rw [← hmap, PMF.bind_map, PMF.map_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support ν' _ _ fun t' ht' => by
        dsimp only [Function.comp_apply]
        rw [← (by simpa only [μ', ht', ↓reduceDIte] using (build t' ht').choose_spec.1 :
          (μ' t').map decSt = μ_step (lowerS t')), PMF.map_comp, PMF.map_comp]
        rfl
    obtain ⟨ν_final', T_rest', hrest, htr, hcost⟩ :=
      ih (fun hlt o' ho' => hin_fit_w₂ hlt o' (List.mem_cons_of_mem _ ho')) hmap_next fun u hu => by
      supp_cases hu with ⟨t', ht', ⟨q', hq', rfl⟩⟩
      exact let h := (hstep' t' ht').2 q' hq'; ⟨h.1, h.2.2.2⟩
    refine ⟨ν_final', _, .cons (fun t' ht' => let ⟨⟨a, b, c, e⟩, fq⟩ := hstep' t' ht'
      ⟨a, b, c, e, fun q hq => let ⟨x, y, z, _⟩ := fq q hq; ⟨x, y, z⟩⟩) hrest, htr, ?_⟩
    rw [show ∑' t', ν' t' * ((F : ℝ≥0∞) * T_step (lowerS t') + (ov : ℝ≥0∞)) =
      (F : ℝ≥0∞) * (∑' t, ν_cur t * T_step t) + (ov : ℝ≥0∞) by
      simpa only [← hmap, Cslib.Probability.PMF.tsum_map_mul, Function.comp_apply] using
        Cslib.Probability.PMF.tsum_mul_affine ν' (T_step ∘ lowerS) (F : ℝ≥0∞) (ov : ℝ≥0∞), hcost]
    dsimp only [ov, d]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_mul]
    ring

private theorem oblivSub_setup_execBounded {isExact : Bool}
    {C a r_ds k_init base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init}
    {S_spec : DataStructure.ObliviousSequenceSpec.{u, v}} {params : Fin k_init → ℕ}
    (cert : Randomized.ObliviousSequenceImpl.{u, v, z} P S_spec w₁ 0 params)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit_end : Fits w₂ (base + packedWords cert.space w₁ w₂))
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_frontier : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hlf_init : w₂ < w₁ → IsLoopUntilFree P.initSetup)
    (hspan_acc : SpanAccessHyp P w₁ params)
    (hsetup_rb : OblivSetupHyp cert)
    {x₂ : Data (randBidirRegs r_ds C a)} (hx₂ : x₂.Bounded w₂)
    (hb₂ : x₂.regs (subBaseReg r_ds (3 * oversampleCap C a)) = base)
    (hpar₂ : ∀ j, x₂.regs (uniformInitParams (3 * oversampleCap C a) P.initParams j) =
      Fin.snoc (α := fun _ => ℕ) params w₁ j)
    (hz₂ : ∀ k ∈ (Block.mk base (packedWords cert.space w₁ w₂)).footprint, x₂.mem k = 0) :
    let d := 3 * oversampleCap C a
    let S := cert.space
    let P' := adjustRandSubroutineCode isExact C a P inRegs outRegs
    ∃ ν₀' : PMF (LatentState cert.Latent (Data (randBidirRegs r_ds C a))),
      ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂) P'.initSetup x₂
        (ν₀'.map LatentState.data)
        ((randStepFactor C a w₁ w₂ (maxConstBits P.initSetup) : ℝ≥0∞) * cert.setupTime +
          ((detStepFactor (oversampleCap C a) w₁ w₂ (maxConstBits P.allocSpan) * cert.spanTime +
            randSetupOverhead r_ds C a k_init w₁ w₂ : ℕ) : ℝ≥0∞)) ∧
      ((∀ t' ∈ ν₀'.support, t'.data.Bounded w₂ ∧
          MultiRel r_ds d base S w₁ w₂ (fixedDecode r_ds d base S w₁ w₂ t'.data)
            (t'.data.comap (Fin.castAdd r_ds))) ∧
        cert.initInv (ν₀'.map fun t' => ⟨t'.latent, fixedDecode r_ds d base S w₁ w₂ t'.data⟩)) ∧
      ∀ t' ∈ ν₀'.support, t'.data.Bounded w₂ ∧
        t'.data.regs (subFrontierReg r_ds d) = base + packedWords S w₁ w₂ ∧
        Modifies (Block.mk base (packedWords S w₁ w₂)).footprint x₂.mem t'.data.mem := by
  obtain ⟨π, hex, hinv, hsupp⟩ := randSub_setup_exec_gen P inRegs outRegs hw₂ hC hfit_end
    hparams_w₁ hpar_frontier hlf_init (fun hx hfr hp => by simpa using cert.span_exec hx hfr hp)
    hspan_acc LatentState.data cert.initInv hsetup_rb hx₂ hb₂ hpar₂ hz₂
  refine ⟨π.map fun p => ⟨p.1.latent, p.2⟩,
    by simpa only [PMF.map_comp, Function.comp_def] using hex,
    ⟨fun t' ht' => by
      supp_cases ht' with ⟨p, hp, rfl⟩
      obtain ⟨hzb, _, hrel, hdec, _⟩ := hsupp p hp
      exact ⟨hzb, hdec.symm ▸ hrel⟩, by
      rw [PMF.map_comp, map_congr_on_support π _ Prod.fst fun p hp => by
        rcases p with ⟨⟨pl, pd⟩, pz⟩
        simpa using (hsupp _ hp).2.2.2.1]
      exact hinv⟩,
    fun t' ht' => by
      supp_cases ht' with ⟨p, hp, rfl⟩
      obtain ⟨hzb, hfr, _, _, hmod⟩ := hsupp p hp
      exact ⟨hzb, hfr, hmod⟩⟩

private theorem oblivSub_steps_execBounded {isExact : Bool}
    {C a r_ds k_init base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init}
    {S_spec : DataStructure.ObliviousSequenceSpec.{u, v}} {params : Fin k_init → ℕ}
    (cert : Randomized.ObliviousSequenceImpl.{u, v, z} P S_spec w₁ 0 params)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit_end : base + packedWords cert.space w₁ w₂ ≤ 2 ^ w₂)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {ops}, S_spec.ValidOpSeq ops → ∀ o ∈ ops, ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hlf_code : w₂ < w₁ → IsLoopUntilFree P.code) (hsteps_rb : OblivStepsHyp cert w₂ outRegs)
    (ops : List S_spec.Op)
    (ν₀' : PMF (LatentState cert.Latent (Data (randBidirRegs r_ds C a))))
    (hv : S_spec.ValidOpSeq ops)
    (hinv' : (∀ t' ∈ ν₀'.support, t'.data.Bounded w₂ ∧
        MultiRel r_ds (3 * oversampleCap C a) base cert.space w₁ w₂
          (fixedDecode r_ds (3 * oversampleCap C a) base cert.space w₁ w₂ t'.data)
          (t'.data.comap (Fin.castAdd r_ds))) ∧
      cert.initInv (ν₀'.map fun t' => ⟨t'.latent,
        fixedDecode r_ds (3 * oversampleCap C a) base cert.space w₁ w₂ t'.data⟩)) :
    let d := 3 * oversampleCap C a
    let F := randStepFactor C a w₁ w₂ (maxConstBits P.code)
    let ov := randBodyOverhead r_ds C a w₁ w₂ + ioOverhead d inRegs.length outRegs.length
    let P' := adjustRandSubroutineCode isExact C a P inRegs outRegs
    ∃ (ν_final' : PMF (SeqOutcome cert.Latent S_spec.Result (Data (randBidirRegs r_ds C a))))
      (T_ops' : ℝ≥0∞),
      ExecStepsBounded P' S_spec cert.Latent w₂ (base + packedWords cert.space w₁ w₂)
        base (packedWords cert.space w₁ w₂) (laneEncode r_ds d cert.encode)
        (laneDecode r_ds d outRegs cert.decode) ops (ν₀'.map SeqOutcome.ofLatentState)
        ν_final' T_ops' ∧
      S_spec.Contract ops (ν_final'.map SeqOutcome.transcript) ∧
      T_ops' ≤ ((F * cert.initPotential : ℕ) : ℝ≥0∞) +
        ((ops.map fun o => F * cert.charge o + ov).sum : ℝ≥0∞) := by
  obtain ⟨ν_final, T_ops, hex, hcontract, hcost⟩ := hsteps_rb ops _ hv hinv'.2
  obtain ⟨ν_final', T_ops', hex', htr, hT⟩ := lift_execStepsRand P inRegs outRegs cert.encode
    cert.decode hw₂ hC hfit_end hin_cov hin_only hlf_code (fun hlt => hin_fit_w₂ hlt hv) hex
    (ν' := ν₀'.map SeqOutcome.ofLatentState)
    (by simp [PMF.map_comp, Function.comp_def, SeqOutcome.ofLatentState])
    (fun _ ht' => by supp_cases ht'; exact hinv'.1 _ ‹_›)
  refine ⟨ν_final', T_ops', hex', htr ▸ hcontract, ?_⟩
  rw [hT, List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate, smul_eq_mul]
  simp only [Nat.cast_add, Nat.cast_mul]
  exact (add_le_add_left (mul_le_mul_right hcost _) _).trans_eq (by rw [mul_add, add_assoc])

/-- Uniform wrapper lifting a `Randomized.ObliviousSequenceImpl` (at `srcBase = 0`) bidirectionally
from `w₁` to `w₂` (`2 ≤ w₂`, `w₁ ≤ C * w₂`, arbitrary oversampling exponent `a : ℕ`) over
`Basis.exact`, preserving `S_spec.Contract` verbatim at tight packed capacity
`packedWords cert.space w₁ w₂`. The compiled `SubroutineCode`
(`adjustRandSubroutineCode isExact C a P inRegs outRegs`) is completely independent of
`(w₁, w₂, base, cert.space)` and reads `w₁` from its trailing initialization parameter register
`subWidthReg` (`Fin.snoc params w₁`). `Fits w₂ w₁` is implicit for non-vacuity. Requires
`hspan_acc : SpanAccessHyp P w₁ params` and caller-supplied finite-depth `HasExecRandBounded` /
`ExecStepsRandBounded` witnesses `hsetup_rb`/`hsteps_rb` (with per-step `saturatingDecode`) in
place of `cert.setup_exec`/`cert.steps_exec` (excluding unbounded-depth
`ExecCodeDist.loop_geometric` runs in both regimes; `IsLoopUntilFree` is required only when
`w₂ < w₁`, tracked under `#13297`). Compose with
`Randomized.ObliviousSequenceImpl.bindLastInitParam` to eliminate `w₁` via a write-free 2-register
width rule, and use `.toStandard` for `Basis.standard`. -/
@[expose] noncomputable def adjustObliviousSequence {isExact : Bool}
    {C a r_ds k_init base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init}
    {S_spec : DataStructure.ObliviousSequenceSpec.{u, v}} {params : Fin k_init → ℕ}
    (cert : Randomized.ObliviousSequenceImpl.{u, v, z} P S_spec w₁ 0 params)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit_end : Fits w₂ (base + packedWords cert.space w₁ w₂))
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_frontier : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {ops}, S_spec.ValidOpSeq ops → ∀ o ∈ ops, ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hlf_init : w₂ < w₁ → IsLoopUntilFree P.initSetup)
    (hlf_code : w₂ < w₁ → IsLoopUntilFree P.code)
    (hspan_acc : SpanAccessHyp P w₁ params)
    (hsetup_rb : OblivSetupHyp cert) (hsteps_rb : OblivStepsHyp cert w₂ outRegs) :
    Randomized.ObliviousSequenceImpl.{u, v, z}
      (adjustRandSubroutineCode isExact C a P inRegs outRegs)
      S_spec w₂ base (Fin.snoc params w₁) where
  Latent := cert.Latent
  space := packedWords cert.space w₁ w₂
  spanTime := detStepFactor (oversampleCap C a) w₁ w₂ (maxConstBits P.allocSpan) * cert.spanTime +
    uniformSpanOverhead r_ds (oversampleCap C a) k_init w₁ w₂
  setupTime := (randStepFactor C a w₁ w₂ (maxConstBits P.initSetup) : ℝ≥0∞) * cert.setupTime +
    ((detStepFactor (oversampleCap C a) w₁ w₂ (maxConstBits P.allocSpan) * cert.spanTime +
      randSetupOverhead r_ds C a k_init w₁ w₂ : ℕ) : ℝ≥0∞)
  initPotential := randStepFactor C a w₁ w₂ (maxConstBits P.code) * cert.initPotential
  charge o := randStepFactor C a w₁ w₂ (maxConstBits P.code) * cert.charge o +
    (randBodyOverhead r_ds C a w₁ w₂ + ioOverhead (3 * oversampleCap C a) inRegs.length
      outRegs.length)
  initInv ν₀' :=
    (∀ t' ∈ ν₀'.support, t'.data.Bounded w₂ ∧
      MultiRel r_ds (3 * oversampleCap C a) base cert.space w₁ w₂
        (fixedDecode r_ds (3 * oversampleCap C a) base cert.space w₁ w₂ t'.data)
        (t'.data.comap (Fin.castAdd r_ds))) ∧
    cert.initInv (ν₀'.map fun t' => ⟨t'.latent,
      fixedDecode r_ds (3 * oversampleCap C a) base cert.space w₁ w₂ t'.data⟩)
  encode := laneEncode r_ds (3 * oversampleCap C a) cert.encode
  decode := laneDecode r_ds (3 * oversampleCap C a) outRegs cert.decode
  bounded hinv t' ht' := (hinv.1 t' ht').1
  clear_nodup := subClear_nodup r_ds (3 * oversampleCap C a)
  params_not_clear := subParams_not_clear P.initParams
  incCur_eval := subIncCur_eval
  span_exec hx hfr hpar :=
    let ⟨x₁, he, hrest⟩ := uniformAllocSpan_exec (cap := oversampleCap C a) P hw₂
      (cap_mul_le (a := a) hC) hfit_end hparams_w₁ hpar_frontier
      (fun hx' hfr' hp' => by simpa using cert.span_exec hx' hfr' hp') hspan_acc hx hfr hpar
    ⟨x₁, he.toExecWithin, hrest⟩
  setup_exec hx₂ hb₂ _ hpar₂ hz₂ := by
    obtain ⟨ν₀', hex, hinv, hsupp⟩ := oblivSub_setup_execBounded cert inRegs outRegs hw₂ hC
      hfit_end hparams_w₁ hpar_frontier hlf_init hspan_acc hsetup_rb hx₂ hb₂ hpar₂ hz₂
    exact ⟨ν₀', hex.toExecCodeDist, hinv, hsupp⟩
  steps_exec ops ν₀' hv hinv' := by
    obtain ⟨νf, T, hex, hc, ht⟩ := oblivSub_steps_execBounded cert inRegs outRegs hw₂ hC hfit_end.le
      hin_cov hin_only hin_fit_w₂ hlf_code hsteps_rb ops ν₀' hv hinv'
    exact ⟨νf, T, hex.mono_step (fun h => h.toExecCodeDist), hc, ht⟩

/-- Runtime-`w₁` wrapper composing `adjustObliviousSequence` with
`RegisterReduce.reduceObliviousSequence` on a source-indexed `SubroutineLayout` plus a physical
width parameter register `pWidth` and caller-supplied write-free `r_phys`-register span routine
`srcSpacePhys` (`PhysSrcSpanHyp`; the reduced outer `allocSpan` wraps `srcSpacePhys` with
`packedEndReg` rather than compiling `P.allocSpan`), preserving `S_spec.Contract` verbatim with a
single persistent register `L.pBase` at capacity
`packedWords cert.space w₁ w₂ + (randBidirRegs r_ds C a + 1)` and tight
`spanTime = srcSpanTime + 22`. Relative to parameter-independent `srcSpacePhys`, the compiled
`SubroutineCode` is independent of `(w₁, w₂, base, cert.space)`. `Fits w₂ w₁` is implicit for
non-vacuity. Requires `hspan_acc : SpanAccessHyp P w₁ params` and finite-depth
`HasExecRandBounded` / `ExecStepsRandBounded` witnesses `hsetup_rb`/`hsteps_rb` (with per-step
`saturatingDecode`) in place of `cert.setup_exec`/`cert.steps_exec` (excluding unbounded-depth
`ExecCodeDist.loop_geometric` runs in both regimes; `IsLoopUntilFree` is required only when
`w₂ < w₁`, tracked under `#13297`). -/
noncomputable abbrev adjustAndReduceObliviousSequence {isExact : Bool}
    {C a r_ds k_init r_phys base w₁ w₂ srcSpanTime : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init}
    {S_spec : DataStructure.ObliviousSequenceSpec.{u, v}} {params : Fin k_init → ℕ}
    (cert : Randomized.ObliviousSequenceImpl.{u, v, z} P S_spec w₁ 0 params)
    (L : SubroutineLayout r_ds k_init r_phys) (pWidth : Fin r_phys)
    (hpw_clear : pWidth ∉ [L.pCur, L.p0, L.p1]) (hpw_fr : pWidth ≠ L.pFrontier)
    (srcSpacePhys : Code .exact r_phys)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit_total : Fits w₂ (base + (packedWords cert.space w₁ w₂ + (randBidirRegs r_ds C a + 1))))
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_inj : ∀ j₁ j₂, P.initParams j₁ = P.initParams j₂ → params j₁ = params j₂)
    (hpar_fr0 : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hsrcSpan : PhysSrcSpanHyp L.pBase L.pFrontier (Fin.snoc L.initPhys pWidth) srcSpacePhys w₂
      base cert.space srcSpanTime (Fin.snoc params w₁))
    (hin_cov : ∀ i, P.input i = true → ∃ p ∈ L.inPairs, p.2 = i)
    (hin_only : ∀ p ∈ L.inPairs, P.input p.2 = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {ops}, S_spec.ValidOpSeq ops → ∀ o ∈ ops, ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hlf_init : w₂ < w₁ → IsLoopUntilFree P.initSetup)
    (hlf_code : w₂ < w₁ → IsLoopUntilFree P.code)
    (hspan_acc : SpanAccessHyp P w₁ params)
    (hsetup_rb : OblivSetupHyp cert)
    (hsteps_rb : OblivStepsHyp cert w₂ (L.outPairs.map Prod.fst)) :=
  let d := 3 * oversampleCap C a
  let inRegs := L.inPairs.map Prod.snd
  let outRegs := L.outPairs.map Prod.fst
  let packed := packedWords cert.space w₁ w₂
  let hfit_end : Fits w₂ (base + packed) := by fits
  let hin_cov' := laneInput_cov_map hin_cov
  let hin_only' := laneInput_only_map hin_only
  let C_adj := adjustObliviousSequence cert inRegs outRegs hw₂ hC hfit_end hparams_w₁
    hpar_fr0 hin_cov' hin_only' hin_fit_w₂ hlf_init hlf_code hspan_acc hsetup_rb hsteps_rb
  let L' := liftSubroutineLayoutUniform d L pWidth hpw_clear hpw_fr
  reduceObliviousSequence (L_addr := base + packed) exactAdditiveSimExact arity_le_two_exact
    C_adj L' (uniformAllocSpanPhys L' srcSpacePhys)
    (fun q hq => by
      dsimp only [adjustRandSubroutineCode, adjustSubroutineCodeWith, laneInput] at hq
      split_ifs at hq with h
      · obtain ⟨p, hp, hpe⟩ := hin_cov _ hq
        exact ⟨(p.1, lane r_ds d p.2), List.mem_map_of_mem hp,
          Fin.ext (by dsimp [lane, d]; rw [hpe]; dsimp; omega)⟩)
    (laneInput_lift_only hin_only)
    (fun o _ _ h => laneDecode_congr_outPairs cert.decode o h)
    (subInitParamsCompat hpar_inj rfl rfl rfl)
    (FitsLayout.of_bound (base := base) (by omega) (by fits) (by
      rw [fits_iff] at hfit_total
      omega))
    hfit_total (spanTimePhys := srcSpanTime + 20)
    (fun hx hfr hpar => uniformAllocSpanPhys_exec L' srcSpacePhys (by omega) hfit_end hsrcSpan hx
      hfr hpar)
    (fun hx₂ hb₂ _ hpar₂ hz₂ => by
      exact oblivSub_setup_execBounded cert inRegs outRegs hw₂ hC hfit_end hparams_w₁
        hpar_fr0 hlf_init hspan_acc hsetup_rb hx₂ hb₂ hpar₂ hz₂)
    (fun ops ν₀' hv hinv' => by
      exact oblivSub_steps_execBounded cert inRegs outRegs hw₂ hC hfit_end.le hin_cov' hin_only'
        hin_fit_w₂ hlf_code hsteps_rb ops ν₀' hv hinv')

private theorem oblivSub_setup_execBounded_withWidthRule {isExact : Bool}
    {C a r_ds k_init base w₁ w₂ T_w : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init}
    {S_spec : DataStructure.ObliviousSequenceSpec.{u, v}} {params : Fin k_init → ℕ}
    (cert : Randomized.ObliviousSequenceImpl.{u, v, z} P S_spec w₁ 0 params)
    (inRegs outRegs : List (Fin r_ds)) (initW : Code .exact 2)
    (hreg : IsRegOnlyCode initW) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hinitW : ∀ x : Data 2, x.Bounded w₂ → ∃ y, ExecWithin w₂ initW x y T_w ∧ y.regs 0 = w₁)
    (hfit_end : Fits w₂ (base + packedWords cert.space w₁ w₂))
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_fr0 : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hlf_init : w₂ < w₁ → IsLoopUntilFree P.initSetup)
    (hspan_acc : SpanAccessHyp P w₁ params)
    (hsetup_rb : OblivSetupHyp cert)
    {x₂ : Data (randBidirRegs r_ds C a)} (hx₂ : x₂.Bounded w₂)
    (hb₂ : x₂.regs (subBaseReg r_ds (3 * oversampleCap C a)) = base)
    (hfr₂ : x₂.regs (subFrontierReg r_ds (3 * oversampleCap C a)) =
      base + packedWords cert.space w₁ w₂)
    (hpar₂ : ∀ j, x₂.regs (((adjustRandSubroutineCode isExact C a P inRegs
      outRegs).bindLastInitParam initW).initParams j) = params j)
    (hz₂ : ∀ k ∈ (Block.mk base (packedWords cert.space w₁ w₂)).footprint, x₂.mem k = 0) :
    let d := 3 * oversampleCap C a
    let S := cert.space
    let P' := (adjustRandSubroutineCode isExact C a P inRegs outRegs).bindLastInitParam initW
    ∃ ν₀' : PMF (LatentState cert.Latent (Data (randBidirRegs r_ds C a))),
      ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂) P'.initSetup x₂
        (ν₀'.map LatentState.data)
        ((T_w : ℝ≥0∞) +
          ((randStepFactor C a w₁ w₂ (maxConstBits P.initSetup) : ℝ≥0∞) * cert.setupTime +
            ((detStepFactor (oversampleCap C a) w₁ w₂ (maxConstBits P.allocSpan) * cert.spanTime +
              randSetupOverhead r_ds C a k_init w₁ w₂ : ℕ) : ℝ≥0∞))) ∧
      ((∀ t' ∈ ν₀'.support, t'.data.Bounded w₂ ∧
          MultiRel r_ds d base S w₁ w₂ (fixedDecode r_ds d base S w₁ w₂ t'.data)
            (t'.data.comap (Fin.castAdd r_ds))) ∧
        cert.initInv (ν₀'.map fun t' => ⟨t'.latent, fixedDecode r_ds d base S w₁ w₂ t'.data⟩)) ∧
      ∀ t' ∈ ν₀'.support, t'.data.Bounded w₂ ∧
        t'.data.regs (subFrontierReg r_ds d) = base + packedWords S w₁ w₂ ∧
        Modifies (Block.mk base (packedWords S w₁ w₂)).footprint x₂.mem t'.data.mem := by
  obtain ⟨x', hx', hx'b, hm', hb', _, hpar', hz'⟩ :=
    adjustSubroutineCodeWith_bindLastInitParam_setup_args_bounded hreg hinitW hx₂ hb₂ hfr₂ hpar₂ hz₂
  obtain ⟨ν₀', hex, hinv, hsupp⟩ := oblivSub_setup_execBounded cert inRegs outRegs hw₂ hC
    hfit_end hparams_w₁ hpar_fr0 hlf_init hspan_acc hsetup_rb hx'b hb' hpar' hz'
  exact ⟨ν₀', (ExecCodeDistBounded.of_execBounded hx').seq_pure hex, hinv, fun t ht =>
    let ⟨htb, hfrt, hmod⟩ := hsupp t ht; ⟨htb, hfrt, hm' ▸ hmod⟩⟩

/-- Width-rule wrapper composing `Randomized.ObliviousSequenceImpl.bindLastInitParam` +
`adjustObliviousSequence` with `RegisterReduce.reduceObliviousSequence` on a `k_init`-parameter
`SubroutineLayout` (compatible with the minimum `r_phys = 5`, without needing a 6th physical width
register). Takes a caller-supplied register-only 2-register width rule `initW` (`hinitW`) and
write-free `r_phys`-register span routine `srcSpacePhys` (`PhysSrcSpanHyp`; the reduced outer
`allocSpan` wraps `srcSpacePhys` with `packedEndWithWidthRule` rather than compiling `P.allocSpan`),
preserving `S_spec.Contract` verbatim with a single persistent register `L.pBase` at capacity
`packedWords cert.space w₁ w₂ + (randBidirRegs r_ds C a + 1)` and tight
`spanTime = srcSpanTime + (T_w + 19) + 2`. Relative to parameter-independent `initW` and
`srcSpacePhys`, the compiled `SubroutineCode` is independent of `(w₁, w₂, base, cert.space)`.
`Fits w₂ w₁` is implicit for non-vacuity. Requires `hspan_acc : SpanAccessHyp P w₁ params` and
finite-depth `HasExecRandBounded` / `ExecStepsRandBounded` witnesses `hsetup_rb`/`hsteps_rb` (with
per-step `saturatingDecode`) in place of `cert.setup_exec`/`cert.steps_exec` (excluding
unbounded-depth `ExecCodeDist.loop_geometric` runs in both regimes; `IsLoopUntilFree` is required
only when `w₂ < w₁`, tracked under `#13297`). -/
noncomputable abbrev adjustAndReduceObliviousSequenceWithWidthRule {isExact : Bool}
    {C a r_ds k_init r_phys base w₁ w₂ srcSpanTime T_w : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init}
    {S_spec : DataStructure.ObliviousSequenceSpec.{u, v}} {params : Fin k_init → ℕ}
    (cert : Randomized.ObliviousSequenceImpl.{u, v, z} P S_spec w₁ 0 params)
    (L : SubroutineLayout r_ds k_init r_phys) (initW : Code .exact 2)
    (srcSpacePhys : Code .exact r_phys)
    (hreg : IsRegOnlyCode initW) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hinitW : ∀ x : Data 2, x.Bounded w₂ → ∃ y, ExecWithin w₂ initW x y T_w ∧ y.regs 0 = w₁)
    (hfit_total : Fits w₂ (base + (packedWords cert.space w₁ w₂ + (randBidirRegs r_ds C a + 1))))
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_inj : ∀ j₁ j₂, P.initParams j₁ = P.initParams j₂ → params j₁ = params j₂)
    (hpar_fr0 : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hsrcSpan : PhysSrcSpanHyp L.pBase L.pFrontier L.initPhys srcSpacePhys w₂ base cert.space
      srcSpanTime params)
    (hin_cov : ∀ i, P.input i = true → ∃ p ∈ L.inPairs, p.2 = i)
    (hin_only : ∀ p ∈ L.inPairs, P.input p.2 = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {ops}, S_spec.ValidOpSeq ops → ∀ o ∈ ops, ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hlf_init : w₂ < w₁ → IsLoopUntilFree P.initSetup)
    (hlf_code : w₂ < w₁ → IsLoopUntilFree P.code)
    (hspan_acc : SpanAccessHyp P w₁ params)
    (hsetup_rb : OblivSetupHyp cert)
    (hsteps_rb : OblivStepsHyp cert w₂ (L.outPairs.map Prod.fst)) :=
  let d := 3 * oversampleCap C a
  let inRegs := L.inPairs.map Prod.snd
  let outRegs := L.outPairs.map Prod.fst
  let packed := packedWords cert.space w₁ w₂
  let hfit_end : Fits w₂ (base + packed) := by fits
  let hin_cov' := laneInput_cov_map hin_cov
  let hin_only' := laneInput_only_map hin_only
  let hdisj := subWidthReg_disjoint r_ds d
  let C_bind := (adjustObliviousSequence cert inRegs outRegs hw₂ hC hfit_end hparams_w₁
      hpar_fr0 hin_cov' hin_only' hin_fit_w₂ hlf_init hlf_code hspan_acc hsetup_rb
      hsteps_rb).bindLastInitParam
    initW (fun x hx => let ⟨y, hy, hy0⟩ := hinitW x hx
      ⟨y, hy, execWithin_mem_eq_of_isRegOnlyCode hreg hy, hy0⟩)
    (by simpa only [adjustRandSubroutineCode, adjustSubroutineCodeWith, uniformInitParams,
      Fin.snoc_last] using hdisj.1)
    (by simpa only [adjustRandSubroutineCode, adjustSubroutineCodeWith, uniformInitParams,
      Fin.snoc_last] using hdisj.2.1)
    (fun j => by simpa only [adjustRandSubroutineCode, adjustSubroutineCodeWith, uniformInitParams,
      Fin.snoc_last, Fin.snoc_castSucc] using hdisj.2.2 (P.initParams j))
  let L' := liftSubroutineLayout d L
  reduceObliviousSequence (L_addr := base + packed) exactAdditiveSimExact arity_le_two_exact
    C_bind L' (uniformAllocSpanPhysWithWidthRule L' initW srcSpacePhys)
    (fun q hq => by
      dsimp only [SubroutineCode.bindLastInitParam, adjustRandSubroutineCode,
        adjustSubroutineCodeWith, laneInput] at hq
      split_ifs at hq with h
      · obtain ⟨p, hp, hpe⟩ := hin_cov _ hq
        exact ⟨(p.1, lane r_ds d p.2), List.mem_map_of_mem hp,
          Fin.ext (by dsimp [lane, d]; rw [hpe]; dsimp; omega)⟩)
    (laneInput_lift_only hin_only)
    (fun o _ _ h => laneDecode_congr_outPairs cert.decode o h)
    ((subInitParamsCompat (w₁ := w₁) hpar_inj rfl rfl rfl).bindLastInitParam initW)
    (FitsLayout.of_bound (base := base) (by omega) (by fits) (by
      rw [fits_iff] at hfit_total
      omega))
    hfit_total (spanTimePhys := srcSpanTime + (T_w + 19))
    (fun hx hfr hpar => uniformAllocSpanPhysWithWidthRule_exec L' initW srcSpacePhys hreg
      (by omega) hinitW hfit_end hsrcSpan hx hfr hpar)
    (fun hx₂ hb₂ hfr₂ hpar₂ hz₂ => by
      exact oblivSub_setup_execBounded_withWidthRule cert inRegs outRegs initW hreg hw₂ hC hinitW
        hfit_end hparams_w₁ hpar_fr0 hlf_init hspan_acc hsetup_rb hx₂ hb₂ hfr₂ hpar₂ hz₂)
    (fun ops ν₀' hv hinv' => by
      obtain ⟨νf, T, hex, hc, ht⟩ := oblivSub_steps_execBounded cert inRegs outRegs hw₂ hC
        hfit_end.le hin_cov' hin_only' hin_fit_w₂ hlf_code hsteps_rb ops ν₀' hv hinv'
      exact ⟨νf, T, hex.bindLastInitParam initW, hc, ht⟩)

end Cslib.DataStructure.WordRAM.WordSize

end
