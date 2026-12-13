/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan.Defs
public import CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan.OrScan
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Outer Layer Sweeps, Seed Loop, and End-to-End Exact Count for `UniformScan`

Proves correctness and halting-time bounds for the outer control loops of `scanMachine`:

1. `outerMode = 0` (`tieSweep_lift`): scans all OR gates at layer `2 * m + 2` for ties, advancing
   the Justesen seed on any tie and halting with the final verdict once `m = R + 1` succeeds.
2. `outerMode = 1` (`buildNextSweep_lift`): computes the exact `(count, sum)` summary for layer
   `2 * (m + 1) + 1` using OR-gate scans on each unary or binary AND gate's children.
3. Layer loop (`layerLoop_lift`) and seed loop (`initSeed_layerLoop`, `seedLoop_lift`): iterates
   through all `R + 2` layers and searches up to the guaranteed min-isolating Justesen seed.

## Main definitions

* `Cslib.Complexity.LogCFL.UniformScan.sweepStepTime`,
  `Cslib.Complexity.LogCFL.UniformScan.oneLayerTime`,
  `Cslib.Complexity.LogCFL.UniformScan.oneSeedTime`,
  `Cslib.Complexity.LogCFL.UniformScan.totalAbsTime`: hierarchical abstract clock bounds.

## Main results

* `Cslib.Complexity.LogCFL.UniformScan.scanMachine_haltsIn_and_countAccept`: from `initScanState`
  with empty stack, `scanMachine` halts within `totalAbsTime` steps on every branch and has exact
  accepting branch count `1` iff `(M.Accepts w ↔ targetAccept = true)` and `0` otherwise.

## Implementation notes

The next-layer summary accumulators `(nextCount, nextSum)` in `buildNextSweep_lift` are packaged
in the private structure `NextLayerAccInv` so prefix-extension updates and final `layerSummary`
identification share a single clean interface.

## References

* [W. M. Hoza, *NL = UL*, ECCC TR26-323][Hoza2026NLUL]
* [A. Pavan, N. V. Vinodchandran, *LogCFL = UAux(O(log n), poly(n))*, ECCC
  TR26-340][PavanVinodchandran2026]
* [K. Reinhardt, E. Allender, *Making Nondeterminism Unambiguous*, SIAM J. Comput. 29(4),
  Theorem 4.1][ReinhardtAllender2000]
-/

public section

namespace Cslib.Complexity.LogCFL.UniformScan

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.Complexity.LogCFL.BalancedEncoding
open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.AuxPDA.SurfaceRadix

section OuterLoopProofs

attribute [local instance low] Classical.propDecidable

variable {k : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]
variable (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ) (targetAccept : Bool) (w : List Bool)

/-- Step bound for processing a single gate in either outer sweep (`outerMode = 0` or `1`). -/
noncomputable abbrev sweepStepTime : ℕ :=
  2 * scanTotalTime M cSpace At Dt w + 6

/-- Step bound for one full AND-layer iteration (tie-check sweep plus next-layer summary sweep). -/
noncomputable abbrev oneLayerTime : ℕ :=
  2 * (gatesW M cSpace At Dt w * sweepStepTime M cSpace At Dt w + 4)

/-- Step bound for testing a single Justesen seed across all `roundsW + 2` layers. -/
noncomputable abbrev oneSeedTime : ℕ :=
  (roundsW At Dt w + 2) * oneLayerTime M cSpace At Dt w + 4

/-- Total abstract step bound across all `2 ^ seedLenW` Justesen seeds. -/
noncomputable abbrev totalAbsTime : ℕ :=
  (2 ^ seedLenW M cSpace At Dt w) * oneSeedTime M cSpace At Dt w + 4

/-! ### Tie-check sweep (`outerMode = 0`) -/

/-- Existence of a tied OR gate at layer `2 * m + 2` with gate index `≥ g0`. -/
private abbrev HasLayerTieFrom {seed : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (m g0 : ℕ) : Prop :=
  ∃ g : Fin (gatesW M cSpace At Dt w),
    g0 ≤ g.val ∧ (circuitW M cSpace At Dt w).layer g = 2 * m + 2 ∧
    (circuitW M cSpace At Dt w).HasOrTie (weightW M cSpace At Dt w seed hseed) g

private lemma hasLayerTieFrom_succ_iff {seed m g0 : ℕ}
    (hseed : seed < 2 ^ seedLenW M cSpace At Dt w) (hgLt : g0 < gatesW M cSpace At Dt w)
    (hno : ¬((circuitW M cSpace At Dt w).layer ⟨g0, hgLt⟩ = 2 * m + 2 ∧
      (circuitW M cSpace At Dt w).HasOrTie (weightW M cSpace At Dt w seed hseed) ⟨g0, hgLt⟩)) :
    HasLayerTieFrom M cSpace At Dt w hseed m (g0 + 1) ↔
      HasLayerTieFrom M cSpace At Dt w hseed m g0 := by
  refine ⟨fun ⟨g, hge, h1, h2⟩ => ⟨g, by omega, h1, h2⟩, fun ⟨g, hge, h1, h2⟩ => ?_⟩
  by_cases heq : g.val = g0
  · have hg : g = ⟨g0, hgLt⟩ := Fin.ext heq
    exact absurd ⟨hg ▸ h1, hg ▸ h2⟩ hno
  · exact ⟨g, by omega, h1, h2⟩

/-- `outerMode = 0` tie-check sweep across `outerGate = g0 .. N`. -/
private theorem tieSweep_lift {seed m : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (hm : m ≤ roundsW At Dt w + 1)
    (hiso : (circuitW M cSpace At Dt w).IsMinIsolatingUpTo (weightW M cSpace At Dt w seed hseed)
      (2 * m + 1))
    {T_tie T_next K_tie K_next : ℕ} :
    ∀ (d g0 : ℕ), g0 + d = gatesW M cSpace At Dt w →
      ∀ (st : ScanState),
        LayerCtx M cSpace At Dt w hseed m st →
        st.outer.outerMode = 0 →
        st.outer.outerGate = g0 →
        st.phase = .outerLoop →
        -- Continuation if a tie occurs at some gate `g ≥ g0` at layer `2 * m + 2`:
        (HasLayerTieFrom M cSpace At Dt w hseed m g0 →
          seed + 1 < 2 ^ seedLenW M cSpace At Dt w →
          ∀ stSeed : ScanState,
            stSeed.cfg = cfgW M cSpace At Dt w →
            stSeed.phase = .initSeed →
            stSeed.outer.seed = seed + 1 →
            RunsTo (scanMachine M cSpace targetAccept) w T_tie stSeed [] K_tie) →
        -- Continuation if no tie occurs and `m < R + 1` (switches to `outerMode = 1`):
        (¬HasLayerTieFrom M cSpace At Dt w hseed m g0 →
          m < roundsW At Dt w + 1 →
          ∀ stBuild : ScanState,
            stBuild.cfg = cfgW M cSpace At Dt w →
            stBuild.phase = .outerLoop →
            stBuild.outer = { st.outer with
              outerMode := 1, outerGate := 0, nextCount := 0, nextSum := 0, andLeftW := 0 } →
            RunsTo (scanMachine M cSpace targetAccept) w T_next stBuild [] K_next) →
        -- When `m = R + 1` and `g0 ≤ bOffOutput`:
        (m = roundsW At Dt w + 1 → g0 ≤ bOffOutput (surfW M cSpace w) (roundsW At Dt w)) →
        (HasLayerTieFrom M cSpace At Dt w hseed m g0 → seed + 1 < 2 ^ seedLenW M cSpace At Dt w) →
        RunsTo (scanMachine M cSpace targetAccept) w
          (d * sweepStepTime M cSpace At Dt w + 4 + max T_tie T_next) st []
          (if HasLayerTieFrom M cSpace At Dt w hseed m g0 then K_tie
           else if m = roundsW At Dt w + 1 then
             if ((circuitW M cSpace At Dt w).Eval
                 (balancedOutputGate (surfW M cSpace w) (roundsW At Dt w)) ↔
                 targetAccept = true) then 1 else 0
           else K_next) := by
  classical
  let C := circuitW M cSpace At Dt w
  let wt := weightW M cSpace At Dt w seed hseed
  intro d
  induction d with
  -- Base case: `g0 = gatesW`, no ties remain, so switch to `outerMode = 1` for `m < R + 1`.
  | zero =>
    intro g0 hgd st hctx hmode hOG hph _ hBuildCont hTopLe _
    have hgN : g0 = gatesW M cSpace At Dt w := by omega
    have hnotTop : m ≠ roundsW At Dt w + 1 := by
      intro hEq
      have hle := hTopLe hEq
      have hN' := balancedGateCount_eq_bOffOutput_succ (surfW M cSpace w) (roundsW At Dt w)
      dsimp only [gatesW] at hgN
      omega
    have hmLt : m < roundsW At Dt w + 1 := by omega
    have hnoTie : ¬HasLayerTieFrom M cSpace At Dt w hseed m g0 := by
      rintro ⟨g, hge, _, _⟩
      have := g.isLt
      omega
    have hdet : st.phase.isDet = true := hph ▸ rfl
    let stB : ScanState := { st with outer := { st.outer with
      outerMode := 1, outerGate := 0, nextCount := 0, nextSum := 0, andLeftW := 0 } }
    refine (scan_det_le M cSpace targetAccept w hdet (st' := stB)
      (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, hph, hctx.cfg_eq,
        hctx.layerM_eq, cfgW_fields, hmode, hOG, hgN, Nat.lt_succ_iff.mp hmLt, stB])
      (by simp [stB, scanMachine, scanStackOp, hph, applySafeStackOp])
      (hBuildCont hnoTie hmLt stB hctx.cfg_eq hph rfl)
      (by
        have := le_max_right T_tie T_next
        omega)).mono_eq le_rfl (by simp [hnoTie, hnotTop])
  -- Inductive step: `g0 < gatesW`, test gate `gFin = ⟨g0, hgLt⟩`.
  | succ d ih =>
    intro g0 hgd st hctx hmode hOG hph hTieCont hBuildCont hTopLe hSeedLt
    have hgLt : g0 < gatesW M cSpace At Dt w := by omega
    let gFin : Fin (gatesW M cSpace At Dt w) := ⟨g0, hgLt⟩
    have hdet : st.phase.isDet = true := hph ▸ rfl
    have hlayEq : gateLayer (surfW M cSpace w) (roundsW At Dt w) g0 = C.layer gFin :=
      gateLayer_eq gFin
    let T_rest := d * sweepStepTime M cSpace At Dt w + 4 + max T_tie T_next
    let K_goal := if HasLayerTieFrom M cSpace At Dt w hseed m g0 then K_tie
      else if m = roundsW At Dt w + 1 then
        if (C.Eval (balancedOutputGate (surfW M cSpace w) (roundsW At Dt w)) ↔
            targetAccept = true) then 1 else 0
      else K_next
    have hAdvStep (st' : ScanState) (hc : st'.cfg = st.cfg)
        (ho : st'.outer = { st.outer with outerGate := g0 + 1 }) (hph' : st'.phase = .outerLoop)
        (hno : ¬(C.layer gFin = 2 * m + 2 ∧ C.HasOrTie wt gFin))
        (hTop' : m = roundsW At Dt w + 1 →
          g0 + 1 ≤ bOffOutput (surfW M cSpace w) (roundsW At Dt w)) :
        RunsTo (scanMachine M cSpace targetAccept) w T_rest st' [] K_goal := by
      have hiff := hasLayerTieFrom_succ_iff M cSpace At Dt w hseed hgLt hno
      refine (ih (g0 + 1) (by omega) st'
        ⟨hc.trans hctx.cfg_eq,
          ho ▸ hctx.seed_eq, ho ▸ hctx.layerM_eq, ho ▸ hctx.curCount_eq, ho ▸ hctx.curSum_eq⟩
        (ho ▸ hmode) (ho ▸ rfl) hph'
        (fun h => hTieCont (hiff.mp h))
        (fun hno' hmLt stB h1 h2 h3 =>
          hBuildCont (fun h => hno' (hiff.mpr h)) hmLt stB h1 h2 (by simpa [ho] using h3))
        hTop' (fun h => hSeedLt (hiff.mp h))).mono_eq le_rfl (if_congr hiff rfl rfl)
    by_cases hlay : C.layer gFin = 2 * m + 2
    -- Gate `gFin` is an OR gate at layer `2 * m + 2`: run `scanOr_then_det`.
    · let stScan : ScanState := { st with
        phase := .scanGate, scan := ⟨g0, 0, 0, 0, 0, false, 0, false⟩ }
      have hstep0 : (scanMachine M cSpace targetAccept).stepState w st [] false = stScan := by
        simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, hph, hctx.cfg_eq,
          hctx.layerM_eq, cfgW_fields, hmode, hOG, hgLt, hlayEq, hlay, stScan]
      by_cases htieG : C.HasOrTie wt gFin
      -- Subcase 1: tie at `gFin` — `.scanReturn` advances to `.initSeed` with `seed + 1`.
      · have hhasTie : HasLayerTieFrom M cSpace At Dt w hseed m g0 := ⟨gFin, le_rfl, hlay, htieG⟩
        have hsdLt := hSeedLt hhasTie
        have hscanRun := scanOr_then_det M cSpace At Dt targetAccept w hseed hiso gFin hlay
          stScan 0 T_tie K_tie hctx.of_eq rfl rfl fun res _ _ hT dFin => by
            have hresT : res.tie = true := hT.mpr htieG
            have hszOk : Nat.size (seed + 1) ≤ seedLenW M cSpace At Dt w := Nat.size_le.mpr hsdLt
            set stRet := mkScanRet (gatesW M cSpace At Dt w) stScan res dFin
            have hstR : (scanMachine M cSpace targetAccept).stepState w stRet [] false =
                { stRet with phase := .initSeed, outer := { stRet.outer with seed := seed + 1 } } :=
              by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, stRet,
                mkScanRet, stScan, hctx.cfg_eq, hctx.seed_eq, cfgW_fields, hresT, hszOk]
            rw [hstR]
            exact hTieCont hhasTie hsdLt _ hctx.cfg_eq rfl rfl
        exact (scan_det_le M cSpace targetAccept w hdet hstep0 rfl hscanRun (by
          rw [Nat.add_mul, one_mul]
          have := le_max_left T_tie T_next
          dsimp only [sweepStepTime]
          omega)).mono_eq le_rfl (by simp [hhasTie])
      -- Subcase 2: no tie at `gFin`.
      · by_cases htop : m = roundsW At Dt w + 1
        -- Top layer `m = R + 1`: `gFin` must be `balancedOutputGate`; halt with verdict.
        · have htopL : (circuitW M cSpace At Dt w).layer gFin = 2 * roundsW At Dt w + 4 := by
            dsimp only [C] at hlay
            omega
          have hgOut : gFin = balancedOutputGate (surfW M cSpace w) (roundsW At Dt w) :=
            (layer_eq_top_iff gFin).mp htopL
          have hgVal : g0 = bOffOutput (surfW M cSpace w) (roundsW At Dt w) := by
            simpa [gFin, balancedOutputGate_val] using congrArg Fin.val hgOut
          have hnoTie : ¬HasLayerTieFrom M cSpace At Dt w hseed m g0 := by
            rintro ⟨g, _, hlg, htg⟩
            have hglTop : (circuitW M cSpace At Dt w).layer g = 2 * roundsW At Dt w + 4 := by omega
            have hgEq : g = gFin := ((layer_eq_top_iff g).mp hglTop).trans hgOut.symm
            exact htieG (hgEq ▸ htg)
          let K_ans := if (C.Eval (balancedOutputGate (surfW M cSpace w) (roundsW At Dt w)) ↔
              targetAccept = true) then 1 else 0
          have hscanRun := scanOr_then_det M cSpace At Dt targetAccept w hseed hiso gFin hlay
            stScan 0 0 K_ans hctx.of_eq rfl rfl fun res hF _ hT dFin => by
              have hresF : res.tie = false := Bool.eq_false_iff.mpr (mt hT.mp htieG)
              set stRet := mkScanRet (gatesW M cSpace At Dt w) stScan res dFin
              let stDone : ScanState :=
                { stRet with phase := .haltDone, resultAccept := (res.found == targetAccept) }
              have hstR :
                  (scanMachine M cSpace targetAccept).stepState w stRet [] false = stDone := by
                simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, stRet,
                  mkScanRet, stScan, stDone, hctx.cfg_eq, hctx.layerM_eq, cfgW_fields,
                  hOG, htop, hgVal, hresF]
              rw [hstR]
              refine (RunsTo.halt (M := scanMachine M cSpace targetAccept) (w := w) (t := 0)
                (s := stDone)
                (stk := []) (by simp [scanMachine, scanHalted, stDone])).mono_eq le_rfl ?_
              simp only [scanMachine, scanAccept, stDone, decide_true, Bool.true_and, K_ans,
                ← hgOut]
              cases hta : targetAccept <;> cases hrf : res.found <;> simp [hrf] at hF ⊢ <;>
                simp [C, hF]
          exact (scan_det_le M cSpace targetAccept w hdet hstep0 rfl hscanRun (by
            rw [Nat.add_mul, one_mul]
            dsimp only [sweepStepTime]
            omega)).mono_eq le_rfl (by
              rw [ite_eq_right hnoTie, ite_eq_left htop])
        -- Intermediate layer `m < R + 1`, no tie at `gFin`: advance to `g0 + 1`.
        · have hscanRun := scanOr_then_det M cSpace At Dt targetAccept w hseed hiso gFin hlay
            stScan 0 T_rest K_goal hctx.of_eq rfl rfl fun res _ _ hT dFin => by
              have hresF : res.tie = false := Bool.eq_false_iff.mpr (mt hT.mp htieG)
              set stRet := mkScanRet (gatesW M cSpace At Dt w) stScan res dFin
              let stAdv : ScanState :=
                { stRet with
                  phase := .outerLoop, outer := { stRet.outer with outerGate := g0 + 1 } }
              have hstR :
                  (scanMachine M cSpace targetAccept).stepState w stRet [] false = stAdv := by
                simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, stRet,
                  mkScanRet, stScan, stAdv, hctx.cfg_eq, hctx.layerM_eq, cfgW_fields,
                  hOG, htop, hresF]
              rw [hstR]
              exact hAdvStep stAdv rfl rfl rfl (fun h => htieG h.2) (fun h => absurd h htop)
          exact scan_det_le M cSpace targetAccept w hdet hstep0 rfl hscanRun (by
            rw [Nat.add_mul, one_mul]
            dsimp only [T_rest, sweepStepTime]
            omega)
    -- Gate `gFin` is not at layer `2 * m + 2`: skip in 1 step.
    · let stNext : ScanState := { st with outer := { st.outer with outerGate := g0 + 1 } }
      have hTopLe' : m = roundsW At Dt w + 1 →
          g0 + 1 ≤ bOffOutput (surfW M cSpace w) (roundsW At Dt w) := by
        intro htop
        have hle := hTopLe htop
        have hne : g0 ≠ bOffOutput (surfW M cSpace w) (roundsW At Dt w) := by
          intro heq
          have h2 : (circuitW M cSpace At Dt w).layer gFin = 2 * roundsW At Dt w + 4 :=
            (layer_eq_top_iff gFin).mpr (Fin.ext (heq.trans (balancedOutputGate_val _ _).symm))
          dsimp only [C] at hlay
          omega
        omega
      exact scan_det_le M cSpace targetAccept w hdet (st' := stNext)
        (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, hph,
          hctx.cfg_eq, hctx.layerM_eq, cfgW_fields, hmode, hOG, hgLt, hlayEq, hlay, stNext])
        (by simp [stNext, scanMachine, scanStackOp, hph, applySafeStackOp])
        (hAdvStep stNext rfl rfl hph (fun h => hlay h.1) hTopLe')
        (by
          rw [Nat.add_mul, one_mul]
          dsimp only [T_rest, sweepStepTime]
          omega)

/-! ### Next-layer summary sweep (`outerMode = 1`) -/

/-- Prefix accumulator invariant for `(nextCount, nextSum)` during `outerMode = 1`. -/
private structure NextLayerAccInv {seed : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (m g0 : ℕ) (st : ScanState) : Prop where
  nextCount_eq : st.outer.nextCount =
    (((List.finRange (gatesW M cSpace At Dt w)).take g0).map fun u =>
      if (circuitW M cSpace At Dt w).layer u = 2 * m + 3 ∧
        (circuitW M cSpace At Dt w).Eval u then 1 else 0).sum
  nextSum_eq : st.outer.nextSum =
    (((List.finRange (gatesW M cSpace At Dt w)).take g0).map fun u =>
      if h : (circuitW M cSpace At Dt w).layer u = 2 * m + 3 ∧
        (circuitW M cSpace At Dt w).Eval u then
        (circuitW M cSpace At Dt w).minWeight (weightW M cSpace At Dt w seed hseed) h.2
      else 0).sum

section NextLayerAccInvMethods

variable {M : AuxPDA k Bool StackSym State} {cSpace At Dt : ℕ} {w : List Bool}

private lemma NextLayerAccInv.step {seed m g0 : ℕ}
    {hseed : seed < 2 ^ seedLenW M cSpace At Dt w}
    {st stNext : ScanState} (hacc : NextLayerAccInv M cSpace At Dt w hseed m g0 st)
    (hgLt : g0 < gatesW M cSpace At Dt w)
    (hnc : stNext.outer.nextCount = st.outer.nextCount +
      if (circuitW M cSpace At Dt w).layer ⟨g0, hgLt⟩ = 2 * m + 3 ∧
        (circuitW M cSpace At Dt w).Eval ⟨g0, hgLt⟩ then 1 else 0)
    (hns : stNext.outer.nextSum = st.outer.nextSum +
      if h : (circuitW M cSpace At Dt w).layer ⟨g0, hgLt⟩ = 2 * m + 3 ∧
        (circuitW M cSpace At Dt w).Eval ⟨g0, hgLt⟩ then
        (circuitW M cSpace At Dt w).minWeight (weightW M cSpace At Dt w seed hseed) h.2
      else 0) :
    NextLayerAccInv M cSpace At Dt w hseed m (g0 + 1) stNext where
  nextCount_eq := by
    rw [List.take_succ_finRange hgLt, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ← hacc.nextCount_eq]
    exact hnc
  nextSum_eq := by
    rw [List.take_succ_finRange hgLt, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ← hacc.nextSum_eq]
    exact hns

end NextLayerAccInvMethods

/-- `outerMode = 1` next-layer summary sweep across `outerGate = g0 .. N`. -/
private theorem buildNextSweep_lift {seed m : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (hiso : (circuitW M cSpace At Dt w).IsMinIsolatingUpTo (weightW M cSpace At Dt w seed hseed)
      (2 * m + 1))
    {T_next K_next : ℕ} :
    ∀ (d g0 : ℕ), g0 + d = gatesW M cSpace At Dt w →
      ∀ (st : ScanState),
        LayerCtx M cSpace At Dt w hseed m st →
        st.outer.outerMode = 1 →
        st.outer.outerGate = g0 →
        st.phase = .outerLoop →
        NextLayerAccInv M cSpace At Dt w hseed m g0 st →
        (∀ stAdv : ScanState,
          LayerCtx M cSpace At Dt w hseed (m + 1) stAdv →
          stAdv.phase = .outerLoop →
          stAdv.outer.outerMode = 0 →
          stAdv.outer.outerGate = 0 →
          RunsTo (scanMachine M cSpace targetAccept) w T_next stAdv [] K_next) →
        RunsTo (scanMachine M cSpace targetAccept) w
          (d * sweepStepTime M cSpace At Dt w + 4 + T_next) st [] K_next := by
  classical
  let C := circuitW M cSpace At Dt w
  let wt := weightW M cSpace At Dt w seed hseed
  intro d
  induction d with
  -- Base case: `g0 = gatesW`, promote `(nextCount, nextSum)` to `layerSummary (m + 1)`.
  | zero =>
    intro g0 hgd st hctx hmode hOG hph hacc hAdv
    have hgN : g0 = gatesW M cSpace At Dt w := by omega
    subst hgN
    have htake : (List.finRange (gatesW M cSpace At Dt w)).take (gatesW M cSpace At Dt w) =
        List.finRange (gatesW M cSpace At Dt w) := List.take_of_length_le (by simp)
    have h2m : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    have hNC_eq : st.outer.nextCount = (C.layerSummary wt (m + 1)).count := by
      rw [hacc.nextCount_eq, htake, ← Fin.sum_univ_def]
      unfold LayeredSemiUnboundedCircuit.layerSummary LayeredSemiUnboundedCircuit.trueAndGatesAt
      simp only [Finset.card_filter, h2m, C]
    have hNS_eq : st.outer.nextSum = (C.layerSummary wt (m + 1)).sum := by
      rw [hacc.nextSum_eq, htake, ← Fin.sum_univ_def]
      unfold LayeredSemiUnboundedCircuit.layerSummary
      simp only [h2m, C, wt]
    have hdet : st.phase.isDet = true := hph ▸ rfl
    let stAdv : ScanState := { st with outer := { st.outer with
      layerM := m + 1, curCount := st.outer.nextCount, curSum := st.outer.nextSum,
      outerMode := 0, outerGate := 0, nextCount := 0, nextSum := 0, andLeftW := 0 } }
    exact scan_det_le M cSpace targetAccept w hdet (st' := stAdv)
      (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, hph, hctx.cfg_eq,
        hctx.layerM_eq, cfgW_fields, hmode, hOG, stAdv])
      (by simp [stAdv, scanMachine, scanStackOp, hph, applySafeStackOp])
      (hAdv stAdv ⟨hctx.cfg_eq, hctx.seed_eq, rfl, hNC_eq, hNS_eq⟩ hph rfl rfl) (by omega)
  -- Inductive step: `g0 < gatesW`, evaluate AND gate `gFin` if it lies at layer `2 * m + 3`.
  | succ d ih =>
    intro g0 hgd st hctx hmode hOG hph hacc hAdv
    have hgLt : g0 < gatesW M cSpace At Dt w := by omega
    let gFin : Fin (gatesW M cSpace At Dt w) := ⟨g0, hgLt⟩
    have hdet : st.phase.isDet = true := hph ▸ rfl
    have hlayEq : gateLayer (surfW M cSpace w) (roundsW At Dt w) g0 = C.layer gFin :=
      gateLayer_eq gFin
    let T_rest := d * sweepStepTime M cSpace At Dt w + 4 + T_next
    have hAdvEval (stNext : ScanState) (hctxN : LayerCtx M cSpace At Dt w hseed m stNext)
        (hmd1 : stNext.outer.outerMode = 1) (hog1 : stNext.outer.outerGate = g0 + 1)
        (hph1 : stNext.phase = .outerLoop)
        (hnc1 : stNext.outer.nextCount = st.outer.nextCount +
          if C.layer gFin = 2 * m + 3 ∧ C.Eval gFin then 1 else 0)
        (hns1 : stNext.outer.nextSum = st.outer.nextSum +
          if h : C.layer gFin = 2 * m + 3 ∧ C.Eval gFin then C.minWeight wt h.2 else 0) :
        RunsTo (scanMachine M cSpace targetAccept) w T_rest stNext [] K_next :=
      ih (g0 + 1) (by omega) stNext hctxN hmd1 hog1 hph1 (hacc.step hgLt hnc1 hns1) hAdv
    by_cases hlay : C.layer gFin = 2 * m + 3
    · obtain ⟨inp, hk⟩ := (circuitW_inNormalForm M cSpace At Dt w).and_of_odd ⟨m + 1, by omega⟩
      have hgk := gateKind_circuitW M cSpace At Dt w gFin
      change match C.kind gFin with | _ => _ at hgk
      rw [hk] at hgk
      dsimp only [gFin] at hgk
      have hwtEq : evalGateWeight st.cfg st.outer.seed g0 = wt gFin := by
        rw [hctx.cfg_eq, hctx.seed_eq]
        exact evalGateWeight_eq_wt M cSpace At Dt w hseed gFin
      have hAdvSkip (stR : ScanState) (hctxR : LayerCtx M cSpace At Dt w hseed m stR)
          (hmdR : stR.outer.outerMode = 1) (hncR : stR.outer.nextCount = st.outer.nextCount)
          (hnsR : stR.outer.nextSum = st.outer.nextSum) (hng : ¬C.Eval gFin) :
          RunsTo (scanMachine M cSpace targetAccept) w T_rest
            { stR with phase := .outerLoop, outer := { stR.outer with outerGate := g0 + 1 } } []
            K_next :=
        hAdvEval _ hctxR.of_eq hmdR rfl rfl
          (by simp only [hncR, hng, and_false, ↓reduceIte, add_zero])
          (by simp only [hnsR, hng, and_false, ↓reduceDIte, add_zero])
      have hAdvAdd (stR : ScanState) (hctxR : LayerCtx M cSpace At Dt w hseed m stR)
          (hmdR : stR.outer.outerMode = 1) (hgEval : C.Eval gFin) (delta : ℕ)
          (hminEq : delta = C.minWeight wt hgEval) :
          RunsTo (scanMachine M cSpace targetAccept) w T_rest
            { stR with
              phase := .outerLoop,
              outer := { stR.outer with
                nextCount := st.outer.nextCount + 1, nextSum := st.outer.nextSum + delta,
                outerGate := g0 + 1 } } [] K_next :=
        hAdvEval _ hctxR.of_eq hmdR rfl rfl
          (by simp only [hlay, hgEval, and_self, ↓reduceIte])
          (by simp only [hlay, hgEval, and_self, ↓reduceDIte, hminEq])
      cases inp with
      -- Subcase 1: unary AND gate — scan its single OR child `c` in slot 1.
      | unary c =>
        obtain ⟨htag1, hc1⟩ := hgk
        have hcL : C.layer c = 2 * m + 2 := by
          have := C.layer_andUnary hk
          omega
        let stScan : ScanState := { st with
          phase := .scanGate, scan := ⟨c.val, 1, 0, 0, 0, false, 0, false⟩ }
        have hscanRun := scanOr_then_det M cSpace At Dt targetAccept w hseed hiso
          c hcL stScan 1 T_rest K_next hctx.of_eq rfl rfl fun res hF hMW _ dFin => by
            set stRet := mkScanRet (gatesW M cSpace At Dt w) stScan res dFin
            by_cases hcEval : C.Eval c
            · have hrf : res.found = true := hF.mpr hcEval
              have hgEval : C.Eval gFin := (C.eval_andUnary hk).mpr hcEval
              have hstR : (scanMachine M cSpace targetAccept).stepState w stRet [] false =
                  { stRet with
                    phase := .outerLoop,
                    outer := { stRet.outer with
                      nextCount := st.outer.nextCount + 1,
                      nextSum := st.outer.nextSum + (wt gFin + res.minW),
                      outerGate := g0 + 1 } } := by
                simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, stRet,
                  mkScanRet, stScan, hOG, hrf, hwtEq]
              rw [hstR]
              exact hAdvAdd stRet hctx.of_eq hmode hgEval _
                (by rw [hMW hcEval, C.minWeight_andUnary wt hk hgEval hcEval])
            · have hrf : res.found = false := Bool.eq_false_iff.mpr (mt hF.mp hcEval)
              have hstR : (scanMachine M cSpace targetAccept).stepState w stRet [] false =
                  { stRet with
                    phase := .outerLoop, outer := { stRet.outer with outerGate := g0 + 1 } } := by
                simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, stRet,
                  mkScanRet, stScan, hOG, hrf]
              rw [hstR]
              exact hAdvSkip stRet hctx.of_eq hmode rfl rfl
                (fun h => hcEval ((C.eval_andUnary hk).mp h))
        exact scan_det_le M cSpace targetAccept w hdet (st' := stScan)
          (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, hph,
            hctx.cfg_eq, hctx.layerM_eq, cfgW_fields, hmode, hOG, hgLt, hlayEq, hlay,
            htag1, hc1, stScan])
          rfl hscanRun (by
            rw [Nat.add_mul, one_mul]
            dsimp only [T_rest, sweepStepTime]
            omega)
      -- Subcase 2: binary AND gate — scan left child `l` (slot 2), then right child `r` (slot 3).
      | binary l r =>
        obtain ⟨htag2, hc1, hc2⟩ := hgk
        have hlr := C.layer_andBinary hk
        have hlL : C.layer l = 2 * m + 2 := by
          have := hlr.1
          omega
        have hrL : C.layer r = 2 * m + 2 := by
          have := hlr.2
          omega
        let stScan1 : ScanState := { st with
          phase := .scanGate, scan := ⟨l.val, 2, 0, 0, 0, false, 0, false⟩ }
        let T_afterL := scanTotalTime M cSpace At Dt w + (T_rest + 1)
        have hscan1 := scanOr_then_det M cSpace At Dt targetAccept w hseed hiso
          l hlL stScan1 2 T_afterL K_next hctx.of_eq rfl rfl fun resL hFL hMWL _ dFinL => by
            set stRet1 := mkScanRet (gatesW M cSpace At Dt w) stScan1 resL dFinL
            by_cases hlEval : C.Eval l
            · have hrfL : resL.found = true := hFL.mpr hlEval
              let stScan2 : ScanState := { stRet1 with
                phase := .scanGate,
                outer := { stRet1.outer with andLeftW := resL.minW },
                scan := ⟨r.val, 3, 0, 0, 0, false, 0, false⟩ }
              have hstR1 :
                  (scanMachine M cSpace targetAccept).stepState w stRet1 [] false = stScan2 := by
                simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, stRet1,
                  mkScanRet, stScan1, stScan2, hctx.cfg_eq, cfgW_fields, hOG, hrfL, hc2]
              rw [hstR1]
              exact scanOr_then_det M cSpace At Dt targetAccept w hseed hiso
                r hrL stScan2 3 T_rest K_next hctx.of_eq rfl rfl fun resR hFR hMWR _ dFinR => by
                  set stRet2 := mkScanRet (gatesW M cSpace At Dt w) stScan2 resR dFinR
                  by_cases hrEval : C.Eval r
                  · have hrfR : resR.found = true := hFR.mpr hrEval
                    have hgEval : C.Eval gFin := (C.eval_andBinary hk).mpr ⟨hlEval, hrEval⟩
                    have hstR2 : (scanMachine M cSpace targetAccept).stepState w stRet2 [] false =
                        { stRet2 with
                          phase := .outerLoop,
                          outer := { stRet2.outer with
                            nextCount := st.outer.nextCount + 1,
                            nextSum := st.outer.nextSum + (wt gFin + resL.minW + resR.minW),
                            outerGate := g0 + 1 } } := by
                      simp [CountingStackMachine.stepState, scanMachine, scanNextPhase,
                        stRet2, stScan2, stRet1, mkScanRet, stScan1, hOG, hrfR, hwtEq]
                    rw [hstR2]
                    exact hAdvAdd stRet2 hctx.of_eq hmode hgEval _
                      (by rw [hMWL hlEval, hMWR hrEval,
                        C.minWeight_andBinary wt hk hgEval hlEval hrEval])
                  · have hrfR : resR.found = false := Bool.eq_false_iff.mpr (mt hFR.mp hrEval)
                    have hstR2 : (scanMachine M cSpace targetAccept).stepState w stRet2 [] false =
                        { stRet2 with
                          phase := .outerLoop,
                          outer := { stRet2.outer with outerGate := g0 + 1 } } := by
                      simp [CountingStackMachine.stepState, scanMachine, scanNextPhase,
                        stRet2, stScan2, stRet1, mkScanRet, stScan1, hOG, hrfR]
                    rw [hstR2]
                    exact hAdvSkip stRet2 hctx.of_eq hmode rfl rfl
                      (fun h => hrEval ((C.eval_andBinary hk).mp h).2)
            · have hrfL : resL.found = false := Bool.eq_false_iff.mpr (mt hFL.mp hlEval)
              have hstR1 : (scanMachine M cSpace targetAccept).stepState w stRet1 [] false =
                  { stRet1 with
                    phase := .outerLoop, outer := { stRet1.outer with outerGate := g0 + 1 } } := by
                simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, stRet1,
                  mkScanRet, stScan1, hOG, hrfL]
              rw [hstR1]
              exact (hAdvSkip stRet1 hctx.of_eq hmode rfl rfl
                (fun h => hlEval ((C.eval_andBinary hk).mp h).1)).mono
                ((Nat.le_add_right _ 1).trans (Nat.le_add_left _ _))
        exact scan_det_le M cSpace targetAccept w hdet (st' := stScan1)
          (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, hph,
            hctx.cfg_eq, hctx.layerM_eq, cfgW_fields, hmode, hOG, hgLt, hlayEq, hlay,
            htag2, hc1, stScan1])
          rfl hscan1 (by
            rw [Nat.add_mul, one_mul]
            dsimp only [T_afterL, T_rest, sweepStepTime]
            omega)
    -- Gate `gFin` is not at layer `2 * m + 3`: skip in 1 step.
    · let stNext : ScanState := { st with outer := { st.outer with outerGate := g0 + 1 } }
      exact scan_det_le M cSpace targetAccept w hdet (st' := stNext)
        (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, hph,
          hctx.cfg_eq, hctx.layerM_eq, cfgW_fields, hmode, hOG, hgLt, hlayEq, hlay, stNext])
        (by simp [stNext, scanMachine, scanStackOp, hph, applySafeStackOp])
        (hAdvEval stNext hctx.of_eq hmode rfl hph
          (by simp only [stNext, hlay, false_and, ↓reduceIte, add_zero])
          (by simp only [stNext, hlay, false_and, ↓reduceDIte, add_zero]))
        (by
          rw [Nat.add_mul, one_mul]
          dsimp only [T_rest, sweepStepTime]
          omega)

/-! ### Layer loop, seed loop, and end-to-end exact count -/

/-- Complete layer loop for a single seed starting from AND-layer `m ≤ R + 1`. -/
private theorem layerLoop_lift {seed : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    {T_tie K_tie : ℕ} :
    ∀ (rem m : ℕ), m + rem = roundsW At Dt w + 1 →
      (circuitW M cSpace At Dt w).IsMinIsolatingUpTo (weightW M cSpace At Dt w seed hseed)
        (2 * m + 1) →
      ∀ (st : ScanState),
        LayerCtx M cSpace At Dt w hseed m st →
        st.phase = .outerLoop →
        st.outer.outerMode = 0 →
        st.outer.outerGate = 0 →
        (¬(circuitW M cSpace At Dt w).IsMinIsolating (weightW M cSpace At Dt w seed hseed) →
          seed + 1 < 2 ^ seedLenW M cSpace At Dt w) →
        (¬(circuitW M cSpace At Dt w).IsMinIsolating (weightW M cSpace At Dt w seed hseed) →
          seed + 1 < 2 ^ seedLenW M cSpace At Dt w →
          ∀ stSeed : ScanState,
            stSeed.cfg = cfgW M cSpace At Dt w →
            stSeed.phase = .initSeed →
            stSeed.outer.seed = seed + 1 →
            RunsTo (scanMachine M cSpace targetAccept) w T_tie stSeed [] K_tie) →
        RunsTo (scanMachine M cSpace targetAccept) w
          ((rem + 1) * oneLayerTime M cSpace At Dt w + T_tie) st []
          (if (circuitW M cSpace At Dt w).IsMinIsolating (weightW M cSpace At Dt w seed hseed) then
             if ((circuitW M cSpace At Dt w).Eval
                 (balancedOutputGate (surfW M cSpace w) (roundsW At Dt w)) ↔
                 targetAccept = true) then 1 else 0
           else K_tie) := by
  classical
  let C := circuitW M cSpace At Dt w
  let wt := weightW M cSpace At Dt w seed hseed
  intro rem
  induction rem with
  -- Base case: top AND layer `m = R + 1`, a tie-free scan certifies `IsMinIsolating`.
  | zero =>
    intro m hmEq hiso st hctx hph hmode hOG hNotIsoLt hTieCont
    have hmTop : m = roundsW At Dt w + 1 := by omega
    have hisoIff : C.IsMinIsolating wt ↔ ¬HasLayerTieFrom M cSpace At Dt w hseed m 0 := by
      refine ⟨fun hIso ⟨g, _, hlay, ht⟩ => C.not_hasOrTie_of_isMinIsolating wt hIso
        ((circuitW_inNormalForm M cSpace At Dt w).or_of_pos_even (by omega)
          ⟨m + 1, by omega⟩) ht,
        fun hno g hg => C.isMinIsolatingUpTo_succ_of_not_hasOrTie wt
          (circuitW_inNormalForm M cSpace At Dt w) hiso
          (fun x hx ht => hno ⟨x, Nat.zero_le _, hx, ht⟩) g
          (by
            have hgl : C.layer g ≤ 2 * roundsW At Dt w + 4 := balancedCircuitFin_layer_le g
            omega) hg⟩
    have hrun := tieSweep_lift M cSpace At Dt targetAccept w hseed (by omega) hiso
      (T_tie := T_tie) (T_next := 0) (K_tie := K_tie) (K_next := 0)
      (gatesW M cSpace At Dt w) 0 (zero_add _) st hctx hmode hOG hph
      (fun htie => hTieCont (mt hisoIff.mp (not_not.mpr htie)))
      (fun _ h => by omega) (fun _ => Nat.zero_le _)
      (fun h => hNotIsoLt (mt hisoIff.mp (not_not.mpr h)))
    refine hrun.mono_eq (by
      dsimp only [oneLayerTime]
      omega) ?_
    by_cases hisoFull : C.IsMinIsolating wt
    · have hno : ¬HasLayerTieFrom M cSpace At Dt w hseed m 0 := hisoIff.mp hisoFull
      dsimp only [C, wt] at hisoFull hno ⊢
      simp only [hisoFull, hno, ↓reduceIte]
      simp only [hmTop, ↓reduceIte]
    · have hyes : HasLayerTieFrom M cSpace At Dt w hseed m 0 := by
        by_contra hno
        exact hisoFull (hisoIff.mpr hno)
      dsimp only [C, wt] at hisoFull hyes ⊢
      simp only [hisoFull, hyes, ↓reduceIte]
  -- Inductive step: `m < R + 1`, either abort on a tie or build layer `m + 1` and recurse.
  | succ rem ih =>
    intro m hmEq hiso st hctx hph hmode hOG hNotIsoLt hTieCont
    have hmLt : m < roundsW At Dt w + 1 := by omega
    let K_ans := if C.IsMinIsolating wt then
      if (C.Eval (balancedOutputGate (surfW M cSpace w) (roundsW At Dt w)) ↔ targetAccept = true)
      then 1 else 0 else K_tie
    by_cases htieM : HasLayerTieFrom M cSpace At Dt w hseed m 0
    · have hnotIso : ¬C.IsMinIsolating wt := fun hIso =>
        let ⟨g, _, hlay, ht⟩ := htieM
        C.not_hasOrTie_of_isMinIsolating wt hIso
          ((circuitW_inNormalForm M cSpace At Dt w).or_of_pos_even (by omega)
            ⟨m + 1, by omega⟩) ht
      have hrun := tieSweep_lift M cSpace At Dt targetAccept w hseed (by omega) hiso
        (T_tie := T_tie) (T_next := 0) (K_tie := K_tie) (K_next := K_ans)
        (gatesW M cSpace At Dt w) 0 (zero_add _) st hctx hmode hOG hph
        (fun _ => hTieCont hnotIso)
        (fun hno => absurd htieM hno) (fun h => by omega) (fun _ => hNotIsoLt hnotIso)
      refine hrun.mono_eq (by
        have : 1 * oneLayerTime M cSpace At Dt w ≤ (rem + 1 + 1) * oneLayerTime M cSpace At Dt w :=
          Nat.mul_le_mul_right _ (by omega)
        dsimp only [oneLayerTime] at this ⊢
        omega) (by simp only [C, wt, htieM, hnotIso, ↓reduceIte])
    · have hisoNext : C.IsMinIsolatingUpTo wt (2 * (m + 1) + 1) :=
        C.isMinIsolatingUpTo_succ_of_not_hasOrTie wt (circuitW_inNormalForm M cSpace At Dt w) hiso
          fun g hgl ht => htieM ⟨g, Nat.zero_le _, hgl, ht⟩
      let T_nextLayer := (rem + 1) * oneLayerTime M cSpace At Dt w + T_tie
      let T_build := gatesW M cSpace At Dt w * sweepStepTime M cSpace At Dt w + 4 + T_nextLayer
      have hrun := tieSweep_lift M cSpace At Dt targetAccept w hseed (by omega) hiso
        (T_tie := T_tie) (T_next := T_build) (K_tie := K_tie) (K_next := K_ans)
        (gatesW M cSpace At Dt w) 0 (zero_add _) st hctx hmode hOG hph
        (fun h => absurd h htieM)
        (fun _ _ stBuild h1 h2 h3 =>
          buildNextSweep_lift M cSpace At Dt targetAccept w hseed hiso
            (T_next := T_nextLayer) (K_next := K_ans) (gatesW M cSpace At Dt w) 0 (zero_add _)
            stBuild
            ⟨h1, h3 ▸ hctx.seed_eq, h3 ▸ hctx.layerM_eq, h3 ▸ hctx.curCount_eq,
              h3 ▸ hctx.curSum_eq⟩
            (h3 ▸ rfl) (h3 ▸ rfl) h2 ⟨h3 ▸ rfl, h3 ▸ rfl⟩
            fun stAdv hctxAdv ha2 ha7 ha8 =>
              ih (m + 1) (by omega) hisoNext stAdv hctxAdv ha2 ha7 ha8 hNotIsoLt hTieCont)
        (fun h => by omega) (fun h => absurd h htieM)
      refine hrun.mono_eq (by
        have hmax : max T_tie T_build = T_build :=
          max_eq_right ((Nat.le_add_left T_tie _).trans (Nat.le_add_left _ _))
        rw [hmax, Nat.add_mul, one_mul]
        dsimp only [T_build, T_nextLayer, oneLayerTime]
        omega)
        (by
          dsimp only [K_ans, C, wt] at htieM ⊢
          simp only [htieM, show m ≠ roundsW At Dt w + 1 by omega, ↓reduceIte])

/-- Single seed iteration starting from `.initSeed` into `layerLoop_lift`. -/
private theorem initSeed_layerLoop {seed T_tie K_tie : ℕ}
    (hseed : seed < 2 ^ seedLenW M cSpace At Dt w) (st : ScanState)
    (hcfg : st.cfg = cfgW M cSpace At Dt w) (hph : st.phase = .initSeed)
    (hsd : st.outer.seed = seed)
    (hNotIsoLt : ¬(circuitW M cSpace At Dt w).IsMinIsolating
      (weightW M cSpace At Dt w seed hseed) → seed + 1 < 2 ^ seedLenW M cSpace At Dt w)
    (hTieCont : ¬(circuitW M cSpace At Dt w).IsMinIsolating
      (weightW M cSpace At Dt w seed hseed) →
      seed + 1 < 2 ^ seedLenW M cSpace At Dt w →
      ∀ stNext : ScanState,
        stNext.cfg = cfgW M cSpace At Dt w → stNext.phase = .initSeed →
        stNext.outer.seed = seed + 1 →
        RunsTo (scanMachine M cSpace targetAccept) w T_tie stNext [] K_tie) :
    RunsTo (scanMachine M cSpace targetAccept) w (oneSeedTime M cSpace At Dt w + T_tie) st []
      (if (circuitW M cSpace At Dt w).IsMinIsolating (weightW M cSpace At Dt w seed hseed) then
         if ((circuitW M cSpace At Dt w).Eval
             (balancedOutputGate (surfW M cSpace w) (roundsW At Dt w)) ↔
             targetAccept = true) then 1 else 0
       else K_tie) := by
  let C := circuitW M cSpace At Dt w
  let g1 : Fin (gatesW M cSpace At Dt w) :=
    balancedGateEquivFin (surfW M cSpace w) (roundsW At Dt w) .andTrue
  have hwt1 : evalGateWeight st.cfg st.outer.seed 1 = weightW M cSpace At Dt w seed hseed g1 := by
    rw [hcfg, hsd, ← balancedGateEquivFin_andTrue (surfW M cSpace w) (roundsW At Dt w)]
    exact evalGateWeight_eq_wt M cSpace At Dt w hseed g1
  have hsum0 : C.layerSummary (weightW M cSpace At Dt w seed hseed) 0 =
      ⟨1, weightW M cSpace At Dt w seed hseed g1⟩ :=
    balancedCircuitFin_layerSummary_zero _ (wt_leaf_zero M cSpace At Dt w hseed)
  let stOut : ScanState := { st with
    phase := .outerLoop
    outer := { st.outer with
      layerM := 0, curCount := 1, curSum := weightW M cSpace At Dt w seed hseed g1,
      outerMode := 0, outerGate := 0, nextCount := 0, nextSum := 0, andLeftW := 0 } }
  exact scan_det_le M cSpace targetAccept w (hph ▸ rfl) (st' := stOut)
    (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, hph, hwt1, stOut])
    rfl
    (layerLoop_lift M cSpace At Dt targetAccept w hseed (T_tie := T_tie) (K_tie := K_tie)
      (roundsW At Dt w + 1) 0 (zero_add _)
      (C.isMinIsolatingUpTo_one (weightW M cSpace At Dt w seed hseed)
        (circuitW_inNormalForm M cSpace At Dt w))
      stOut ⟨hcfg, hsd, rfl, congrArg LayerSummary.count hsum0.symm,
        congrArg LayerSummary.sum hsum0.symm⟩
      rfl rfl rfl hNotIsoLt hTieCont)
    (by
      have hR2 : roundsW At Dt w + 1 + 1 = roundsW At Dt w + 2 := by omega
      rw [hR2]
      dsimp only [oneSeedTime]
      omega)

/-- Seed loop starting from `.initSeed` at `seed ≤ sStar < 2 ^ seedLenW`, where `sStar` is
min-isolating. -/
private theorem seedLoop_lift {sStar : ℕ} (hsStarLt : sStar < 2 ^ seedLenW M cSpace At Dt w)
    (hsStarIso : (circuitW M cSpace At Dt w).IsMinIsolating
      (weightW M cSpace At Dt w sStar hsStarLt)) :
    ∀ (d seed : ℕ), seed + d = sStar →
      ∀ (st : ScanState),
        st.cfg = cfgW M cSpace At Dt w →
        st.phase = .initSeed →
        st.outer.seed = seed →
        RunsTo (scanMachine M cSpace targetAccept) w ((d + 1) * oneSeedTime M cSpace At Dt w) st []
          (if ((circuitW M cSpace At Dt w).Eval
              (balancedOutputGate (surfW M cSpace w) (roundsW At Dt w)) ↔
              targetAccept = true) then 1 else 0) := by
  intro d
  induction d with
  | zero =>
    intro seed hsdEq st hcfg hph hsd
    have hEq : seed = sStar := by omega
    subst hEq
    exact (initSeed_layerLoop M cSpace At Dt targetAccept w hsStarLt st hcfg hph hsd
      (T_tie := 0) (K_tie := 0) (fun h => absurd hsStarIso h) (fun h => absurd hsStarIso h)).mono_eq
      (by simp) (by simp only [hsStarIso, ↓reduceIte])
  | succ d ih =>
    intro seed hsdEq st hcfg hph hsd
    have hseedLt : seed < 2 ^ seedLenW M cSpace At Dt w := by omega
    exact (initSeed_layerLoop M cSpace At Dt targetAccept w hseedLt st hcfg hph hsd
      (T_tie := (d + 1) * oneSeedTime M cSpace At Dt w)
      (K_tie := if ((circuitW M cSpace At Dt w).Eval
        (balancedOutputGate (surfW M cSpace w) (roundsW At Dt w)) ↔
        targetAccept = true) then 1 else 0)
      (fun _ => by omega)
      (fun _ _ stNext hn1 hn2 hn3 => ih (seed + 1) (by omega) stNext hn1 hn2 hn3)).mono_eq
      (by rw [Nat.add_mul (d + 1) 1, one_mul, Nat.add_comm])
      (by split_ifs <;> rfl)

/-- End-to-end halting and exact accepting-branch count on any input `w` for which `M` runs in
space `sN cSpace w` and time `At * (w.length + 1) ^ Dt`. -/
theorem scanMachine_haltsIn_and_countAccept
    (hs : M.RunsInSpace w (sN cSpace w))
    (ht : M.RunsInTime w (At * (w.length + 1) ^ Dt)) :
    RunsTo (scanMachine M cSpace targetAccept) w (totalAbsTime M cSpace At Dt w)
      (initScanState M cSpace At Dt w) []
      (if (M.Accepts w ↔ targetAccept = true) then 1 else 0) := by
  obtain ⟨seedFn, hisoFn⟩ :=
    (circuitW M cSpace At Dt w).exists_generatedGateWeight_isMinIsolating
      (circuitW_inNormalForm M cSpace At Dt w)
  let sFin := BitString.equivFin (seedLenW M cSpace At Dt w) seedFn
  have hiso : (circuitW M cSpace At Dt w).IsMinIsolating
      (weightW M cSpace At Dt w sFin.val sFin.isLt) := by
    have hη : (⟨sFin.val, sFin.isLt⟩ : Fin (2 ^ seedLenW M cSpace At Dt w)) = sFin := rfl
    simpa only [weightW, hη, sFin, Equiv.symm_apply_apply] using hisoFn
  exact (seedLoop_lift M cSpace At Dt targetAccept w sFin.isLt hiso sFin.val 0 (zero_add _)
    (initScanState M cSpace At Dt w) rfl rfl rfl).mono_eq
    (by
      have h1 : sFin.val + 1 ≤ 2 ^ seedLenW M cSpace At Dt w := sFin.isLt
      have h2 := Nat.mul_le_mul_right (oneSeedTime M cSpace At Dt w) h1
      dsimp only [totalAbsTime]
      omega)
    (by simp only [auxPDA_balancedCircuitFin_iff M w hs ht])

end OuterLoopProofs

end Cslib.Complexity.LogCFL.UniformScan
