/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan.Defs
public import CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan.Dfs
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Double-Counting OR-Gate Scan Correctness for `UniformScan`

Proves that the `.scanGate` loop of `scanMachine` implements Reinhardt–Allender's layer-by-layer
double-counting scan for any OR gate `targetOr` at layer `2 * m + 2`, assuming the current seed
weight `weightW` is min-isolating through layer `2 * m + 1`.

## Main definitions

* `Cslib.Complexity.LogCFL.UniformScan.scanOneCandTime`: step bound per scanned candidate gate.
* `Cslib.Complexity.LogCFL.UniformScan.scanTotalTime`: step bound for a full OR-gate scan across
  all `gatesW` candidate gates.

## Main results

* `Cslib.Complexity.LogCFL.UniformScan.scanOr_then_det`: starting from `.scanGate` with zeroed scan
  accumulators, runs the double-counting OR-gate scan to `.scanReturn` (recording exact `Eval`,
  `minWeight`, and `HasOrTie` for `targetOr`) and fires the deterministic `.scanReturn` dispatch.

## Implementation notes

The backward induction `scanGate_lift` packages the candidate-prefix accumulators (`seenCount`,
`seenSum`, and the folded `ScanOrResult`) into the private structure `ScanPrefixInv`, factoring the
shared prefix-extension update (`ScanPrefixInv.extend`) across both skip and DFS transitions.

## References

* [K. Reinhardt, E. Allender, *Making Nondeterminism Unambiguous*, SIAM J. Comput. 29(4),
  Theorem 4.1][ReinhardtAllender2000]
-/

public section

namespace Cslib.Complexity.LogCFL.UniformScan

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.Complexity.LogCFL.BalancedEncoding
open _root_.Turing _root_.Turing.AuxPDA

section OrScanProofs

attribute [local instance low] Classical.propDecidable

variable {k : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]
variable (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ) (targetAccept : Bool) (w : List Bool)

/-- Step bound for scanning a single candidate gate during `.scanGate`. -/
noncomputable abbrev scanOneCandTime : ℕ :=
  dfsTime (cfgW M cSpace At Dt w).gateBits (2 * roundsW At Dt w + 3) + 6

/-- Step bound for a complete OR-gate scan across all `gatesW` gates. -/
noncomputable abbrev scanTotalTime : ℕ :=
  gatesW M cSpace At Dt w * scanOneCandTime M cSpace At Dt w + 2

/-! ### Prefix-accumulator invariant and transcript extension helpers -/

/-- OR-gate scan fold result produced by scanning all candidates under a layer-`m` transcript. -/
private noncomputable abbrev transcriptOrResult
    {seed m : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (targetOr : Fin (gatesW M cSpace At Dt w))
    (τ : ScanLayerTranscript (circuitW M cSpace At Dt w) m) : ScanOrResult :=
  scanOrFold ((List.finRange (gatesW M cSpace At Dt w)).map fun u =>
    if (circuitW M cSpace At Dt w).orChild targetOr u then
      (τ.choice u).map (ProofTree.weight (weightW M cSpace At Dt w seed hseed))
    else none)

/-- Extend a partial transcript `pre` at candidate index `uJ` with `val`. -/
private abbrev extPre {N : ℕ} {C : LayeredSemiUnboundedCircuit (Fin N)}
    (pre : (u : Fin N) → Option (ProofTree C u)) (uJ : Fin N)
    (val : Option (ProofTree C uJ)) (u : Fin N) : Option (ProofTree C u) :=
  if h : u = uJ then h ▸ val else pre u

private lemma map_take_succ_extPre {N : ℕ} {C : LayeredSemiUnboundedCircuit (Fin N)}
    {j : ℕ} (hjLt : j < N) (pre : (u : Fin N) → Option (ProofTree C u)) {β : Type}
    (f : (u : Fin N) → Option (ProofTree C u) → β)
    (val : Option (ProofTree C ⟨j, hjLt⟩)) :
    ((List.finRange N).take (j + 1)).map (fun u => f u (extPre pre ⟨j, hjLt⟩ val u)) =
      ((List.finRange N).take j).map (fun u => f u (pre u)) ++ [f ⟨j, hjLt⟩ val] := by
  rw [List.take_succ_finRange hjLt, List.map_append, List.map_singleton]
  have hne : ∀ u ∈ (List.finRange N).take j, u ≠ ⟨j, hjLt⟩ := by
    intro u hu hEq
    subst hEq
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hu
    have hiJ : i < j := by
      simp only [List.length_take, List.length_finRange] at hi
      omega
    have : i = j := by
      have := congrArg Fin.val hget
      simpa [List.getElem_take, hiJ] using this
    omega
  congr 1
  · exact List.map_congr_left fun u hu => by simp [extPre, hne u hu]
  · simp only [extPre, ↓reduceDIte]

private lemma mkScanRet_congr {N : ℕ} {st st' : ScanState} {res : ScanOrResult} {dFin : DfsState}
    (h1 : st'.cfg = st.cfg) (h2 : st'.resultAccept = st.resultAccept)
    (h3 : st'.outer = st.outer) (h4 : st'.scan.targetOr = st.scan.targetOr)
    (h5 : st'.scan.scanSlot = st.scan.scanSlot) :
    mkScanRet N st' res dFin = mkScanRet N st res dFin := by
  cases st
  cases st'
  simp only [mkScanRet, ScanState.mk.injEq, ScanAcc.mk.injEq, true_and,
    and_true] at h1 h2 h3 h4 h5 ⊢
  exact ⟨h1, h2, h3, h4, h5, congrArg OuterState.curCount h3, congrArg OuterState.curSum h3⟩

/-- Accumulator invariant at candidate index `j` of an OR-gate scan under partial transcript
`pre`. -/
private structure ScanPrefixInv {seed : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w) (m : ℕ)
    (targetOr : Fin (gatesW M cSpace At Dt w)) (j : ℕ) (st : ScanState)
    (pre : (u : Fin (gatesW M cSpace At Dt w)) → Option (ProofTree (circuitW M cSpace At Dt w) u)) :
    Prop where
  none_of_ne : ∀ u : Fin (gatesW M cSpace At Dt w), u.val < j →
    (circuitW M cSpace At Dt w).layer u ≠ 2 * m + 1 → pre u = none
  layerCtx : LayerCtx M cSpace At Dt w hseed m st
  phase_eq : st.phase = .scanGate
  targetOr_eq : st.scan.targetOr = targetOr.val
  candU_eq : st.scan.candU = j
  seenCount_eq : st.scan.seenCount =
    (((List.finRange (gatesW M cSpace At Dt w)).take j).map fun u =>
      if (pre u).isSome then 1 else 0).sum
  seenSum_eq : st.scan.seenSum =
    (((List.finRange (gatesW M cSpace At Dt w)).take j).map fun u =>
      (pre u).elim 0 (ProofTree.weight (weightW M cSpace At Dt w seed hseed))).sum
  res_eq : (⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩ : ScanOrResult) =
    scanOrFold (((List.finRange (gatesW M cSpace At Dt w)).take j).map fun u =>
      if (circuitW M cSpace At Dt w).orChild targetOr u then
        (pre u).map (ProofTree.weight (weightW M cSpace At Dt w seed hseed))
      else none)

section ScanPrefixInvMethods

variable {M : AuxPDA k Bool StackSym State} {cSpace At Dt : ℕ} {w : List Bool}

private lemma ScanPrefixInv.extend {seed m j : ℕ}
    {hseed : seed < 2 ^ seedLenW M cSpace At Dt w} {targetOr : Fin (gatesW M cSpace At Dt w)}
    {st stNext : ScanState}
    {pre : (u : Fin (gatesW M cSpace At Dt w)) → Option (ProofTree (circuitW M cSpace At Dt w) u)}
    (hinv : ScanPrefixInv M cSpace At Dt w hseed m targetOr j st pre)
    (hjLt : j < gatesW M cSpace At Dt w)
    (val : Option (ProofTree (circuitW M cSpace At Dt w) ⟨j, hjLt⟩))
    (hval : (circuitW M cSpace At Dt w).layer ⟨j, hjLt⟩ ≠ 2 * m + 1 → val = none)
    (hctx : LayerCtx M cSpace At Dt w hseed m stNext)
    (hph : stNext.phase = .scanGate)
    (htgt : stNext.scan.targetOr = targetOr.val)
    (hU : stNext.scan.candU = j + 1)
    (hSC : stNext.scan.seenCount = st.scan.seenCount + if val.isSome then 1 else 0)
    (hSS : stNext.scan.seenSum =
      st.scan.seenSum + val.elim 0 (ProofTree.weight (weightW M cSpace At Dt w seed hseed)))
    (hRes : (⟨stNext.scan.gFound, stNext.scan.gMinW, stNext.scan.gTie⟩ : ScanOrResult) =
      match (if (circuitW M cSpace At Dt w).orChild targetOr ⟨j, hjLt⟩ then
        val.map (ProofTree.weight (weightW M cSpace At Dt w seed hseed)) else none) with
      | none => ⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩
      | some wu => (⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩ : ScanOrResult).update wu) :
    ScanPrefixInv M cSpace At Dt w hseed m targetOr (j + 1) stNext
      (extPre pre ⟨j, hjLt⟩ val) where
  none_of_ne u hu hne := by
    dsimp only [extPre]
    split_ifs with h1
    · subst h1
      exact hval hne
    · exact hinv.none_of_ne u (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) (Fin.val_ne_of_ne h1)) hne
  layerCtx := hctx
  phase_eq := hph
  targetOr_eq := htgt
  candU_eq := hU
  seenCount_eq := by
    rw [map_take_succ_extPre hjLt pre (fun _ o => if o.isSome then 1 else 0), List.sum_append,
      List.sum_singleton, ← hinv.seenCount_eq]
    exact hSC
  seenSum_eq := by
    rw [map_take_succ_extPre hjLt pre
      (fun _ o => o.elim 0 (ProofTree.weight (weightW M cSpace At Dt w seed hseed))),
      List.sum_append, List.sum_singleton, ← hinv.seenSum_eq]
    exact hSS
  res_eq := by
    rw [map_take_succ_extPre hjLt pre (fun u o =>
      if (circuitW M cSpace At Dt w).orChild targetOr u then
        o.map (ProofTree.weight (weightW M cSpace At Dt w seed hseed))
      else none)]
    have hRes0 := hinv.res_eq
    simp only [scanOrFold, List.foldl_append, List.foldl_cons, List.foldl_nil] at hRes0 ⊢
    rw [← hRes0]
    exact hRes

end ScanPrefixInvMethods

/-! ### Backward induction for `.scanGate` and complete OR-gate scan -/

/-- Core backward induction for `.scanGate`: given a prefix `(seenCount, seenSum, res0)` coming from
some partial transcript `pre` on `< j` (so any extension matching `layerSummary m` must equal the
unique `τStar`), running from `candU = j` halts in `(N - j) * scanOneCandTime + 2 + T_ret` steps
and contributes `K_ret` iff `pre` agrees with `τStar` on `< j`. -/
private theorem scanGate_lift {seed m : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (hm : m ≤ roundsW At Dt w + 1)
    (hiso : (circuitW M cSpace At Dt w).IsMinIsolatingUpTo (weightW M cSpace At Dt w seed hseed)
      (2 * m + 1))
    (targetOr : Fin (gatesW M cSpace At Dt w))
    (τStar : ScanLayerTranscript (circuitW M cSpace At Dt w) m)
    (hτStar : τStar.summary (circuitW M cSpace At Dt w) (weightW M cSpace At Dt w seed hseed) =
      (circuitW M cSpace At Dt w).layerSummary (weightW M cSpace At Dt w seed hseed) m)
    (hτUniq : ∀ τ : ScanLayerTranscript (circuitW M cSpace At Dt w) m,
      τ.summary (circuitW M cSpace At Dt w) (weightW M cSpace At Dt w seed hseed) =
        (circuitW M cSpace At Dt w).layerSummary (weightW M cSpace At Dt w seed hseed) m →
        τ = τStar)
    {T_ret K_ret : ℕ} :
    ∀ (d j : ℕ), j + d = gatesW M cSpace At Dt w →
      ∀ (st : ScanState)
        (pre : (u : Fin (gatesW M cSpace At Dt w)) →
          Option (ProofTree (circuitW M cSpace At Dt w) u)),
        ScanPrefixInv M cSpace At Dt w hseed m targetOr j st pre →
        (∀ (dFin : DfsState),
          RunsTo (scanMachine M cSpace targetAccept) w T_ret
            (mkScanRet (gatesW M cSpace At Dt w) st
              (transcriptOrResult M cSpace At Dt w hseed targetOr τStar) dFin) [] K_ret) →
        RunsTo (scanMachine M cSpace targetAccept) w
          (d * scanOneCandTime M cSpace At Dt w + 2 + T_ret) st []
          (if (∀ u : Fin (gatesW M cSpace At Dt w), u.val < j → pre u = τStar.choice u)
            then K_ret else 0) := by
  let C := circuitW M cSpace At Dt w
  let wt := weightW M cSpace At Dt w seed hseed
  intro d
  induction d with
  -- Base case: `j = gatesW`, check `(seenCount, seenSum) = (curCount, curSum)` against `τStar`.
  | zero =>
    intro j hjd st pre hinv hRet
    have hjN : j = gatesW M cSpace At Dt w := by omega
    subst hjN
    have hctx := hinv.layerCtx
    let τ : ScanLayerTranscript C m := ⟨pre, fun u hne => hinv.none_of_ne u u.isLt hne⟩
    have htake : (List.finRange (gatesW M cSpace At Dt w)).take (gatesW M cSpace At Dt w) =
        List.finRange (gatesW M cSpace At Dt w) := List.take_of_length_le (by simp)
    have hτCount : st.scan.seenCount = (τ.summary C wt).count := by
      rw [hinv.seenCount_eq, htake, ← Fin.sum_univ_def]
      simp only [ScanLayerTranscript.summary, Finset.card_filter, τ]
    have hτSum : st.scan.seenSum = (τ.summary C wt).sum := by
      rw [hinv.seenSum_eq, htake, ← Fin.sum_univ_def]
      unfold ScanLayerTranscript.summary
      dsimp only [τ]
      refine Finset.sum_congr rfl fun u _ => ?_
      cases pre u <;> rfl
    have hmatchIff : (st.scan.seenCount = st.outer.curCount ∧ st.scan.seenSum = st.outer.curSum) ↔
        ∀ u : Fin (gatesW M cSpace At Dt w),
          u.val < gatesW M cSpace At Dt w → pre u = τStar.choice u := by
      rw [hτCount, hτSum, hctx.curCount_eq, hctx.curSum_eq]
      constructor
      · rintro ⟨hc, hs⟩ u _
        have hsumEq : τ.summary C wt = C.layerSummary wt m := by
          cases h1 : τ.summary C wt
          cases h2 : C.layerSummary wt m
          rw [h1, h2] at hc hs
          simp only at hc hs
          simp [hc, hs]
        exact congrArg (fun x => x.choice u) (hτUniq τ hsumEq)
      · intro hall
        have hτEq : τ = τStar := ScanLayerTranscript.ext fun u => hall u u.isLt
        rw [hτEq, hτStar]
        exact ⟨rfl, rfl⟩
    have hdet : st.phase.isDet = true := hinv.phase_eq ▸ rfl
    by_cases hgood : ∀ u : Fin (gatesW M cSpace At Dt w), u.val < gatesW M cSpace At Dt w →
        pre u = τStar.choice u
    · have hcond : st.scan.seenCount = st.outer.curCount ∧ st.scan.seenSum = st.outer.curSum :=
        hmatchIff.mpr hgood
      have hτEq : τ = τStar := ScanLayerTranscript.ext fun u => hgood u u.isLt
      let resStar := transcriptOrResult M cSpace At Dt w hseed targetOr τStar
      have hresStar : (⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩ : ScanOrResult) = resStar := by
        rw [hinv.res_eq, htake]
        have hpreEq : pre = τStar.choice := congrArg ScanLayerTranscript.choice hτEq
        simp [resStar, transcriptOrResult, hpreEq]
      have hstEq : ({ st with phase := .scanReturn } : ScanState) =
          mkScanRet (gatesW M cSpace At Dt w) st resStar st.dfs := by
        have hU := hinv.candU_eq
        cases st with
        | mk c p r o sc df =>
          cases sc
          simp only [mkScanRet, ScanState.mk.injEq, ScanAcc.mk.injEq, true_and,
            and_true] at hU hcond hresStar ⊢
          exact ⟨hU, hcond.1, hcond.2, congrArg ScanOrResult.found hresStar,
            congrArg ScanOrResult.minW hresStar, congrArg ScanOrResult.tie hresStar⟩
      have hret := hRet st.dfs
      rw [← hstEq] at hret
      refine (scan_det_le M cSpace targetAccept w hdet (st' := { st with phase := .scanReturn })
        (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, hinv.phase_eq,
          hctx.cfg_eq, cfgW_fields, hinv.candU_eq, hcond]) rfl hret (by omega)).mono_eq le_rfl
        (by simp only [eq_true hgood, ↓reduceIte])
    · have hncond : ¬(st.scan.seenCount = st.outer.curCount ∧ st.scan.seenSum = st.outer.curSum) :=
        mt hmatchIff.mp hgood
      refine (scan_det_le M cSpace targetAccept w hdet (st' := { st with phase := .haltReject })
        (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, hinv.phase_eq,
          hctx.cfg_eq, cfgW_fields, hinv.candU_eq, hncond]) rfl
        (haltReject_run M cSpace targetAccept w (T_ret + 1) _ [] rfl) (by omega)).mono_eq
        le_rfl (by simp only [hgood, ↓reduceIte])
  -- Inductive step: `j < gatesW`, inspect gate `uJ = ⟨j, hjLt⟩`.
  | succ d ih =>
    intro j hjd st pre hinv hRet
    have hjLt : j < gatesW M cSpace At Dt w := by omega
    have hctx := hinv.layerCtx
    let uJ : Fin (gatesW M cSpace At Dt w) := ⟨j, hjLt⟩
    have hdet : st.phase.isDet = true := hinv.phase_eq ▸ rfl
    have hlayEq : gateLayer (surfW M cSpace w) (roundsW At Dt w) j = C.layer uJ := gateLayer_eq uJ
    let stSkip : ScanState :=
      { st with phase := .scanGate, scan := { st.scan with candU := j + 1 } }
    have hRunSkip :
        RunsTo (scanMachine M cSpace targetAccept) w
          (d * scanOneCandTime M cSpace At Dt w + 2 + T_ret)
          stSkip [] (if (∀ u : Fin (gatesW M cSpace At Dt w), u.val < j + 1 →
            extPre pre uJ none u = τStar.choice u) then K_ret else 0) :=
      ih (j + 1) (by omega) stSkip (extPre pre uJ none)
        (hinv.extend hjLt none (fun _ => rfl) hctx.of_eq rfl hinv.targetOr_eq rfl (by simp [stSkip])
          (by simp [stSkip]) (by simp [stSkip]))
        fun dFin => by
          rw [mkScanRet_congr rfl rfl rfl rfl rfl]
          exact hRet dFin
    have hiff_extNone (hτK : τStar.choice uJ = none) :
        (∀ u : Fin (gatesW M cSpace At Dt w), u.val < j + 1 →
          extPre pre uJ none u = τStar.choice u) ↔
          (∀ u : Fin (gatesW M cSpace At Dt w), u.val < j → pre u = τStar.choice u) := by
      constructor
      · intro h u hu
        have hne : u ≠ uJ := fun heq => by
          subst heq
          exact Nat.lt_irrefl _ hu
        simpa [extPre, hne] using h u (Nat.lt_succ_of_lt hu)
      · intro h u hu
        dsimp only [extPre]
        split_ifs with h1
        · subst h1
          exact hτK.symm
        · exact h u (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) (Fin.val_ne_of_ne h1))
    by_cases hlay : C.layer uJ = 2 * m + 1
    -- Branch 1: `uJ` is at layer `2 * m + 1` — branch `false` (skip) vs `true` (DFS + OR-check).
    · let stBr : ScanState := { st with phase := .scanBranch }
      let stDfs : ScanState :=
        { st with phase := .dfsStep, dfs := { st.dfs with dfsCur := j, dfsW := 0 } }
      let T_afterDfs := (d * scanOneCandTime M cSpace At Dt w + 2 + T_ret) + 3
      let K_dfs : ℕ → ℕ := fun wAcc =>
        if (∀ u : Fin (gatesW M cSpace At Dt w), u.val < j → pre u = τStar.choice u) ∧
           (∃ t : ProofTree C uJ, τStar.choice uJ = some t ∧ t.weight wt = wAcc) then K_ret else 0
      -- Min-isolation implies any proof tree for `uJ` matching `tStar.weight` equals `tStar`.
      have huniqTree {t tStar : ProofTree C uJ} (hτK : τStar.choice uJ = some tStar)
          (hwt : t.weight wt = tStar.weight wt) : t = tStar := by
        have hevalK : C.Eval uJ := (C.eval_iff_nonempty_proofTree uJ).mpr ⟨t⟩
        obtain ⟨tStar', htStar', htStarW⟩ := (C.layerTranscript_choice_spec wt m hiso hτStar uJ).1
          ⟨hlay, hevalK⟩
        have htEq : tStar' = tStar := Option.some.inj (htStar'.symm.trans hτK)
        subst htEq
        obtain ⟨_, _, huniq0⟩ := hiso uJ hlay.le hevalK
        exact (huniq0 t ((C.isMinOn_iff_weight_eq_minWeight wt hevalK t).mpr
          (hwt.trans htStarW))).trans
          (huniq0 tStar' ((C.isMinOn_iff_weight_eq_minWeight wt hevalK tStar').mpr htStarW)).symm
      have htreeMatch (t : ProofTree C uJ) :
          (∀ u : Fin (gatesW M cSpace At Dt w), u.val < j + 1 →
            extPre pre uJ (some t) u = τStar.choice u) ↔
            ((∀ u : Fin (gatesW M cSpace At Dt w), u.val < j → pre u = τStar.choice u) ∧
              ∃ t' : ProofTree C uJ, τStar.choice uJ = some t' ∧ t'.weight wt = t.weight wt) := by
        constructor
        · intro hall
          refine ⟨fun u hu => by
            have hne : u ≠ uJ := fun heq => by
              subst heq
              exact Nat.lt_irrefl _ hu
            simpa [extPre, hne] using hall u (Nat.lt_succ_of_lt hu), t, ?_, rfl⟩
          simpa [extPre] using (hall uJ (Nat.lt_succ_self j)).symm
        · rintro ⟨hpre, t', ht', hwt⟩
          have htt : t = t' := huniqTree ht' hwt.symm
          intro u hu
          dsimp only [extPre]
          split_ifs with h1
          · subst h1
            simpa [htt] using ht'.symm
          · exact hpre u (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) (Fin.val_ne_of_ne h1))
      -- Run DFS on `uJ`, then `.orCheck1 -> .orCheck2 -> .scanGate` and invoke `ih`.
      let _ : Fintype (ProofTree C uJ) := Fintype.ofFinite _
      have hdfs := dfs_lift M cSpace At Dt targetAccept w hseed (2 * m + 1) uJ hlay stDfs []
        T_afterDfs K_dfs hctx.cfg_eq hctx.seed_eq rfl rfl fun t d0 hd0 hw0 => by
          have hwEq : d0.dfsW = t.weight wt := by simpa [stDfs] using hw0
          let stLeaf : ScanState := { stDfs with dfs := d0 }
          have htag0 : gateKindTag stLeaf.cfg.surfCount stLeaf.cfg.rounds stLeaf.dfs.dfsCur = 0 :=
            by simp [stLeaf, hd0, gateKindTag]
          let stOC1 : ScanState := { stLeaf with
            phase := .orCheck1
            scan := { st.scan with
              seenCount := st.scan.seenCount + 1, seenSum := st.scan.seenSum + d0.dfsW } }
          let b1 := (w[orChildQuery1 (k := k) (StackSym := StackSym) (State' := Option State)
            (surfW M cSpace w) (roundsW At Dt w) w.length (sN cSpace w) targetOr.val]?).getD false
          let stOC2 : ScanState :=
            { stOC1 with phase := .orCheck2, dfs := { d0 with qBit1 := b1 } }
          have horEq := orChildBool_query_eq M cSpace At Dt w targetOr uJ
          let resNext : ScanOrResult :=
            if C.orChild targetOr uJ then
              (⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩ : ScanOrResult).update d0.dfsW
            else ⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩
          let stNext : ScanState := { stOC2 with
            phase := .scanGate
            scan := { stOC2.scan with
              candU := j + 1, gFound := resNext.found, gMinW := resNext.minW,
              gTie := resNext.tie } }
          have hinvNext : ScanPrefixInv M cSpace At Dt w hseed m targetOr (j + 1) stNext
              (extPre pre uJ (some t)) :=
            hinv.extend hjLt (some t) (fun hne => (hne hlay).elim) hctx.of_eq rfl hinv.targetOr_eq
              rfl rfl (by simp [stNext, stOC2, stOC1, hwEq, wt])
              (by
                simp only [stNext, resNext, hwEq, C, wt, Option.map_some]
                split_ifs <;> rfl)
          have hrunNext := ih (j + 1) (by omega) stNext (extPre pre uJ (some t)) hinvNext
            fun dFin => by
              rw [mkScanRet_congr rfl rfl rfl rfl rfl]
              exact hRet dFin
          refine scan_det_le M cSpace targetAccept w rfl (st' := stOC1)
            (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, stLeaf,
              stDfs, stOC1, htag0]) rfl
            (scan_det_le M cSpace targetAccept w rfl (st' := stOC2)
              (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase,
                scanQuery, stOC1, stLeaf, stDfs, stOC2, hctx.cfg_eq, cfgW_fields,
                hinv.targetOr_eq, b1]) rfl
              (scan_det_le M cSpace targetAccept w rfl (st' := stNext)
                (by
                  dsimp only [sN] at horEq
                  simp only [CountingStackMachine.stepState, scanMachine, scanNextPhase,
                    scanQuery, stOC2, stOC1, stLeaf, stDfs, hctx.cfg_eq, cfgW_fields,
                    hinv.targetOr_eq, hinv.candU_eq, reduceCtorEq, ↓reduceIte]
                  have horEq' : orChildBool M.withEmptyStackHalt (surfW M cSpace w)
                      (roundsW At Dt w) w.length (cSpace * (Nat.log2 w.length + 1))
                      targetOr.val j b1
                      ((w[orChildQuery2 (k := k) (StackSym := StackSym) (State' := Option State)
                        (surfW M cSpace w) (roundsW At Dt w) w.length (sN cSpace w)
                        targetOr.val]?).getD false) = decide (C.orChild targetOr uJ) := horEq
                  rw [horEq']
                  by_cases hch : C.orChild targetOr uJ <;>
                    simp [stNext, stOC2, stOC1, stLeaf, stDfs, resNext, C, hch, hctx.cfg_eq,
                      hinv.targetOr_eq]) rfl
                (hrunNext.mono_eq le_rfl (by
                  dsimp only [K_dfs]
                  rw [hwEq]
                  exact if_congr (htreeMatch t) rfl rfl))))
      -- Combine skip and DFS branches at `.scanBranch` and collapse the sum over `ProofTree C uJ`.
      let T_branch := dfsTime (cfgW M cSpace At Dt w).gateBits (2 * roundsW At Dt w + 3) +
        T_afterDfs
      have hbrRun := RunsTo.branch (s := stBr) rfl rfl (s0 := stSkip)
        (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, stBr, stSkip,
          hinv.candU_eq]) rfl
        (hRunSkip.mono ((Nat.le_add_right _ 3).trans (Nat.le_add_left _ _)))
        (s1 := stDfs)
        (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, stBr, stDfs,
          hinv.candU_eq]) rfl
        (hdfs.mono (Nat.add_le_add_right
          (dfsTime_mono _ (b := 2 * roundsW At Dt w + 3) (by omega)) T_afterDfs))
      have hstepAll := scan_det_le M cSpace targetAccept w hdet (st' := stBr)
        (t' := (d + 1) * scanOneCandTime M cSpace At Dt w + 2 + T_ret)
        (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, hinv.phase_eq,
          hctx.cfg_eq, hctx.layerM_eq, cfgW_fields, hinv.candU_eq, hjLt, hlayEq, hlay, stBr]) rfl
        hbrRun (by
          rw [Nat.add_mul, one_mul]
          dsimp only [T_branch, T_afterDfs, scanOneCandTime]
          omega)
      refine hstepAll.mono_eq le_rfl ?_
      cases hτK : τStar.choice uJ with
      | none =>
        have hsum0 : ∑ t : ProofTree C uJ, K_dfs (stDfs.dfs.dfsW + t.weight wt) = 0 :=
          Finset.sum_eq_zero fun t _ => by simp [K_dfs, hτK]
        rw [hsum0, add_zero]
        simp only [hiff_extNone hτK]
      | some tStar =>
        have hskip0 : ¬(∀ u : Fin (gatesW M cSpace At Dt w), u.val < j + 1 →
            extPre pre uJ none u = τStar.choice u) := by
          intro h
          have hk0 := h uJ (Nat.lt_succ_self j)
          simp [extPre, hτK] at hk0
        simp only [hskip0, ↓reduceIte, zero_add]
        have hsumSingle : ∑ t : ProofTree C uJ, K_dfs (stDfs.dfs.dfsW + t.weight wt) =
            K_dfs (stDfs.dfs.dfsW + tStar.weight wt) := by
          refine Finset.sum_eq_single tStar (fun t _ hne => ?_) (fun h => absurd
            (Finset.mem_univ _) h)
          have hnot : ¬(∃ t' : ProofTree C uJ, τStar.choice uJ = some t' ∧
              t'.weight wt = stDfs.dfs.dfsW + t.weight wt) := by
            rintro ⟨t', ht', hwt⟩
            have htEq : t' = tStar := Option.some.inj (ht'.symm.trans hτK)
            subst htEq
            exact hne (huniqTree hτK (by simpa [stDfs] using hwt.symm))
          simp [K_dfs, hnot]
        rw [hsumSingle]
        simp [K_dfs, hτK, stDfs]
    -- Branch 2: `C.layer uJ ≠ 2 * m + 1` — deterministically skip `uJ`.
    · refine (scan_det_le M cSpace targetAccept w hdet (st' := stSkip)
        (by simp [CountingStackMachine.stepState, scanMachine, scanNextPhase, hinv.phase_eq,
          hctx.cfg_eq, hctx.layerM_eq, cfgW_fields, hinv.candU_eq, hjLt, hlayEq, hlay, stSkip]) rfl
        hRunSkip (by
          rw [Nat.add_mul, one_mul]
          unfold scanOneCandTime
          omega)).mono_eq
        le_rfl (by simp only [hiff_extNone (τStar.none_of_ne uJ hlay)])

/-- Complete OR-gate scan specification: starting at `.scanGate` with `candU = 0` for any OR gate
`targetOr` at layer `2 * m + 2`, the unique surviving branch enters `.scanReturn` with
`(gFound, gMinW, gTie)` recording exact `Eval`, `minWeight`, and `HasOrTie`. -/
private theorem scanOr_exact {seed m : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (hiso : (circuitW M cSpace At Dt w).IsMinIsolatingUpTo (weightW M cSpace At Dt w seed hseed)
      (2 * m + 1))
    (targetOr : Fin (gatesW M cSpace At Dt w))
    (htgtL : (circuitW M cSpace At Dt w).layer targetOr = 2 * m + 2)
    (st : ScanState) (slot T_ret K_ret : ℕ)
    (hctx : LayerCtx M cSpace At Dt w hseed m st)
    (hph : st.phase = .scanGate)
    (hscan : st.scan = ⟨targetOr.val, slot, 0, 0, 0, false, 0, false⟩)
    (hcont : ∀ (res : ScanOrResult),
      (res.found = true ↔ (circuitW M cSpace At Dt w).Eval targetOr) →
      (∀ hg : (circuitW M cSpace At Dt w).Eval targetOr,
        res.minW = (circuitW M cSpace At Dt w).minWeight (weightW M cSpace At Dt w seed hseed) hg) →
      (res.tie = true ↔
        (circuitW M cSpace At Dt w).HasOrTie (weightW M cSpace At Dt w seed hseed) targetOr) →
      ∀ (dFin : DfsState),
        RunsTo (scanMachine M cSpace targetAccept) w T_ret
          (mkScanRet (gatesW M cSpace At Dt w) st res dFin) [] K_ret) :
    RunsTo (scanMachine M cSpace targetAccept) w (scanTotalTime M cSpace At Dt w + T_ret)
      st [] K_ret := by
  classical
  let C := circuitW M cSpace At Dt w
  let wt := weightW M cSpace At Dt w seed hseed
  have hm : m ≤ roundsW At Dt w + 1 := by
    have handLe : C.andLevel targetOr ≤ roundsW At Dt w + 2 :=
      balancedCircuitFin_andLevel_le _ _ _ _ _ targetOr
    unfold LayeredSemiUnboundedCircuit.andLevel at handLe
    have ht : C.layer targetOr = 2 * m + 2 := htgtL
    omega
  obtain ⟨τStar, hτStar, hτUniq⟩ := C.existsUnique_layerTranscript_of_summary wt m hiso
  have hwt0 : wt targetOr = 0 :=
    wt_or_zero M cSpace At Dt w hseed targetOr
      ((circuitW_inNormalForm M cSpace At Dt w).or_of_pos_even (by omega) ⟨m + 1, by omega⟩)
  obtain ⟨hF, hMW, hT⟩ := C.scanOrFold_eq_of_summary wt (circuitW_inNormalForm M cSpace At Dt w) m
    hiso hτStar htgtL hwt0
  have hinv0 : ScanPrefixInv M cSpace At Dt w hseed m targetOr 0 st (fun _ => none) :=
    ⟨fun _ h0 _ => absurd h0 (Nat.not_lt_zero _), hctx, hph, by simp [hscan], by simp [hscan],
      by simp [hscan], by simp [hscan], by simp [hscan, scanOrFold]⟩
  have hrun := scanGate_lift M cSpace At Dt targetAccept w hseed hm hiso targetOr
    τStar hτStar hτUniq (gatesW M cSpace At Dt w) 0 (zero_add _) st (fun _ => none) hinv0
    (fun dFin => hcont _ hF hMW hT dFin)
  simpa [scanTotalTime] using hrun

/-- Execute the double-counting OR-gate scan on `targetOr` and immediately fire the deterministic
`.scanReturn` transition on `[]`, handing the resulting next state to `hcont`. -/
theorem scanOr_then_det {seed m : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (hiso : (circuitW M cSpace At Dt w).IsMinIsolatingUpTo (weightW M cSpace At Dt w seed hseed)
      (2 * m + 1))
    (targetOr : Fin (gatesW M cSpace At Dt w))
    (htgtL : (circuitW M cSpace At Dt w).layer targetOr = 2 * m + 2)
    (st : ScanState) (slot T_after K_ret : ℕ)
    (hctx : LayerCtx M cSpace At Dt w hseed m st)
    (hph : st.phase = .scanGate)
    (hscan : st.scan = ⟨targetOr.val, slot, 0, 0, 0, false, 0, false⟩)
    (hcont : ∀ (res : ScanOrResult),
      (res.found = true ↔ (circuitW M cSpace At Dt w).Eval targetOr) →
      (∀ hg : (circuitW M cSpace At Dt w).Eval targetOr,
        res.minW = (circuitW M cSpace At Dt w).minWeight (weightW M cSpace At Dt w seed hseed) hg) →
      (res.tie = true ↔
        (circuitW M cSpace At Dt w).HasOrTie (weightW M cSpace At Dt w seed hseed) targetOr) →
      ∀ (dFin : DfsState),
        RunsTo (scanMachine M cSpace targetAccept) w T_after
          ((scanMachine M cSpace targetAccept).stepState w
            (mkScanRet (gatesW M cSpace At Dt w) st res dFin) [] false) [] K_ret) :
    RunsTo (scanMachine M cSpace targetAccept) w (scanTotalTime M cSpace At Dt w + (T_after + 1))
      st [] K_ret := by
  refine scanOr_exact M cSpace At Dt targetAccept w hseed hiso targetOr htgtL st slot
    (T_after + 1) K_ret hctx hph hscan fun res hF hMW hT dFin => ?_
  set stRet := mkScanRet (gatesW M cSpace At Dt w) st res dFin
  exact RunsTo.det rfl rfl rfl (by
    simp only [CountingStackMachine.stepState, scanMachine, scanNextPhase, stRet, mkScanRet]
    split_ifs <;> rfl) (hcont res hF hMW hT dFin)

end OrScanProofs

end Cslib.Complexity.LogCFL.UniformScan
