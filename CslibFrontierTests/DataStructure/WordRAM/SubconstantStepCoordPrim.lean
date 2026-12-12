/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
import CslibFrontierTests.DataStructure.WordRAM.SubconstantTrinomialEval

/-!
# Concrete Word-RAM Tests for `PrimStepCoordProg`

Tests `PrimStepCoordProg` toward `#5349` ([LiLiangYuZhou2024], Section 5.1) via plain
`import`:

* non-degenerate `PrimZeroToCoordOnePre 16` and `CoordOneToPrimZeroPre 16` safety witnesses with
  nonzero `lvl1NodeSeedBits = 12`, `u₁ = 1 ≠ 0`, quotient `2 ≠ 0`, and disjoint router/compressor
  bitstream slices;
* concrete ground-term round-trip verification of `primZeroOne_roundtrip_framedTriple`;
* concrete `TreeSchedule`, `RouterLevelLayout`, and `IdLevelLayout` witness instances with distinct
  child ID seeds (`[120, 132)` vs `[132, 144)`), nonzero child `1` and nonzero quotient `2`, and
  end-to-end instantiation of `primZeroToCoordOneGenProg_refines` matching expected output
  `⟨1, 3, 2⟩`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantStepCoordPrim

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.Probability
open CslibFrontierTests.DataStructure.WordRAM.SubconstantTrinomialEval

private abbrev witnessDt : DoubleTabEvalParams := ⟨16, 1, 13, 2, 2, 2, 4⟩
private abbrev witnessTp4 : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
private abbrev witnessRp : RouterEvalParams := ⟨0, witnessDt, witnessTp4⟩

private abbrev witnessTp2At (off : ℕ) : TrinomialEvalParams :=
  ⟨16, 1, off, 10, 2, 18, 1, 3, 2, 2⟩

private theorem router_mem_disj_scratch (rp : RouterEvalParams)
    (hut : rp.usesDoubleTab ≠ 1) (hsc : rp.tri.scratchBase = 18) :
    Disjoint (routerScratchSet 16 rp) (triStreamSet 16 77 (witnessTp2At 37)) ∧
    Disjoint (routerScratchSet 16 rp) (triClmulSet 16 (witnessTp2At 37)) := by
  have hp77 : packedWords 77 1 16 = 7 := by decide
  have hp16 : packedWords (2 ^ (2 * 2)) (2 * 2) 16 = 6 := by decide
  constructor
  · dsimp only [routerScratchSet, triScratchSet, triStreamSet, witnessTp2At]
    rw [ite_eq_right hut, hsc, hp77]
    exact Set.Ico_disjoint_Ico.mpr (le_trans (min_le_right _ _) (by decide))
  · dsimp only [routerScratchSet, triScratchSet, triClmulSet, witnessTp2At]
    rw [ite_eq_right hut, hsc, hp16]
    exact Set.Ico_disjoint_Ico.mpr (le_trans (min_le_right _ _) (by decide))

private theorem router_tri_disj_scratch (tp : TrinomialEvalParams) (hsc : tp.scratchBase = 18) :
    Disjoint (triScratchSet 16 tp) (routerStreamSet 16 77 witnessRp) ∧
    Disjoint (triScratchSet 16 tp) (routerClmulSet 16 witnessRp) := by
  have hp77 : packedWords 77 1 16 = 7 := by decide
  have hp16 : packedWords (2 ^ (2 * 2)) (2 * 2) 16 = 6 := by decide
  constructor
  · dsimp only [triScratchSet, routerStreamSet, triStreamSet, witnessRp, witnessTp4]
    rw [ite_eq_right (by decide : (0 : ℕ) ≠ 1), hsc, hp77]
    exact Set.Ico_disjoint_Ico.mpr (le_trans (min_le_right _ _) (by decide))
  · dsimp only [triScratchSet, routerClmulSet, triClmulSet, witnessRp, witnessTp4]
    rw [ite_eq_right (by decide : (0 : ℕ) ≠ 1), hsc, hp16]
    exact Set.Ico_disjoint_Ico.mpr (le_trans (min_le_right _ _) (by decide))

/-- Non-degenerate `PrimZeroToCoordOnePre 16` safety witness (`lvl1NodeSeedBits = 12`,
`u₁ = 1 ≠ 0`, top router at `[13, 25)` and level-1 compressor at `[37, 49)`). -/
theorem test_primZeroToCoordOne_pre :
    let p : PrimZeroOneParams := ⟨witnessRp, 25, 12, ⟨16, 1, 0, 10, 2, 18, 1, 3, 2, 2⟩⟩
    let θ₀ := extractTrinomialSeed 1 13 1 3 2 1 16 rfl tabInitState.mem
    let f0 := (trinomialPolyHash 1 2 64 4 θ₀ ⟨10, by decide⟩).val
    let xL := f0 ^^^ 1
    PrimZeroToCoordOnePre 16 (p, (xL, 10)) tabInitState := by
  intro p θ₀ f0 xL
  have hvpR := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  have hrPre : RouterRoundPre 16 (witnessRp, 10) tabInitState := by
    dsimp only [RouterRoundPre, witnessRp]
    rw [ite_eq_right (by decide)]
    exact ⟨77, 1, hvpR, tabInitState_spec.1, by decide, by decide, by decide⟩
  have hftR := routerRoundGenProg_framedTriple (w := 16) (totalBits := 77) (t_step := 1)
    (U := 64) (rp := witnessRp) (z := ⟨10, by decide⟩) (s₀ := tabInitState)
    ⟨fun h1 => by simp at h1, fun h1 => by simp at h1, fun h1 => by simp at h1,
      fun _ => hvpR, fun _ => tabInitState_spec.1, fun _ => by decide⟩
    (fun _ => by decide) (fun _ => by decide) tabInitState_spec.2.2.1
  obtain ⟨_, _, hmodR, hr_eq, hfrR, hwfR⟩ := framedTriple_iff.mp hftR
  rw [clientResult_width] at hr_eq
  rw [clientState_width] at hmodR hfrR
  have hf0_eq : (Memory.spec 0).clientResult tabInitState (routerRoundGenProg (witnessRp, 10)) =
      f0 := by
    rw [hr_eq]
    dsimp only [routerRoundEval, witnessRp]
    rw [dite_eq_right (by decide)]
  refine ⟨hrPre, fun u1 hu1 => ?_⟩
  have hu1_eq : u1 = 1 := by
    dsimp only [p] at hu1
    rw [hu1, hf0_eq]
    change (f0 ^^^ 1) ^^^ f0 = 1
    rw [Nat.xor_comm f0 1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hvp1 := trinomial_witness_valid_at (seedBitOff := 37) (kDeg := 2) (sOut := 2)
    (by decide) (by decide)
  have hdisj_c : Disjoint (routerScratchSet 16 witnessRp) (triClmulSet 16 (witnessTp2At 37)) :=
    (router_mem_disj_scratch witnessRp (by decide) rfl).2
  have htab1 := hvp1.clmulTabRep_of_modifies tabInitState_spec.1 hmodR hdisj_c
  refine ⟨77, 1, ?_, htab1, by decide, by decide, by decide⟩
  simpa only [p, hu1_eq] using hvp1.with_frontier hfrR.symm.le

/-- Non-degenerate `CoordOneToPrimZeroPre 16` safety witness (`lvl1NodeSeedBits = 12`,
`u₁ = 1 ≠ 0`, level-1 compressor at `[37, 49)`, top router at `[13, 25)`). -/
theorem test_coordOneToPrimZero_pre :
    let p : PrimZeroOneParams := ⟨witnessRp, 25, 12, ⟨16, 1, 0, 10, 2, 18, 1, 3, 2, 2⟩⟩
    CoordOneToPrimZeroPre 16 (p, ⟨1, 3, 2⟩) tabInitState := by
  intro p
  have hvp1 := trinomial_witness_valid_at (seedBitOff := 37) (kDeg := 2) (sOut := 2)
    (by decide) (by decide)
  have hvpR := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  refine ⟨⟨77, 1, hvp1, tabInitState_spec.1, by decide, by decide, by decide⟩,
    fun primL hpL => ?_⟩
  have hftI := idCompressorGenProg_framedTriple (U := 64) (xL := 3) hvp1
    tabInitState_spec.2.2.1 tabInitState_spec.1 (z := ⟨2, by decide⟩)
    (by decide) (by decide) (by decide)
  obtain ⟨_, _, hmodI, hrI, hfrI, _⟩ := framedTriple_iff.mp hftI
  rw [clientResult_width] at hrI
  rw [clientState_width] at hmodI hfrI
  have hpL' : primL = ((Memory.spec 0).clientResult tabInitState
      (idCompressorGenProg (witnessTp2At 37, (3, 2)))).1 := hpL
  dsimp only [witnessTp2At] at hrI hpL'
  have hpL_lt : primL < 4 := by
    have hp := hpL'.trans (congrArg Prod.fst hrI)
    dsimp only at hp
    rw [hp]
    exact Nat.xor_lt_two_pow (n := 2) (by decide) (Fin.isLt _)
  have h8 : (2 <<< p.idTriTemplate.sOut : ℕ) = 8 := rfl
  dsimp only [Fits, p]
  rw [h8]
  have hfit8 : Fits 16 (primL + 8) := by
    dsimp only [Fits]
    omega
  have hdeg8 : primL + 8 < 2 ^ (2 * 3 ^ 1) := by omega
  have htabR := hvpR.clmulTabRep_of_modifies tabInitState_spec.1 hmodI
    (by simpa only [witnessTp4, witnessTp2At] using triScratch_disjoint_clmul hvp1)
  have hrPre : RouterRoundPre 16 (witnessRp, primL + 8)
      ((Memory.spec 0).clientState tabInitState
        (idCompressorGenProg (witnessTp2At 37, (3, 2)))) := by
    dsimp only [RouterRoundPre, EvalTrinomialPre, Fits, witnessRp]
    rw [ite_eq_right (by decide)]
    exact ⟨77, 1, hvpR.with_frontier hfrI.symm.le, htabR, hfit8, hdeg8, by decide⟩
  exact ⟨hfit8, hrPre⟩

/-- Ground-term round-trip verification of `primZeroOne_roundtrip_framedTriple` with nonzero
`lvl1NodeSeedBits = 12` and `u₁ = 1 ≠ 0`. -/
theorem test_primZeroOne_roundtrip :
    let p : PrimZeroOneParams := ⟨witnessRp, 25, 12, ⟨16, 1, 0, 10, 2, 18, 1, 3, 2, 2⟩⟩
    let θ₀ := extractTrinomialSeed 1 13 1 3 2 1 16 rfl tabInitState.mem
    let f0 := (trinomialPolyHash 1 2 64 4 θ₀ ⟨10, by decide⟩).val
    let xL := f0 ^^^ 1
    Memory.FramedTriple 16 tabInitState
      (do
        let c ← primZeroToCoordOneGenProg (p, (xL, 10))
        coordOneToPrimZeroGenProg (p, c))
      (routerRoundCost witnessRp + trinomialEvalCost 3 2 +
        (trinomialEvalCost 3 2 + routerRoundCost witnessRp))
      (routerScratchSet 16 witnessRp ∪ triScratchSet 16 { p.idTriTemplate with seedBitOff := 37 })
      fun r t => r = (xL, 10) ∧ t.frontier = tabInitState.frontier ∧
        Memory.WellFormed 16 t := by
  intro p θ₀ f0 xL
  have hvpR := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  have hvp1 := trinomial_witness_valid_at (seedBitOff := 37) (kDeg := 2) (sOut := 2)
    (by decide) (by decide)
  have hu1 : xL ^^^ f0 = 1 := by
    change (f0 ^^^ 1) ^^^ f0 = 1
    rw [Nat.xor_comm f0 1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hd_s := router_mem_disj_scratch witnessRp (by decide) rfl
  have hd_r := router_tri_disj_scratch p.idTriTemplate rfl
  have hft := primZeroOne_roundtrip_framedTriple (w := 16) (totalBitsR := 77) (t_stepR := 1)
    (U_R := 64) (totalBitsI := 77) (t_stepI := 1) (U_I := 64)
    (xL := xL) (xR := ⟨10, by decide⟩) (p := p) (s₀ := tabInitState)
    ⟨fun h1 => by simp at h1, fun h1 => by simp at h1, fun h1 => by simp at h1,
      fun _ => hvpR, fun _ => tabInitState_spec.1, fun _ => by decide⟩
    (fun _ => by decide) (fun _ => by decide)
    f0 (by
      dsimp only [routerRoundEval, p, witnessRp]
      rw [dite_eq_right (by decide)])
    (by simpa only [p, hu1] using hvp1) tabInitState_spec.1
    (by decide) (by decide) (by decide) (by decide) tabInitState_spec.2.2.1
    hd_s.1 hd_s.2 hd_r.1 hd_r.2
  simpa only [p, hu1] using hft

/-- Concrete 2-level `TreeSchedule` witness (`U = 8`, `cap = 4`, `B₀ = B₁ = 2`, `Q₁ = 4`). -/
private def witnessTree : TreeSchedule where
  univ := 8
  valBound := 1
  cap := 4
  depth := 2
  branchBits := fun _ => 1
  nFloor := fun ℓ => if ℓ = 0 then 4 else if ℓ = 1 then 2 else 1
  delta := fun _ => 0
  idBits := fun ℓ => if ℓ ≤ 1 then 3 else 2
  quotOne := 4
  epsInv := 1
  alphaInv := 1
  val_pos := by decide
  two_le_cap := by decide
  two_le_depth := by decide
  quotOne_pos := by decide
  nFloor_zero := rfl
  nFloor_pos ℓ hℓ := by
    match ℓ with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | _ + 3 => omega
  branchBits_pos _ _ := by decide
  delta_lt_nFloor ℓ h1 hℓ := by
    match ℓ with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | _ + 3 => omega
  nFloor_step_le ℓ hlt := by
    match ℓ with
    | 0 => decide
    | 1 => decide
    | _ + 2 => omega
  inner_cap_le _ h2 hlt := by omega
  root_cap_le := by decide
  idBits_step_le ℓ h1 hlt := by
    match ℓ with
    | 0 => omega
    | 1 => decide
    | _ + 2 => omega
  nHigh_le_two_pow_idBits ℓ h1 hle := by
    match ℓ with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | _ + 3 => omega
  univ_le_padded := by decide

/-- Nonzero initial memory backing `layoutInitState`: top router seed `(28, 4, 0, …)` in word `1`,
child `0` ID seed `(11, 0)` in `[120, 132)`, child `1` ID seed `(29, 4)` in `[132, 144)`. -/
private def layoutInitBaseMem (a : ℕ) : ℕ :=
  if a = 1 then 284
  else if a = 8 then 2816
  else if a = 9 then 4560
  else if a = 39 then 777
  else 0

/-- Memory state on `[0, 40)` with `ClmulTabRep 20 2 16` covering `144`-bit seed streams. -/
private noncomputable def layoutInitState : Memory.State :=
  (Memory.spec 0).clientState ⟨layoutInitBaseMem, 40⟩
    (initClmulTabGenProg (2, clmulLayout 20 2 16))

private theorem layoutInitState_spec :
    ClmulTabRep 20 2 16 layoutInitState.mem ∧ layoutInitState.frontier = 40 ∧
    Memory.WellFormed 16 layoutInitState ∧
    (∀ a < 40, ¬(20 ≤ a ∧ a < 26) → layoutInitState.mem a = layoutInitBaseMem a) := by
  have hpk : packedWords (2 ^ (2 * 2)) (2 * 2) 16 = 6 := by decide
  have hwf₀ : Memory.WellFormed 16 ⟨layoutInitBaseMem, 40⟩ :=
    ⟨by decide, fun a => by
      dsimp only [Fits, layoutInitBaseMem]
      split_ifs
      all_goals decide⟩
  have h := initClmulTabGenProg_framedTriple (w := 16) (clmulBase := 20) (b_tri := 2)
    (s₀ := ⟨layoutInitBaseMem, 40⟩) hwf₀
    (by
      change 20 + packedWords 16 4 16 ≤ 40
      decide)
  obtain ⟨_, _, hmod, hfr, hwf, hrep⟩ := framedTriple_iff.mp h
  rw [clientState_width] at hmod hfr hwf hrep
  refine ⟨hrep, hfr, hwf, fun a ha hnot => hmod.2 a ha ?_⟩
  simp only [Set.mem_Ico, hpk]
  omega

private theorem witnessTree_not_doubleTab_zero : ¬witnessTree.usesDoubleTabRouter 0 := by
  dsimp only [TreeSchedule.usesDoubleTabRouter, witnessTree, TreeSchedule.nLow]
  rw [FeistelPerm.childRouterThreshold_eq]
  have hc : 1 ≤ FeistelPerm.childRouterChars 1 := by
    rw [FeistelPerm.childRouterChars_eq]
    decide
  have hb : 4 ≤ max
      (4 * FeistelPerm.childRouterChars 1 *
        (2 * FeistelPerm.childRouterRep 1 1 * FeistelPerm.childRouterChars 1) ^
          FeistelPerm.childRouterRep 1 1 *
        (FeistelPerm.childRouterChars 1 *
          (6 * (FeistelPerm.childRouterChars 1 * max 1 1) + 8)) ^
          (2 * FeistelPerm.childRouterChars 1 * FeistelPerm.childRouterRep 1 1))
      (4 * (2 * FeistelPerm.childRouterChars 1 * FeistelPerm.childRouterRep 1 1 + 1) ^ 2) :=
    le_trans (by decide) (le_max_right _ _)
  have hexp : 4 ≤ FeistelPerm.childRouterChars 1 * max 1 1 *
      max (4 * FeistelPerm.childRouterChars 1 *
        (2 * FeistelPerm.childRouterRep 1 1 * FeistelPerm.childRouterChars 1) ^
          FeistelPerm.childRouterRep 1 1 *
        (FeistelPerm.childRouterChars 1 *
          (6 * (FeistelPerm.childRouterChars 1 * max 1 1) + 8)) ^
          (2 * FeistelPerm.childRouterChars 1 * FeistelPerm.childRouterRep 1 1))
        (4 * (2 * FeistelPerm.childRouterChars 1 * FeistelPerm.childRouterRep 1 1 + 1) ^ 2) :=
    le_trans hb (Nat.le_mul_of_pos_left _ (Nat.mul_pos hc (by decide)))
  have hpow : 16 ≤ 2 ^ (FeistelPerm.childRouterChars 1 * max 1 1 * _) :=
    (by decide : 16 = 2 ^ 4).le.trans (Nat.pow_le_pow_right (by decide) hexp)
  simpa only [ite_true] using Nat.not_le_of_lt (lt_of_lt_of_le (by decide : 4 - 1 < 16) hpow)

private theorem layout_tp_valid {seedBitOff kDeg sOut t_step : ℕ}
    (hsb : seedBitOff + kDeg * (2 * 3 ^ t_step) ≤ 144) (hs : sOut < 16)
    (ht : t_step = 1) :
    let tp : TrinomialEvalParams := ⟨16, 1, seedBitOff, 20, 2, 28, 1, 3, kDeg, sOut⟩
    TrinomialParamsValid 16 144 t_step tp layoutInitState := by
  subst ht
  have hfr := layoutInitState_spec.2.1
  have hfit_k : Fits 16 kDeg := by
    change kDeg < 2 ^ 16
    rw [show 2 * 3 ^ 1 = 6 from rfl] at hsb
    omega
  exact ⟨rfl, by decide,
    (by decide : 0 < 1), (by decide : 1 ≤ 2), (by decide : 2 * 2 < 16), (by decide : 0 < 3),
    (by decide : 3 * 1 = 3 ^ 1), (by decide : Fits 16 (6 * 3)),
    hfit_k, hs, hsb, by decide,
    hfr.symm ▸ (by decide : 1 + packedWords 144 1 16 ≤ 40),
    (by decide : Fits 16 (1 + packedWords 144 1 16)),
    hfr.symm ▸ (by decide : 20 + packedWords (2 ^ (2 * 2)) (2 * 2) 16 ≤ 40),
    (by decide : Fits 16 (20 + packedWords (2 ^ (2 * 2)) (2 * 2) 16)),
    hfr.symm ▸ (by decide : 28 + packedWords (6 * 3) 1 16 ≤ 40),
    (by decide : Fits 16 (28 + packedWords (6 * 3) 1 16)),
    Or.inl (by decide : 1 + packedWords 144 1 16 ≤ 28),
    Or.inl (by decide : 20 + packedWords (2 ^ (2 * 2)) (2 * 2) 16 ≤ 28)⟩

private theorem trinomialStepAux_eq_one {B : ℕ} (h1 : 2 < B) (h2 : B ≤ 6) :
    trinomialStepAux B = 1 := by
  have ⟨hpos, hlt⟩ := two_mul_three_pow_pred_lt_of_two_lt h1
  by_contra hne
  have hge : 2 ≤ trinomialStepAux B := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.sub_le_sub_right hge 1)
  omega

private theorem witnessTree_tstep0 :
    trinomialStep (witnessTree.routerRightUniv 0) (witnessTree.branchBits 0) = 1 := by
  have hru : witnessTree.routerRightUniv 0 = 32 := by
    dsimp only [TreeSchedule.routerRightUniv, witnessTree]
    decide
  have hbb : witnessTree.branchBits 0 = 1 := rfl
  have hle : Nat.clog 2 (max 32 2) ≤ 5 := Nat.clog_le_of_le_pow (by decide)
  have hlt : 4 < Nat.clog 2 (max 32 2) :=
    (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
      (lt_of_lt_of_le (by decide) (Nat.le_pow_clog Nat.one_lt_two (max 32 2)))
  have ht : trinomialTargetBits 32 1 = 5 := by
    rw [trinomialTargetBits]
    omega
  rw [hru, hbb, trinomialStep, ht]
  exact trinomialStepAux_eq_one (by decide) (by decide)

private theorem witnessTree_tstep1 :
    trinomialStep (witnessTree.idCompRightUniv 1) (witnessTree.idBits 1) = 1 := by
  have hiu : witnessTree.idCompRightUniv 1 = 4 := rfl
  have hib : witnessTree.idBits 1 = 3 := rfl
  have hle : Nat.clog 2 (max 4 2) ≤ 3 := Nat.clog_le_of_le_pow (by decide)
  have ht : trinomialTargetBits 4 3 = 3 := by
    rw [trinomialTargetBits]
    omega
  rw [hiu, hib, trinomialStep, ht]
  exact trinomialStepAux_eq_one (by decide) (by decide)

/-- Non-vacuous concrete `RouterLevelLayout` witness on `witnessTree` at `ℓ = 0` (`t_step = 1`,
`kDeg = 20`, `streamBase = 1`, `bitOff = 0`, `n_clmul = 0`, `w = 16`, `totalBits = 144`). -/
private theorem witnessTree_routerLevelLayout :
    let rp : RouterEvalParams := ⟨0, witnessDt, ⟨16, 1, 0, 20, 2, 28, 1, 3, 20, 1⟩⟩
    RouterLevelLayout witnessTree 0 1 0 0 16 144 rp layoutInitState := by
  intro rp
  have ht := witnessTree_tstep0
  have hvp := layout_tp_valid (seedBitOff := 0) (kDeg := 20) (sOut := 1) (t_step := 1)
    (by decide) (by decide) rfl
  exact
    { uses_iff := ⟨fun h1 => by simp [rp] at h1, fun h => absurd h witnessTree_not_doubleTab_zero⟩
      dt_eq := fun h => absurd h witnessTree_not_doubleTab_zero
      tri_agree := fun _ =>
        { stream_eq := rfl, off_eq := rfl,
          cEff_eq := by
            dsimp only [rp]
            rw [ht]
            decide,
          kDeg_eq := by
            dsimp only [rp]
            rw [FeistelPerm.childRouterHalfInd_eq]
            decide,
          sOut_eq := rfl }
      dt_bounds := fun h => absurd h witnessTree_not_doubleTab_zero
      tri_vp := fun _ => by
        rw [ht]
        exact hvp
      tri_tab := fun _ => layoutInitState_spec.1 }

/-- Non-vacuous concrete `IdLevelLayout` witness on `witnessTree` at `ℓ = 1` (`t_step = 1`,
`kDeg = 2`, `streamBase = 1`, `bitOff = 120 + u₁ * 12`, `n_clmul = 0`, `totalBits = 144`). -/
private theorem witnessTree_idLevelLayout (u1 : ℕ) (hu1 : u1 < 2) :
    let tp : TrinomialEvalParams := ⟨16, 1, 120 + u1 * 12, 20, 2, 28, 1, 3, 2, 3⟩
    IdLevelLayout witnessTree 1 1 (120 + u1 * 12) 0 16 144 tp layoutInitState := by
  intro tp
  have ht := witnessTree_tstep1
  have hvp := layout_tp_valid (seedBitOff := 120 + u1 * 12) (kDeg := 2) (sOut := 3) (t_step := 1)
    (by omega) (by decide) rfl
  exact
    { vp := by
        rw [ht]
        exact hvp
      tab := layoutInitState_spec.1
      stream_eq := rfl, off_eq := rfl,
      cEff_eq := by
        dsimp only [tp]
        rw [ht]
        decide,
      kDeg_eq := rfl, sOut_eq := rfl }

private theorem layout_mem_stream_eq :
    ∀ a, 1 ≤ a → a < 1 + packedWords 144 1 16 → layoutInitState.mem a = layoutInitBaseMem a := by
  have hpk : packedWords 144 1 16 = 11 := by decide
  intro a h1 h2
  exact layoutInitState_spec.2.2.2 a (by omega) (by omega)

private theorem val_extractTrinomialSeed_tstep1 {off k_deg k' t_step : ℕ}
    (ht : t_step = 1) (hk : k_deg = k')
    (hdeg : 2 * effHalfLimbs 0 t_step * effChunkBits 0 t_step = 2 * 3 ^ t_step)
    (mem : ℕ → ℕ) (idx : ℕ) (hj : idx < k_deg) (hj' : idx < k') :
    (extractTrinomialSeed 1 off (effChunkBits 0 t_step) (effHalfLimbs 0 t_step)
      k_deg t_step 16 hdeg mem ⟨idx, hj⟩).val =
      (extractTrinomialSeed 1 off 1 3 k' 1 16 rfl mem ⟨idx, hj'⟩).val := by
  subst ht hk
  rfl

private theorem val_extractIdSeed_tstep1 (off : ℕ) (mem : ℕ → ℕ) (j : Fin 2) :
    (extractIdSeed witnessTree 1 1 off 0 16 mem j).val =
      (extractTrinomialSeed 1 off 1 3 2 1 16 rfl mem j).val :=
  val_extractTrinomialSeed_tstep1 witnessTree_tstep1 rfl
    (two_mul_effHalfLimbs_mul_effChunkBits 0 _) mem j.val j.isLt j.isLt

private theorem trinomialPolyHash_deg20_two_terms {t_step kDeg U sOut : ℕ}
    (ht : t_step = 1) (hk : kDeg = 20) (θ : Fin kDeg → Fin (2 ^ (2 * 3 ^ t_step)))
    (h0 : (θ ⟨0, by omega⟩).val = 28) (h1 : (θ ⟨1, by omega⟩).val = 4)
    (hrest : ∀ i : Fin 18, (θ ⟨i.val + 2, by omega⟩).val = 0)
    (z : Fin U) (hz : z.val < 2 ^ 6) :
    (trinomialPolyHash t_step kDeg U sOut θ z).val =
      (reduceTrinomialCode 1 (clmul 4 z.val) ^^^ 28) &&& (2 ^ sOut - 1) := by
  subst ht hk
  let θ₂ : Fin 2 → Fin (2 ^ 6) := fun j => θ ⟨j.val, by omega⟩
  have hsum : (trinomialPolyHash 1 20 U sOut θ z).val =
      (trinomialPolyHash 1 2 U sOut θ₂ z).val := by
    rw [val_trinomialPolyHash, val_trinomialPolyHash]
    congr 1
    dsimp only [trinomialPolyEval, polynomialHash]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hz_sum : (∑ i : Fin 18, (TrinomialField.equivFin 1).symm (θ i.succ.succ) *
        (AdjoinRoot.mk (trinomial 1) (polyOfCode z.val)) ^ i.succ.succ.val) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : θ i.succ.succ = 0 := Fin.ext (hrest i)
      rw [hi, TrinomialField.equivFin_symm_eq_mk_polyOfCode, Fin.val_zero, polyOfCode_zero,
        map_zero, zero_mul]
    rw [hz_sum, add_zero, Fin.sum_univ_two]
    rfl
  rw [hsum, trinomialPolyHash_deg2_val θ₂ z hz]
  dsimp only [θ₂, Fin.val_zero, Fin.val_one]
  rw [show (θ ⟨1, by omega⟩).val = 4 from h1, show (θ ⟨0, by omega⟩).val = 28 from h0]

private theorem trinomialPolyHash_deg2_of_tstep1 {t_step U sOut : ℕ} (ht : t_step = 1)
    (θ : Fin 2 → Fin (2 ^ (2 * 3 ^ t_step))) (z : Fin U) (hz : z.val < 2 ^ 6) :
    (trinomialPolyHash t_step 2 U sOut θ z).val =
      (reduceTrinomialCode 1 (clmul (θ 1).val z.val) ^^^ (θ 0).val) &&& (2 ^ sOut - 1) := by
  subst ht
  exact trinomialPolyHash_deg2_val θ z hz

private theorem layout_router_seed_rest (i : Fin 18) :
    (extractTrinomialSeed 1 0 1 3 20 1 16 rfl layoutInitBaseMem
      ⟨i.val + 2, lt_of_lt_of_le (Nat.add_lt_add_right i.isLt 2) (Nat.le_refl 20)⟩).val =
      0 := by
  fin_cases i
  all_goals decide

private theorem layout_router_val :
    let rtS := extractRouterSeed witnessTree 0 1 0 0 16 layoutInitState.mem
    (witnessTree.routerRound 0 rtS ⟨22, by decide⟩).val = 1 := by
  intro rtS
  have hbd : 0 + witnessTree.routerSeedBits 0 ≤ 144 := by
    have hndt := witnessTree_not_doubleTab_zero
    dsimp only [TreeSchedule.usesDoubleTabRouter] at hndt
    rw [TreeSchedule.routerSeedBits, ite_eq_right hndt, trinomialDeg, witnessTree_tstep0,
      FeistelPerm.childRouterHalfInd_eq]
    decide
  have hcon := extractRouterSeed_congr witnessTree (ℓ := 0) (streamBase := 1) (seedBitOff := 0)
    (n_clmul := 0) (w := 16) (totalBits := 144) (by decide) hbd layout_mem_stream_eq
  dsimp only [rtS]
  rw [hcon, extractRouterSeed, dite_eq_right witnessTree_not_doubleTab_zero]
  dsimp only
  have hrt := TreeSchedule.routerRound_trinomial witnessTree 0 witnessTree_not_doubleTab_zero
  dsimp only [TreeSchedule.SmallRouterSeed, trinomialDeg] at hrt
  rw [hrt]
  have hh : 2 * FeistelPerm.childRouterHalfInd (witnessTree.nHigh 0) = 20 := by
    rw [FeistelPerm.childRouterHalfInd_eq]
    decide
  have h0 : ∀ h, (extractTrinomialSeed 1 0
      (effChunkBits 0 (trinomialStep (witnessTree.routerRightUniv 0) (witnessTree.branchBits 0)))
      (effHalfLimbs 0 (trinomialStep (witnessTree.routerRightUniv 0) (witnessTree.branchBits 0)))
      (2 * FeistelPerm.childRouterHalfInd (witnessTree.nHigh 0))
      (trinomialStep (witnessTree.routerRightUniv 0) (witnessTree.branchBits 0)) 16
      (two_mul_effHalfLimbs_mul_effChunkBits 0 _) layoutInitBaseMem ⟨0, h⟩).val = 28 := by
    intro h
    rw [val_extractTrinomialSeed_tstep1 witnessTree_tstep0 hh _ _ 0 h (by decide)]
    clear h
    decide
  have h1 : ∀ h, (extractTrinomialSeed 1 0
      (effChunkBits 0 (trinomialStep (witnessTree.routerRightUniv 0) (witnessTree.branchBits 0)))
      (effHalfLimbs 0 (trinomialStep (witnessTree.routerRightUniv 0) (witnessTree.branchBits 0)))
      (2 * FeistelPerm.childRouterHalfInd (witnessTree.nHigh 0))
      (trinomialStep (witnessTree.routerRightUniv 0) (witnessTree.branchBits 0)) 16
      (two_mul_effHalfLimbs_mul_effChunkBits 0 _) layoutInitBaseMem ⟨1, h⟩).val = 4 := by
    intro h
    rw [val_extractTrinomialSeed_tstep1 witnessTree_tstep0 hh _ _ 1 h (by decide)]
    clear h
    decide
  have hrest : ∀ i : Fin 18, ∀ h, (extractTrinomialSeed 1 0
      (effChunkBits 0 (trinomialStep (witnessTree.routerRightUniv 0) (witnessTree.branchBits 0)))
      (effHalfLimbs 0 (trinomialStep (witnessTree.routerRightUniv 0) (witnessTree.branchBits 0)))
      (2 * FeistelPerm.childRouterHalfInd (witnessTree.nHigh 0))
      (trinomialStep (witnessTree.routerRightUniv 0) (witnessTree.branchBits 0)) 16
      (two_mul_effHalfLimbs_mul_effChunkBits 0 _) layoutInitBaseMem
      ⟨i.val + 2, h⟩).val = 0 := fun i h =>
    (val_extractTrinomialSeed_tstep1 witnessTree_tstep0 hh _ _ (i.val + 2) h
      (lt_of_lt_of_le (Nat.add_lt_add_right i.isLt 2) (Nat.le_refl 20))).trans
      (layout_router_seed_rest i)
  rw [trinomialPolyHash_deg20_two_terms witnessTree_tstep0 hh _ (h0 _) (h1 _)
    (fun i => hrest i _) _ (by decide)]
  change (reduceTrinomialCode 1 (clmul 4 22) ^^^ 28) &&& (2 ^ 1 - 1) = 1
  rw [clmul_step, show (22 >>> 1) = 11 from rfl, clmul_step, show (11 >>> 1) = 5 from rfl,
    clmul_step, show (5 >>> 1) = 2 from rfl, clmul_step, show (2 >>> 1) = 1 from rfl,
    clmul_step, show (1 >>> 1) = 0 from rfl, clmul_zero_right]
  decide

private theorem layout_id_child0_ne_child1 :
    let id0 := extractIdSeed witnessTree 1 1 120 0 16 layoutInitState.mem
    let id1 := extractIdSeed witnessTree 1 1 132 0 16 layoutInitState.mem
    (FeistelPerm.idCompressorRound (witnessTree.idBits 1) (witnessTree.idCompRightUniv 1)
      id0 ⟨2, by decide⟩).val = 3 ∧
    (FeistelPerm.idCompressorRound (witnessTree.idBits 1) (witnessTree.idCompRightUniv 1)
      id1 ⟨2, by decide⟩).val = 5 := by
  intro id0 id1
  have hbd0 : 120 + FeistelPerm.idCompressorSeedBits (witnessTree.idBits 1)
      (witnessTree.idCompRightUniv 1) ≤ 144 := by
    rw [FeistelPerm.idCompressorSeedBits_eq, trinomialDeg, witnessTree_tstep1]
    decide
  have hbd1 : 132 + FeistelPerm.idCompressorSeedBits (witnessTree.idBits 1)
      (witnessTree.idCompRightUniv 1) ≤ 144 := by
    rw [FeistelPerm.idCompressorSeedBits_eq, trinomialDeg, witnessTree_tstep1]
    decide
  have hc0 := extractIdSeed_congr witnessTree (ℓ := 1) (streamBase := 1) (seedBitOff := 120)
    (n_clmul := 0) (w := 16) (totalBits := 144) (by decide) hbd0 layout_mem_stream_eq
  have hc1 := extractIdSeed_congr witnessTree (ℓ := 1) (streamBase := 1) (seedBitOff := 132)
    (n_clmul := 0) (w := 16) (totalBits := 144) (by decide) hbd1 layout_mem_stream_eq
  have h120_0 : (extractIdSeed witnessTree 1 1 120 0 16 layoutInitBaseMem 0).val = 11 := by
    rw [val_extractIdSeed_tstep1]
    decide
  have h120_1 : (extractIdSeed witnessTree 1 1 120 0 16 layoutInitBaseMem 1).val = 0 := by
    rw [val_extractIdSeed_tstep1]
    decide
  have h132_0 : (extractIdSeed witnessTree 1 1 132 0 16 layoutInitBaseMem 0).val = 29 := by
    rw [val_extractIdSeed_tstep1]
    decide
  have h132_1 : (extractIdSeed witnessTree 1 1 132 0 16 layoutInitBaseMem 1).val = 4 := by
    rw [val_extractIdSeed_tstep1]
    decide
  have hid_bits : witnessTree.idBits 1 = 3 := by decide
  dsimp only [id0, id1]
  rw [hc0, hc1, FeistelPerm.idCompressorRound_apply, FeistelPerm.idCompressorRound_apply]
  refine ⟨?_, ?_⟩
  · refine (trinomialPolyHash_deg2_of_tstep1 witnessTree_tstep1 _ ⟨2, by decide⟩
      (by decide)).trans ?_
    rw [h120_0, h120_1, hid_bits, clmul_step, show (2 >>> 1) = 1 from rfl,
      clmul_step, show (1 >>> 1) = 0 from rfl, clmul_zero_right]
    decide
  · refine (trinomialPolyHash_deg2_of_tstep1 witnessTree_tstep1 _ ⟨2, by decide⟩
      (by decide)).trans ?_
    rw [h132_0, h132_1, hid_bits, clmul_step, show (2 >>> 1) = 1 from rfl,
      clmul_step, show (1 >>> 1) = 0 from rfl, clmul_zero_right]
    decide

private noncomputable def witnessSeeds : witnessTree.SeedAssignment := ⟨fun ℓ _ u =>
  if h0 : ℓ = 0 then h0 ▸ extractNodeSeed witnessTree 0 1 0 0 16 layoutInitState.mem
  else if h1 : ℓ = 1 then
    h1 ▸ extractNodeSeed witnessTree 1 1 (120 + u.val * 12) 0 16 layoutInitState.mem
  else extractNodeSeed witnessTree ℓ 1 (144 + u.val * 12) 0 16 layoutInitState.mem⟩

private theorem layout_seeds_coord_eq :
    let c := witnessSeeds.primOneToCoordOneEquiv
      (witnessSeeds.primZeroToOneEquiv
        (⟨0, witnessTree.numNodes_pos 0⟩, (⟨0, by decide⟩, ⟨22, by decide⟩)))
    c = ⟨⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩⟩ := by
  intro c
  have hdiff := layout_id_child0_ne_child1
  set p1 := witnessSeeds.primZeroToOneEquiv
    (⟨0, witnessTree.numNodes_pos 0⟩, (⟨0, by decide⟩, ⟨22, by decide⟩))
  have ha := TreeSchedule.SeedAssignment.primOneToCoordOneEquiv_apply witnessSeeds p1
  have hnode : c.node = p1.1 := congrArg TreeSchedule.LevelCoord.node ha
  have hc_node : c.node.val = 1 := by
    rw [hnode, TreeSchedule.SeedAssignment.primZeroToOneEquiv_fst]
    dsimp only [witnessSeeds]
    rw [dite_eq_left rfl]
    dsimp only [extractNodeSeed, TreeSchedule.routerSeedOfNodeSeed]
    rw [witnessTree.val_childNodeEquiv, Fin.val_mk, Nat.zero_shiftLeft, Nat.zero_add,
      FeistelPerm.val_feistelHead, layout_router_val]
    decide
  have hsnd := TreeSchedule.SeedAssignment.primZeroToOneEquiv_snd witnessSeeds
    (⟨0, witnessTree.numNodes_pos 0⟩, (⟨0, by decide⟩, ⟨22, by decide⟩))
  have hp1_1 : p1.2.1.val = 6 := by
    rw [hsnd]
    refine (FeistelPerm.val_mixedDomainEquiv_fst _ _ _).trans ?_
    simp only [finCongr_apply, Fin.val_cast, FeistelQuotient.keyLow]
    decide
  have hp1_2_val : p1.2.2.val = 2 := by
    rw [hsnd]
    refine (FeistelPerm.val_mixedDomainEquiv_snd _ _ _).trans ?_
    simp only [finCongr_apply, Fin.val_cast, FeistelQuotient.keyQuotient]
    decide
  have hp1_2 : p1.2.2 = ⟨2, by decide⟩ := Fin.ext hp1_2_val
  have hq2 : c.quot.val = 2 := (congrArg (fun q => q.quot.val) ha).trans hp1_2_val
  have hid3 : c.id.val = 3 := by
    have h := congrArg (fun q => q.id.val) ha
    dsimp only [FeistelPerm.feistelPair] at h
    rw [h, FeistelPerm.val_feistelHead, ← hnode,
      show c.node = ⟨1, by decide⟩ from Fin.ext hc_node, hp1_1, hp1_2]
    dsimp only [witnessSeeds]
    rw [dite_eq_right (by decide), dite_eq_left rfl]
    dsimp only [extractNodeSeed, TreeSchedule.idSeedOfNodeSeed]
    rw [dite_eq_left (by decide)]
    change 6 ^^^ (FeistelPerm.idCompressorRound (witnessTree.idBits 1)
      (witnessTree.idCompRightUniv 1)
      (extractIdSeed witnessTree 1 1 132 0 16 layoutInitState.mem) ⟨2, by decide⟩).val = 3
    rw [hdiff.2]
    decide
  exact TreeSchedule.LevelCoord.ext (Fin.ext hc_node) (Fin.ext hid3) (Fin.ext hq2)

private theorem layout_router_disj (rp : RouterEvalParams) (hut : rp.usesDoubleTab ≠ 1)
    (hsc : rp.tri.scratchBase = 28) (hl : rp.tri.halfLimbs = 3) (hce : rp.tri.cEff = 1)
    (tp : TrinomialEvalParams) (hs : tp.streamBase = 1) (hc : tp.clmulBase = 20)
    (hb : tp.bTri = 2) :
    Disjoint (routerScratchSet 16 rp) (triStreamSet 16 144 tp) ∧
    Disjoint (routerScratchSet 16 rp) (triClmulSet 16 tp) := by
  have hpk144 : packedWords 144 1 16 = 11 := by decide
  have hpk16 : packedWords (2 ^ (2 * 2)) (2 * 2) 16 = 6 := by decide
  have hp18 : packedWords (6 * 3) 1 16 = 4 := by decide
  constructor
  · dsimp only [routerScratchSet, triScratchSet, triStreamSet]
    rw [ite_eq_right hut, hsc, hl, hce, hs, hpk144, hp18]
    exact Set.Ico_disjoint_Ico.mpr (by decide)
  · dsimp only [routerScratchSet, triScratchSet, triClmulSet]
    rw [ite_eq_right hut, hsc, hl, hce, hc, hb, hpk16, hp18]
    exact Set.Ico_disjoint_Ico.mpr (by decide)

/-- End-to-end concrete instantiation of `primZeroToCoordOneGenProg_refines` on distinct child
ID seeds (`[120, 132)` giving `3` vs `[132, 144)` giving `5` at quotient `2`), nonzero child `1`
and quotient `2`, matching independently computed output `⟨1, 3, 2⟩`. -/
theorem test_primZeroToCoordOne_refines_witness :
    let rp : RouterEvalParams := ⟨0, witnessDt, ⟨16, 1, 0, 20, 2, 28, 1, 3, 20, 1⟩⟩
    let p : PrimZeroOneParams := ⟨rp, 120, 12, ⟨16, 1, 0, 20, 2, 28, 1, 3, 2, 3⟩⟩
    ∃ s₀ : Memory.State,
      s₀.frontier = 40 ∧ Memory.WellFormed 16 s₀ ∧ ClmulTabRep 20 2 16 s₀.mem ∧
      s₀.mem 1 = 284 ∧ s₀.mem 8 = 2816 ∧ s₀.mem 9 = 4560 ∧ s₀.mem 39 = 777 ∧
      Memory.FramedTriple 16 s₀ (primZeroToCoordOneGenProg (p, (0, 22)))
        (routerRoundCost p.topRouter + trinomialEvalCost 3 2)
        (routerScratchSet 16 p.topRouter ∪
          triScratchSet 16 { p.idTriTemplate with seedBitOff := 132 })
        fun r t => r = ⟨1, 3, 2⟩ ∧ t.frontier = 40 ∧ Memory.WellFormed 16 t := by
  intro rp p
  let x0 : Fin (2 ^ witnessTree.branchBits 0) := ⟨0, by decide⟩
  let x22 : Fin (witnessTree.routerRightUniv 0) := ⟨22, by decide⟩
  let c := witnessSeeds.primOneToCoordOneEquiv
    (witnessSeeds.primZeroToOneEquiv (⟨0, witnessTree.numNodes_pos 0⟩, (x0, x22)))
  have hc_eq : c = ⟨⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩⟩ := layout_seeds_coord_eq
  have h1_seed : witnessTree.idSeedOfNodeSeed
      (witnessSeeds.seed 1 (Nat.one_le_of_lt witnessTree.two_le_depth) c.node) =
      extractIdSeed witnessTree 1 1 (120 + c.node.val * 12) 0 16 layoutInitState.mem := by
    dsimp only [witnessSeeds]
    rw [dite_eq_right (by decide), dite_eq_left rfl]
    rfl
  have hd := layout_router_disj rp (by decide) rfl rfl rfl p.idTriTemplate rfl rfl rfl
  have href := primZeroToCoordOneGenProg_refines witnessSeeds (p := p) (s₀ := layoutInitState)
    x0 x22 rfl witnessTree_routerLevelLayout (by decide) h1_seed
    (witnessTree_idLevelLayout c.node.val (by
      rw [hc_eq]
      decide)) layoutInitState_spec.2.2.1
    hd.1 hd.2
  refine ⟨layoutInitState, layoutInitState_spec.2.1, layoutInitState_spec.2.2.1,
    layoutInitState_spec.1,
    by
      rw [layoutInitState_spec.2.2.2 1 (by omega) (by omega)]
      decide,
    by
      rw [layoutInitState_spec.2.2.2 8 (by omega) (by omega)]
      decide,
    by
      rw [layoutInitState_spec.2.2.2 9 (by omega) (by omega)]
      decide,
    by
      rw [layoutInitState_spec.2.2.2 39 (by omega) (by omega)]
      decide, ?_⟩
  have hc_node : (witnessSeeds.primOneToCoordOneEquiv
      (witnessSeeds.primZeroToOneEquiv (⟨0, witnessTree.numNodes_pos 0⟩, (x0, x22)))).node.val =
      1 :=
    congrArg (fun q => q.node.val) hc_eq
  refine (href.frame_mono (by
    dsimp only
    rw [hc_node])).mono le_rfl fun r t ⟨hr, hfr, hwf⟩ => ?_
  dsimp only [c] at hc_eq
  rw [hc_eq] at hr
  exact ⟨hr, hfr.trans layoutInitState_spec.2.1, hwf⟩

/-- Register-order verification for `WordEncoding LevelCoordWord` (`![node, id, quot]`). -/
theorem test_levelCoordWord_encode :
    WordEncoding.encode (LevelCoordWord.mk 8 7 5) = ![8, 7, 5] := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

end CslibFrontierTests.DataStructure.WordRAM.SubconstantStepCoordPrim
