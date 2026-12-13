/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.AuxPDA.Counting
public import CslibFrontier.Computability.Machines.AuxPDA.CountingStackMachine
import CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan.OuterLoop
import CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan.StateBound
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Clock, `O(log n)` State Bound, and Native `CountingAuxPDA` Compilation

Combines the exact-count specification (`UniformScan.OuterLoop`) and the reachable-state invariant
(`UniformScan.StateBound`) to establish a uniform polynomial abstract clock, an `O(log n)` binary
state-encoding bound across all reachable configurations, and final compilation via
`Turing.CountingStackMachine.exists_countingAuxPDA_logSpace` into a native
`Turing.CountingAuxPDA`.

## Main results

* `Cslib.Complexity.LogCFL.UniformScan.exists_unambiguous_countingAuxPDA`: compiles any
  logarithmic-space, polynomial-time `AuxPDA` deciding `A` into a single native `CountingAuxPDA`
  over `BitStackSym` running in logarithmic work space and a polynomial all-branches clock with
  exact accepting count `1` iff `(a ∈ A ↔ targetAccept = true)` and `0` otherwise.

## Implementation notes

The five asymptotic polynomial bounds on the balanced-circuit parameters (`roundsN`, `gatesN`,
`2 ^ (2 * roundsN + 5)`, `generatedGateWeightBound`, and `2 ^ codeLength`) are grouped into the
private structure `CircuitParamBounds`, reused by both `polyBounded_totalAbsTime` and
`reachable_encLength_le`.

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
open Cslib.Code.JustesenFamily Cslib.Complexity.LogCFL.BalancedEncoding
open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.AuxPDA.SurfaceRadix
open _root_.Turing.MultiTapeTM

section Compile

variable {α : Type} {k : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]

private noncomputable abbrev surfN (k : ℕ) (StackSym State : Type)
    [Fintype StackSym] [Fintype State] (cSpace n : ℕ) : ℕ :=
  surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) n (cSpace * (Nat.log2 n + 1))

private abbrev roundsN (At Dt n : ℕ) : ℕ :=
  roundsForSize (4 * (At * (n + 1) ^ Dt) + 3)

private noncomputable abbrev gatesN (k : ℕ) (StackSym State : Type)
    [Fintype StackSym] [Fintype State] (cSpace At Dt n : ℕ) : ℕ :=
  balancedGateCount (surfN k StackSym State cSpace n) (roundsN At Dt n)

/-- Polynomial bounds on the five balanced-circuit size and weight parameters as functions of input
length `n`. -/
private structure CircuitParamBounds (k : ℕ) (StackSym State : Type)
    [Fintype StackSym] [Fintype State] (cSpace At Dt : ℕ) : Prop where
  polyR : PolynomiallyBounded (roundsN At Dt)
  polyN : PolynomiallyBounded (gatesN k StackSym State cSpace At Dt)
  polyTwoPowR : PolynomiallyBounded (fun n => 2 ^ (2 * roundsN At Dt n + 5))
  polyGateWeight :
    PolynomiallyBounded (fun n =>
      generatedGateWeightBound (gatesN k StackSym State cSpace At Dt n) (roundsN At Dt n + 2))
  polySeedCount :
    PolynomiallyBounded (fun n => 2 ^ codeLength (gatesN k StackSym State cSpace At Dt n) 0)

private theorem polynomiallyBounded_circuit_params (cSpace At Dt : ℕ) :
    CircuitParamBounds k StackSym State cSpace At Dt := by
  let R := roundsN At Dt
  let N := gatesN k StackSym State cSpace At Dt
  obtain ⟨KR, hKR⟩ := rounds_le_mul_log At Dt
  have hpolyS : PolynomiallyBounded (surfN k StackSym State cSpace) :=
    polynomiallyBounded_surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) cSpace
  have hpolyR : PolynomiallyBounded R :=
    ((PolynomiallyBounded.const KR).mul (PolynomiallyBounded.id.add (.const 1))).mono_of_le fun n =>
      (hKR n).trans (Nat.mul_le_mul_left KR (Nat.add_le_add_right (Nat.log_le_self 2 n) 1))
  have hpolyN : PolynomiallyBounded N :=
    (((PolynomiallyBounded.const 6).mul (hpolyR.add (.const 1))).mul
      ((hpolyS.add (.const 1)).pow 6)).mono_of_le fun n => balancedGateCount_le _ _
  have hpoly2R : PolynomiallyBounded (fun n => 2 ^ (2 * R n + 5)) := by
    refine ((PolynomiallyBounded.const 32).mul
      (polynomiallyBounded_two_pow_mul_log (2 * KR))).mono_of_le fun n => ?_
    have h1 := hKR n
    calc 2 ^ (2 * R n + 5) = 32 * 2 ^ (2 * R n) := by
          rw [pow_add, Nat.mul_comm]
          rfl
      _ ≤ 32 * 2 ^ (2 * KR * (Nat.log 2 n + 1)) :=
          Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right Nat.zero_lt_two (by nlinarith))
  obtain ⟨KN, hKN⟩ := size_poly_le_mul_log hpolyN
  have hlogN : ∀ n, Nat.log 2 (N n) + 1 ≤ (KN + 1) * (Nat.log 2 n + 1) := fun n => by
    have h1 := hKN n
    have h2 : Nat.log 2 (N n) ≤ Nat.size (N n) := by
      by_cases h0 : N n = 0
      · simp [h0]
      · have hp := (Nat.pow_log_le_self 2 h0).trans_lt (Nat.lt_size_self (N n))
        exact ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hp).le
    have hL : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
    nlinarith
  have hpolySeed : PolynomiallyBounded (fun n => 2 ^ codeLength (N n) 0) := by
    refine (polynomiallyBounded_two_pow_mul_log (268435456 * (KN + 1))).mono_of_le fun n => ?_
    have hcl : codeLength (N n) 0 ≤ 268435456 * (Nat.log 2 (N n) + 1) := by
      simpa using (codeLength_bounds (N n) 0).2
    exact Nat.pow_le_pow_right Nat.zero_lt_two
      (hcl.trans ((Nat.mul_le_mul_left _ (hlogN n)).trans (by rw [Nat.mul_assoc])))
  have hpolyW : PolynomiallyBounded (fun n => generatedGateWeightBound (N n) (R n + 2)) := by
    obtain ⟨Dw, hDw⟩ := generatedGateWeightBound_le_poly (KR + 2)
    have hpolyBase : PolynomiallyBounded fun n => (2 * (N n + 1)) ^ Dw :=
      ((PolynomiallyBounded.const 2).mul (hpolyN.add (.const 1))).pow Dw
    refine hpolyBase.mono_of_le fun n => ?_
    have hdepth : R n + 2 ≤ (KR + 2) * (Nat.log 2 (N n) + 1) := by
      have h1 := hKR n
      have hge : n + 2 ≤ surfN k StackSym State cSpace n :=
        input_add_two_le_surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) n _
      have hgeN : surfN k StackSym State cSpace n + 3 ≤ N n := le_balancedGateCount _ _
      have hlogLe : Nat.log 2 n ≤ Nat.log 2 (N n) := Nat.log_mono_right (by omega)
      have hL : 1 ≤ Nat.log 2 (N n) + 1 := Nat.succ_pos _
      nlinarith
    exact hDw (N n) (R n + 2) hdepth
  exact ⟨hpolyR, hpolyN, hpoly2R, hpolyW, hpolySeed⟩

private theorem polyBounded_totalAbsTime (enc : α ↪ List Bool) (M : AuxPDA k Bool StackSym State)
    (cSpace At Dt : ℕ) :
    PolyBounded (fun a => (enc a).length)
      (fun a => totalAbsTime M cSpace At Dt (enc a)) := by
  have hp := polynomiallyBounded_circuit_params (k := k) (StackSym := StackSym) (State := State)
    cSpace At Dt
  let R := roundsN At Dt
  let N := gatesN k StackSym State cSpace At Dt
  have hpolyBits : PolynomiallyBounded fun n => Nat.size (N n) :=
    hp.polyN.mono_of_le fun n => Nat.size_le.mpr Nat.lt_two_pow_self
  let tDom (n : ℕ) : ℕ :=
    (2 ^ codeLength (N n) 0) * ((R n + 2) * (2 * (N n * (2 * (N n *
      (2 ^ (2 * R n + 5) * (2 * Nat.size (N n) + 10) + 6) + 2) + 6) + 4)) + 4) + 4
  have hpolyDom : PolynomiallyBounded tDom := by
    dsimp only [tDom]
    exact (hp.polySeedCount.mul (((hp.polyR.add (.const 2)).mul ((PolynomiallyBounded.const 2).mul
      ((hp.polyN.mul (((PolynomiallyBounded.const 2).mul ((hp.polyN.mul ((hp.polyTwoPowR.mul
        (((PolynomiallyBounded.const 2).mul hpolyBits).add (.const 10))).add (.const 6))).add
        (.const 2))).add (.const 6))).add (.const 4)))).add (.const 4))).add (.const 4)
  refine (PolyBounded.of_polynomiallyBounded (fun a => (enc a).length) hpolyDom).mono fun a => ?_
  have h1 := dfsTime_le (Nat.size (N (enc a).length)) (2 * R (enc a).length + 3)
  have h2 : 2 ^ (2 * R (enc a).length + 3 + 1) ≤ 2 ^ (2 * R (enc a).length + 5) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have h3 : dfsTime (Nat.size (N (enc a).length)) (2 * R (enc a).length + 3) ≤
      2 ^ (2 * R (enc a).length + 5) * (2 * Nat.size (N (enc a).length) + 10) :=
    h1.trans (Nat.mul_le_mul_right _ h2)
  dsimp only [totalAbsTime, oneSeedTime, oneLayerTime, sweepStepTime, scanTotalTime,
    scanOneCandTime, cfgW, scanStartConfig, tDom, N, R, gatesN, roundsN, surfN]
  gcongr

private theorem reachable_encLength_le (enc : α ↪ List Bool) (M : AuxPDA k Bool StackSym State)
    (cSpace At Dt : ℕ) (targetAccept : Bool) :
    ∃ C, ∀ a st stk,
      (scanMachine M cSpace targetAccept).Reachable (enc a)
        (scanStart enc M cSpace At Dt a) st stk →
      (encScanState st).length ≤ C * (Nat.log2 (enc a).length + 1) := by
  -- Build a single polynomial upper envelope `polyMax n` covering every register value.
  obtain ⟨_, C0, _, hStartLen⟩ := scanStart_inSpace enc M cSpace At Dt
  have hp := polynomiallyBounded_circuit_params (k := k) (StackSym := StackSym) (State := State)
    cSpace At Dt
  let R := roundsN At Dt
  let N := gatesN k StackSym State cSpace At Dt
  let polyMax (n : ℕ) : ℕ :=
    3 * N n * (2 ^ (2 * R n + 5) * generatedGateWeightBound (N n) (R n + 2)) +
      2 ^ codeLength (N n) 0 + 2 * (N n + 1) + R n + 10
  have hpolyMax : PolynomiallyBounded polyMax := by
    dsimp only [polyMax]
    exact (((((PolynomiallyBounded.const 3).mul hp.polyN).mul
      (hp.polyTwoPowR.mul hp.polyGateWeight)).add hp.polySeedCount).add
      ((PolynomiallyBounded.const 2).mul (hp.polyN.add (.const 1)))).add
      (hp.polyR.add (.const 10))
  obtain ⟨KV, hKV⟩ := size_poly_le_mul_log hpolyMax
  refine ⟨4 * C0 + 200 * KV + 100, fun a st stk hreach => ?_⟩
  have hb := reachable_stateBound M cSpace At Dt targetAccept (enc a) hreach
  set n := (enc a).length
  set L := Nat.log2 n + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  -- Bound the encoded configuration, control phase, and each register via `hb : StateBound`.
  have hcfgLen : (encScanConfig st.cfg).length ≤ 2 * C0 * L := by
    have h1 := encScanState_cfg_length_le (scanStart enc M cSpace At Dt a)
    have h2 := hStartLen a
    have hcfgEq : st.cfg = (scanStart enc M cSpace At Dt a).cfg := hb.cfg_eq
    rw [hcfgEq]
    dsimp only [L] at hL1 ⊢
    nlinarith
  have hP (x : ℕ) (hx : x ≤ 3 * gatesW M cSpace At Dt (enc a) * maxDfsW M cSpace At Dt (enc a) +
      2 ^ seedLenW M cSpace At Dt (enc a) + 2 * (gatesW M cSpace At Dt (enc a) + 1) +
      roundsW At Dt (enc a) + 10) : (encNat x).length ≤ KV * L := by
    have h1 : (encNat x).length ≤ Nat.size (polyMax n) := by
      rw [length_encNat_eq_size]
      exact Nat.size_le_size hx
    have h2 := hKV n
    rw [← Nat.log2_eq_log_two] at h2
    exact h1.trans h2
  have hphLen : (encScanPhase st.phase).length ≤ 5 := by
    change (encNat (phaseCode st.phase)).length ≤ 5
    rw [length_encNat_eq_size]
    exact (Nat.size_le_size (by cases st.phase <;> decide : phaseCode st.phase ≤ 16)).trans
      (by decide)
  have hNpos : 0 < gatesW M cSpace At Dt (enc a) := by
    dsimp only [gatesW]
    have := le_balancedGateCount (surfW M cSpace (enc a)) (roundsW At Dt (enc a))
    omega
  have h2BitsLe : 2 ^ (cfgW M cSpace At Dt (enc a)).gateBits ≤
      2 * (gatesW M cSpace At Dt (enc a) + 1) := by
    change 2 ^ Nat.size (N n) ≤ 2 * (N n + 1)
    have h1 : Nat.size (N n) ≤ Nat.log 2 (N n) + 1 :=
      Nat.size_le.mpr (Nat.lt_pow_succ_log_self Nat.one_lt_two (N n))
    calc 2 ^ Nat.size (N n) ≤ 2 ^ (Nat.log 2 (N n) + 1) := Nat.pow_le_pow_right Nat.zero_lt_two h1
      _ = 2 * 2 ^ Nat.log 2 (N n) := pow_succ' 2 _
      _ ≤ 2 * (N n + 1) := Nat.mul_le_mul_left 2 (Nat.pow_log_le_add_one 2 (N n))
  have hqPos : 1 ≤ 2 ^ seedLenW M cSpace At Dt (enc a) := Nat.one_le_two_pow
  have hD_le : maxDfsW M cSpace At Dt (enc a) ≤
      3 * gatesW M cSpace At Dt (enc a) * maxDfsW M cSpace At Dt (enc a) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hPN (x : ℕ) (hx : x ≤ gatesW M cSpace At Dt (enc a)) : (encNat x).length ≤ KV * L :=
    hP x (by omega)
  have hPD (x : ℕ) (hx : x ≤ maxDfsW M cSpace At Dt (enc a)) : (encNat x).length ≤ KV * L :=
    hP x (by linarith [hx.trans hD_le])
  -- Collect per-field `encNat` length bounds across `outer`, `scan`, and `dfs`.
  have h1 := hP st.outer.seed (by
    have := hb.seed_lt
    omega)
  have h2 := hP st.outer.layerM (by
    have := hb.layerM_le
    omega)
  have h3 := hPN _ hb.curCount_le
  have h4 := hP st.outer.curSum (by linarith [hb.curSum_le])
  have h5 := hP st.outer.outerMode (by
    have := hb.outerMode_le
    omega)
  have h6 := hPN _ hb.outerGate_le
  have h7 := hPN _ (hb.nextCount_le.trans hb.outerGate_le)
  have h8 := hP st.outer.nextSum (by
    have hns := hb.nextSum_le.trans (Nat.mul_le_mul_right _ hb.outerGate_le)
    linarith)
  have h9 := hPD _ hb.andLeftW_le
  have h10 := hPN _ hb.targetOr_le
  have h11 := hP st.scan.scanSlot (by
    have := hb.scanSlot_le
    omega)
  have h12 := hPN _ hb.candU_le
  have h13 := hPN _ hb.seenCount_le
  have h14 := hP st.scan.seenSum (by
    have := Nat.mul_le_mul_right (maxDfsW M cSpace At Dt (enc a))
      (show gatesW M cSpace At Dt (enc a) ≤ 3 * gatesW M cSpace At Dt (enc a) by omega)
    linarith [hb.seenSum_le])
  have h15 := hPD _ hb.gMinW_le
  have h16 := hPN _ hb.dfsCur_le
  have h17 := hPD _ hb.dfsW_le
  have h18 := hPN _ hb.pushVal_le
  have h19 := hPN _ hb.popAcc_le
  have h20 := hP st.dfs.guessRem (by
    have hle := hb.guessRem_le.trans (Nat.lt_two_pow_self.le.trans h2BitsLe)
    omega)
  have h21 := hP st.dfs.guessVal (by
    have hle := hb.guessVal_lt.le.trans ((Nat.pow_le_pow_right Nat.zero_lt_two
      (Nat.sub_le _ _)).trans h2BitsLe)
    omega)
  -- Sum all field encoding lengths to conclude `(encScanState st).length ≤ C * L`.
  simp only [encScanState_apply, encScanStateFields, encOuterState_apply, encOuterStateFields,
    encScanAcc_apply, encScanAccFields, encDfsState_apply, encDfsStateFields,
    length_encProd, encBool_apply, List.length_singleton]
  have hcfgLen' : (encScanConfig st.cfg).length ≤ 2 * (C0 * L) := by
    simpa only [Nat.mul_assoc] using hcfgLen
  have hRhs : (4 * C0 + 200 * KV + 100) * L = 4 * (C0 * L) + 200 * (KV * L) + 100 * L := by ring
  rw [hRhs]
  omega

open scoped Classical in
/-- **Uniform min-isolation double-counting compilation to a native `CountingAuxPDA`**
([Hoza2026NLUL]; [PavanVinodchandran2026], building on the non-uniform double-counting framework
of [ReinhardtAllender2000]): any logarithmic-space, polynomial-time `AuxPDA` deciding `A` compiles
into a single finite-state `CountingAuxPDA` over `BitStackSym` running in logarithmic work space
and a polynomial all-branches clock with exact accepting branch count `1` when
`(a ∈ A ↔ targetAccept = true)` and `0` otherwise. -/
theorem exists_unambiguous_countingAuxPDA {α : Type} {k : ℕ} {StackSym State : Type}
    [Finite StackSym] [Finite State] (enc : α ↪ List Bool)
    (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ) (targetAccept : Bool)
    {A : Set α}
    (hdec : M.DecidesInTimeAndSpace enc A
      (fun a => cSpace * (Nat.log2 (enc a).length + 1))
      (fun a => At * ((enc a).length + 1) ^ Dt)) :
    ∃ (k' : ℕ) (State' : Type) (_ : Finite State')
      (A_cnt : CountingAuxPDA k' Bool BitStackSym State') (c' : ℕ) (tNat : α → ℕ),
      PolyBounded (fun a => (enc a).length) tNat ∧
      A_cnt.CountsInTimeAndSpace enc
        (fun a => if (a ∈ A ↔ targetAccept = true) then 1 else 0)
        (fun a => c' * (Nat.log2 (enc a).length + 1)) tNat := by
  let _ : Fintype StackSym := Fintype.ofFinite StackSym
  let _ : Fintype State := Fintype.ofFinite State
  obtain ⟨k', State', hfin', A_cnt, c', tNat, hpoly, hcnt⟩ :=
    CountingStackMachine.exists_countingAuxPDA_logSpace (enc := enc) (encS := encScanState)
      (scanMachine M cSpace targetAccept)
      (scanQuery_inSpace (k := k) (StackSym := StackSym) (State := State) cSpace)
      scanHalted_inSpace scanAccept_inSpace scanBranches_inSpace scanStackOp_inSpace
      (scanNext_inSpace M cSpace targetAccept)
      (scanStart enc M cSpace At Dt)
      (scanStart_inSpace enc M cSpace At Dt)
      (reachable_encLength_le enc M cSpace At Dt targetAccept)
      (fun a => totalAbsTime M cSpace At Dt (enc a))
      (polyBounded_totalAbsTime enc M cSpace At Dt)
      (fun a =>
        let ⟨hspA, htmA, _⟩ := hdec a
        (scanMachine_haltsIn_and_countAccept M cSpace At Dt targetAccept (enc a) hspA htmA).haltsIn)
  refine ⟨k', State', hfin', A_cnt, c', tNat, hpoly, fun a => ?_⟩
  obtain ⟨hsp, hht, haccEq⟩ := hcnt a
  obtain ⟨hspA, htmA, hmemIff⟩ := hdec a
  have hcntExact :=
    (scanMachine_haltsIn_and_countAccept M cSpace At Dt targetAccept (enc a) hspA
      htmA).countAccept_eq
  refine ⟨hsp, hht, ?_⟩
  dsimp only at haccEq ⊢
  rw [← haccEq]
  dsimp only [scanStart]
  change (if (a ∈ A ↔ targetAccept = true) then 1 else 0) =
    (scanMachine M cSpace targetAccept).countAccept (enc a) (totalAbsTime M cSpace At Dt (enc a))
      (initScanState M cSpace At Dt (enc a)) []
  rw [hcntExact]
  simp only [hmemIff]

end Compile

end Cslib.Complexity.LogCFL.UniformScan
