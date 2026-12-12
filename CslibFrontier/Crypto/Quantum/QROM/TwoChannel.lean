/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.CompressedOracle
import Mathlib.Tactic.Ring

/-!
# Two-Channel Quantum Random Oracle and Compressed-Oracle Equivalence

This module extends Zhandry's compressed standard oracle
(`CslibFrontier.Crypto.Quantum.QROM.CompressedOracle`) to a two-channel quantum random-oracle
adversary model interleaving independent queries to two random oracles (`false` = channel 1,
`true` = channel 2), proving exact unitary equivalence between the purified standard two-channel
QROM and the two-channel compressed oracle ([Zhandry2019]; [CMS2019]).

## Main definitions

* `Cslib.Crypto.QROM.TwoAdvReg`, `Cslib.Crypto.QROM.TwoAdvState`,
  `Cslib.Crypto.QROM.TwoJointState`, `Cslib.Crypto.QROM.TwoChannelQromAlg`: two-channel quantum
  random-oracle adversary model.
* `Cslib.Crypto.QROM.schedCountChan1`, `Cslib.Crypto.QROM.schedCountChan2`: per-channel query
  counts.
* `Cslib.Crypto.QROM.swapAdvChans`, `Cslib.Crypto.QROM.swapChans`: channel-swapping coordinate
  equivalences used to transfer channel-1 theorems symmetrically to channel 2.
* `Cslib.Crypto.QROM.stdChan1`, `Cslib.Crypto.QROM.stdChan2`, `Cslib.Crypto.QROM.compChan1`,
  `Cslib.Crypto.QROM.compChan2`, `Cslib.Crypto.QROM.decompChan1`, `Cslib.Crypto.QROM.decompChan2`,
  `Cslib.Crypto.QROM.decompBoth`, `Cslib.Crypto.QROM.stdTwoRun`, `Cslib.Crypto.QROM.compTwoRun`,
  `Cslib.Crypto.QROM.projTwoDB`: purified standard and compressed two-channel executions.

## Main results

* `Cslib.Crypto.QROM.TwoChannelQromAlg.norm_runAt`, `Cslib.Crypto.QROM.TwoChannelQromAlg.norm_run`:
  norm preservation for adversary-side two-channel executions.
* `Cslib.Crypto.QROM.decompChan2_eq_swap`, `Cslib.Crypto.QROM.swapChans_decompChan1_eq`,
  `Cslib.Crypto.QROM.swapChans_decompBoth_eq`, `Cslib.Crypto.QROM.stdChan2_eq_swap`,
  `Cslib.Crypto.QROM.compChan2_eq_swap`: channel-swapping conjugation laws.
* `Cslib.Crypto.QROM.decompChan1_decompChan2_comm`, `Cslib.Crypto.QROM.decompBoth_involutive`,
  `Cslib.Crypto.QROM.decompBoth_comm_projAdv`: commutation, involutivity, and adversary-projection
  laws (requiring only `[Nonempty]` oracle ranges).
* `Cslib.Crypto.QROM.norm_compTwoRun`, `Cslib.Crypto.QROM.stdTwoRun_eq_decompBoth_compTwoRun`:
  norm preservation and exact unitary equivalence between `stdTwoRun` and
  `decompBoth ∘ compTwoRun`.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (locator not verified).
* [A. Chiesa, P. Manohar, N. Spooner, *Succinct Arguments in the Quantum Random Oracle
  Model*][CMS2019], TCC 2019 (locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum
open scoped BigOperators

/-! ### Two-channel registers, schedules, and coordinate equivalences -/

section TwoChannel

variable {ι₁ Y₁ ι₂ Y₂ W : Type*}

/-- Adversary basis register for a two-channel quantum random oracle: channel-1 `(ι₁, Y₁)` query
and response registers, channel-2 `(ι₂, Y₂)` query and response registers, and workspace `W`. -/
abbrev TwoAdvReg (ι₁ Y₁ ι₂ Y₂ W : Type*) := (ι₁ × Y₁) × (ι₂ × Y₂) × W

/-- Adversary state space for a two-channel quantum random oracle. -/
abbrev TwoAdvState (ι₁ Y₁ ι₂ Y₂ W : Type*) := EuclideanSpace ℂ (TwoAdvReg ι₁ Y₁ ι₂ Y₂ W)

/-- Joint adversary + two-channel purified-oracle state space. -/
abbrev TwoJointState (ι₁ Y₁ ι₂ Y₂ W : Type*) :=
  EuclideanSpace ℂ (TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × (OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂))

/-- A finite-dimensional quantum algorithm interleaving queries to two independent random oracles
(`false` = channel 1, `true` = channel 2) according to a fixed deterministic schedule `sched`.
Query inputs within each channel are arbitrary quantum superpositions and final outputs are fully
adaptive; an adversary making `Q` queries whose target channel is chosen adaptively or in
superposition can be simulated with `Q₁ = Q₂ = Q` by padding each step to query both channels and
placing the inactive channel's response register in the uniform Fourier-zero no-op state. -/
structure TwoChannelQromAlg (ι₁ Y₁ ι₂ Y₂ W : Type*)
    [Fintype ι₁] [Fintype Y₁] [Fintype ι₂] [Fintype Y₂] [Fintype W] where
  /-- Ordered schedule of channel queries (`false` = channel 1, `true` = channel 2). -/
  sched : List Bool
  /-- Initial adversary quantum state. -/
  init : TwoAdvState ι₁ Y₁ ι₂ Y₂ W
  /-- Sequence of adversary isometries `U_0, U_1, ...`. -/
  unitary : ℕ → (TwoAdvState ι₁ Y₁ ι₂ Y₂ W →ₗᵢ[ℂ] TwoAdvState ι₁ Y₁ ι₂ Y₂ W)

/-- Channel-1 query count among the first `k` scheduled queries. -/
@[expose] def schedCountChan1 (sched : List Bool) (k : ℕ) : ℕ :=
  (sched.take k).count false

/-- Channel-2 query count among the first `k` scheduled queries. -/
@[expose] def schedCountChan2 (sched : List Bool) (k : ℕ) : ℕ :=
  (sched.take k).count true

/-- Zero steps incur zero channel-1 queries. -/
@[simp] theorem schedCountChan1_zero (sched : List Bool) : schedCountChan1 sched 0 = 0 :=
  rfl

/-- Zero steps incur zero channel-2 queries. -/
@[simp] theorem schedCountChan2_zero (sched : List Bool) : schedCountChan2 sched 0 = 0 :=
  rfl

/-- Step recurrence for channel-1 and channel-2 query counts. -/
theorem schedCount_succ_of_getElem? (sched : List Bool) (k : ℕ) :
    match sched[k]? with
    | none =>
      schedCountChan1 sched (k + 1) = schedCountChan1 sched k ∧
        schedCountChan2 sched (k + 1) = schedCountChan2 sched k
    | some false =>
      schedCountChan1 sched (k + 1) = schedCountChan1 sched k + 1 ∧
        schedCountChan2 sched (k + 1) = schedCountChan2 sched k
    | some true =>
      schedCountChan1 sched (k + 1) = schedCountChan1 sched k ∧
        schedCountChan2 sched (k + 1) = schedCountChan2 sched k + 1 := by
  cases h : sched[k]? with
  | none =>
    have hge : sched.length ≤ k := (List.getElem?_eq_none_iff).mp h
    have h1 : sched.take (k + 1) = sched := List.take_of_length_le (by omega)
    have h2 : sched.take k = sched := List.take_of_length_le hge
    simp only [schedCountChan1, schedCountChan2, h1, h2, and_self]
  | some b =>
    have hlt : k < sched.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at h
      cases h
    have hget : sched[k]'hlt = b := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans h)
    have htake : sched.take (k + 1) = sched.take k ++ [b] := by
      rw [List.take_succ_eq_append_getElem hlt, hget]
    cases b <;>
      simp only [schedCountChan1, schedCountChan2, htake, List.count_append, List.count_singleton,
        beq_iff_eq, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero, and_self]

/-- Swap channel-1 and channel-2 registers on `TwoAdvReg`. -/
@[expose] def swapAdvChans : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W ≃ TwoAdvReg ι₂ Y₂ ι₁ Y₁ W where
  toFun | ((x₁, y₁), (x₂, y₂), w) => ((x₂, y₂), (x₁, y₁), w)
  invFun | ((x₂, y₂), (x₁, y₁), w) => ((x₁, y₁), (x₂, y₂), w)
  left_inv | ((_, _), (_, _), _) => rfl
  right_inv | ((_, _), (_, _), _) => rfl

/-- Swap channel-1 and channel-2 registers and purified databases on `TwoJointState`. -/
@[expose] def swapChans :
    (TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × (OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂)) ≃
      (TwoAdvReg ι₂ Y₂ ι₁ Y₁ W × (OracleDB ι₂ Y₂ × OracleDB ι₁ Y₁)) where
  toFun | (((x₁, y₁), (x₂, y₂), w), (D₁, D₂)) => (((x₂, y₂), (x₁, y₁), w), (D₂, D₁))
  invFun | (((x₂, y₂), (x₁, y₁), w), (D₂, D₁)) => (((x₁, y₁), (x₂, y₂), w), (D₁, D₂))
  left_inv | (((_, _), (_, _), _), (_, _)) => rfl
  right_inv | (((_, _), (_, _), _), (_, _)) => rfl

/-- Coordinate equivalence bringing channel 1 into `JointState` form. -/
@[expose] def chan1Equiv :
    (TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × (OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂)) ≃
      ((ι₁ × Y₁ × ((ι₂ × Y₂ × W) × OracleDB ι₂ Y₂)) × OracleDB ι₁ Y₁) where
  toFun | (((x₁, y₁), (x₂, y₂), w), (D₁, D₂)) => ((x₁, y₁, ((x₂, y₂, w), D₂)), D₁)
  invFun | ((x₁, y₁, ((x₂, y₂, w), D₂)), D₁) => (((x₁, y₁), (x₂, y₂), w), (D₁, D₂))
  left_inv | (((_, _), (_, _), _), (_, _)) => rfl
  right_inv | ((_, _, ((_, _, _), _)), _) => rfl

/-- Coordinate equivalence bringing channel 2 into `JointState` form. -/
@[expose] def chan2Equiv :
    (TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × (OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂)) ≃
      ((ι₂ × Y₂ × ((ι₁ × Y₁ × W) × OracleDB ι₁ Y₁)) × OracleDB ι₂ Y₂) :=
  swapChans.trans chan1Equiv

/-- Adversary-only coordinate equivalence isolating channel 1. -/
@[expose] def advChan1Equiv :
    TwoAdvReg ι₁ Y₁ ι₂ Y₂ W ≃ (ι₁ × Y₁ × (ι₂ × Y₂ × W)) where
  toFun | ((x₁, y₁), (x₂, y₂), w) => (x₁, y₁, (x₂, y₂, w))
  invFun | (x₁, y₁, (x₂, y₂, w)) => ((x₁, y₁), (x₂, y₂), w)
  left_inv | ((_, _), (_, _), _) => rfl
  right_inv | (_, _, (_, _, _)) => rfl

private def advChan2Equiv :
    TwoAdvReg ι₁ Y₁ ι₂ Y₂ W ≃ (ι₂ × Y₂ × (ι₁ × Y₁ × W)) :=
  swapAdvChans.trans advChan1Equiv

private def chan1ToAdv2Equiv :
    (ι₂ × Y₂ × ((ι₁ × Y₁ × W) × OracleDB ι₁ Y₁)) ≃ ((ι₁ × Y₁ × (ι₂ × Y₂ × W)) × OracleDB ι₁ Y₁)
  where
  toFun | (x₂, y₂, ((x₁, y₁, w), D₁)) => ((x₁, y₁, (x₂, y₂, w)), D₁)
  invFun | ((x₁, y₁, (x₂, y₂, w)), D₁) => (x₂, y₂, ((x₁, y₁, w), D₁))
  left_inv | (_, _, ((_, _, _), _)) => rfl
  right_inv | ((_, _, (_, _, _)), _) => rfl

private def adv1DB2Equiv :
    (ι₁ × Y₁ × ((ι₂ × Y₂ × W) × OracleDB ι₂ Y₂)) ≃
      (TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × OracleDB ι₂ Y₂) where
  toFun | (x₁, y₁, ((x₂, y₂, w), D₂)) => (((x₁, y₁), (x₂, y₂), w), D₂)
  invFun | (((x₁, y₁), (x₂, y₂), w), D₂) => (x₁, y₁, ((x₂, y₂, w), D₂))
  left_inv | (_, _, ((_, _, _), _)) => rfl
  right_inv | (((_, _), (_, _), _), _) => rfl

end TwoChannel

/-! ### Standard adversary-side two-channel execution -/

section TwoChannelAlg

variable {ι₁ Y₁ ι₂ Y₂ W : Type*}
variable [Fintype ι₁] [Fintype Y₁] [Fintype ι₂] [Fintype Y₂] [Fintype W]

/-- Standard additive oracle unitary on channel 1 acting on `TwoAdvState`. -/
noncomputable def advOracleChan1 [AddCommGroup Y₁] (H₁ : ι₁ → Y₁) :
    TwoAdvState ι₁ Y₁ ι₂ Y₂ W ≃ₗᵢ[ℂ] TwoAdvState ι₁ Y₁ ι₂ Y₂ W :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ advChan1Equiv).trans
    ((valueOracle addStep H₁).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ advChan1Equiv).symm)

/-- Standard additive oracle unitary on channel 2 acting on `TwoAdvState`. -/
noncomputable def advOracleChan2 [AddCommGroup Y₂] (H₂ : ι₂ → Y₂) :
    TwoAdvState ι₁ Y₁ ι₂ Y₂ W ≃ₗᵢ[ℂ] TwoAdvState ι₁ Y₁ ι₂ Y₂ W :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ advChan2Equiv).trans
    ((valueOracle addStep H₂).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ advChan2Equiv).symm)

/-- Coordinate evaluation of `advOracleChan1 H₁`. -/
theorem advOracleChan1_apply [AddCommGroup Y₁] (H₁ : ι₁ → Y₁) (ψ : TwoAdvState ι₁ Y₁ ι₂ Y₂ W)
    (x₁ : ι₁) (y₁ : Y₁) (x₂ : ι₂) (y₂ : Y₂) (w : W) :
    (advOracleChan1 H₁ ψ).ofLp ((x₁, y₁), (x₂, y₂), w) =
      ψ.ofLp ((x₁, y₁ - H₁ x₁), (x₂, y₂), w) := by
  simp only [advOracleChan1, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.symm_symm, advChan1Equiv, Equiv.coe_fn_mk,
    valueOracle_apply, addStep_apply]
  rfl

/-- Coordinate evaluation of `advOracleChan2 H₂`. -/
theorem advOracleChan2_apply [AddCommGroup Y₂] (H₂ : ι₂ → Y₂) (ψ : TwoAdvState ι₁ Y₁ ι₂ Y₂ W)
    (x₁ : ι₁) (y₁ : Y₁) (x₂ : ι₂) (y₂ : Y₂) (w : W) :
    (advOracleChan2 H₂ ψ).ofLp ((x₁, y₁), (x₂, y₂), w) =
      ψ.ofLp ((x₁, y₁), (x₂, y₂ - H₂ x₂), w) := by
  simp only [advOracleChan2, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.symm_symm, advChan2Equiv, Equiv.trans_apply, swapAdvChans,
    advChan1Equiv, Equiv.coe_fn_mk, valueOracle_apply, addStep_apply]
  rfl

/-- Execute a `TwoChannelQromAlg` for `k` scheduled queries against fixed oracles `(H₁, H₂)`. -/
@[expose] noncomputable def TwoChannelQromAlg.runAt [AddCommGroup Y₁] [AddCommGroup Y₂]
    (A : TwoChannelQromAlg ι₁ Y₁ ι₂ Y₂ W) (H₁ : ι₁ → Y₁) (H₂ : ι₂ → Y₂) :
    ℕ → TwoAdvState ι₁ Y₁ ι₂ Y₂ W
  | 0 => A.unitary 0 A.init
  | k + 1 =>
    match A.sched[k]? with
    | none => A.runAt H₁ H₂ k
    | some false => A.unitary (k + 1) (advOracleChan1 H₁ (A.runAt H₁ H₂ k))
    | some true => A.unitary (k + 1) (advOracleChan2 H₂ (A.runAt H₁ H₂ k))

/-- Final state of `A` after all `A.sched.length` scheduled queries. -/
@[expose] noncomputable def TwoChannelQromAlg.run [AddCommGroup Y₁] [AddCommGroup Y₂]
    (A : TwoChannelQromAlg ι₁ Y₁ ι₂ Y₂ W) (H₁ : ι₁ → Y₁) (H₂ : ι₂ → Y₂) :
    TwoAdvState ι₁ Y₁ ι₂ Y₂ W :=
  A.runAt H₁ H₂ A.sched.length

/-- Executing a `TwoChannelQromAlg` preserves norms. -/
theorem TwoChannelQromAlg.norm_runAt [AddCommGroup Y₁] [AddCommGroup Y₂]
    (A : TwoChannelQromAlg ι₁ Y₁ ι₂ Y₂ W) (H₁ : ι₁ → Y₁) (H₂ : ι₂ → Y₂) (k : ℕ) :
    ‖A.runAt H₁ H₂ k‖ = ‖A.init‖ := by
  induction k with
  | zero => exact (A.unitary 0).norm_map A.init
  | succ k ih =>
    rw [TwoChannelQromAlg.runAt]
    cases A.sched[k]? with
    | none => exact ih
    | some b => cases b <;> rw [LinearIsometry.norm_map, LinearIsometryEquiv.norm_map, ih]

/-- Final two-channel state norm equals initial state norm. -/
theorem TwoChannelQromAlg.norm_run [AddCommGroup Y₁] [AddCommGroup Y₂]
    (A : TwoChannelQromAlg ι₁ Y₁ ι₂ Y₂ W) (H₁ : ι₁ → Y₁) (H₂ : ι₂ → Y₂) :
    ‖A.run H₁ H₂‖ = ‖A.init‖ :=
  A.norm_runAt H₁ H₂ A.sched.length

end TwoChannelAlg

/-! ### Joint states, channel decompression, and two-channel compressed-oracle equivalence -/

section TwoChannelJoint

variable {ι₁ Y₁ ι₂ Y₂ W : Type*}
variable [Fintype ι₁] [DecidableEq ι₁] [Fintype Y₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype Y₂]
variable [Fintype W]

/-- Lift an adversary isometry `U` on `TwoAdvState` to `TwoJointState`. -/
@[expose] noncomputable def liftTwoAdv
    (U : TwoAdvState ι₁ Y₁ ι₂ Y₂ W →ₗᵢ[ℂ] TwoAdvState ι₁ Y₁ ι₂ Y₂ W) :
    TwoJointState ι₁ Y₁ ι₂ Y₂ W →ₗᵢ[ℂ] TwoJointState ι₁ Y₁ ι₂ Y₂ W :=
  liftLeftIso U

/-- Coordinate evaluation of `liftTwoAdv U`. -/
@[simp] theorem liftTwoAdv_apply (U : TwoAdvState ι₁ Y₁ ι₂ Y₂ W →ₗᵢ[ℂ] TwoAdvState ι₁ Y₁ ι₂ Y₂ W)
    (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) (a : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W)
    (Ds : OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂) :
    (liftTwoAdv U ψ).ofLp (a, Ds) = (U (WithLp.toLp 2 fun a' => ψ.ofLp (a', Ds))).ofLp a :=
  liftLeftIso_apply U ψ a Ds

/-- Initial empty-database state for two channels: `|init⟩ ⊗ |∅₁⟩ ⊗ |∅₂⟩`. -/
@[expose] noncomputable def emptyTwoKet [DecidableEq Y₁] [DecidableEq Y₂]
    (init : TwoAdvState ι₁ Y₁ ι₂ Y₂ W) : TwoJointState ι₁ Y₁ ι₂ Y₂ W :=
  WithLp.toLp 2 fun (a, Ds) =>
    if Ds = (fun _ => none, fun _ => none) then init.ofLp a else 0

/-- Initial uniform-oracle superposition for two channels. -/
@[expose] noncomputable def uniformTwoKet (init : TwoAdvState ι₁ Y₁ ι₂ Y₂ W) :
    TwoJointState ι₁ Y₁ ι₂ Y₂ W :=
  WithLp.toLp 2 fun (a, (D₁, D₂)) =>
    if (∀ x : ι₁, (D₁ x).isSome) ∧ (∀ z : ι₂, (D₂ z).isSome) then
      (((Real.sqrt ((Fintype.card Y₁ : ℝ) ^ Fintype.card ι₁))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt ((Fintype.card Y₂ : ℝ) ^ Fintype.card ι₂))⁻¹ : ℝ) : ℂ) *
        init.ofLp a
    else 0

private theorem norm_emptyTwoKet [DecidableEq Y₁] [DecidableEq Y₂]
    (init : TwoAdvState ι₁ Y₁ ι₂ Y₂ W) :
    ‖emptyTwoKet init‖ = ‖init‖ :=
  norm_fixedSndKet init (fun _ => none, fun _ => none)

/-- Projection of `TwoJointState` onto database pairs satisfying `Bad`. -/
@[expose] noncomputable def projTwoDB
    (Bad : OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂ → Prop) [DecidablePred Bad] :
    TwoJointState ι₁ Y₁ ι₂ Y₂ W →ₗ[ℂ] TwoJointState ι₁ Y₁ ι₂ Y₂ W :=
  projOutcomes fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × (OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂) => Bad p.2

private theorem conj_chan2_eq_swap
    (U : JointState ι₂ Y₂ ((ι₁ × Y₁ × W) × OracleDB ι₁ Y₁) ≃ₗᵢ[ℂ]
      JointState ι₂ Y₂ ((ι₁ × Y₁ × W) × OracleDB ι₁ Y₁))
    (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan2Equiv).trans
        (U.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan2Equiv).symm)) ψ =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans).symm
        (((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv).trans
            (U.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv).symm))
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans ψ)) := by
  ext ⟨⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, w⟩, ⟨D₁, D₂⟩⟩
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.symm_symm]
  refine congrArg (fun φ => (U φ).ofLp ((x₂, y₂, ((x₁, y₁, w), D₁)), D₂)) ?_
  ext ⟨⟨x₂', y₂', ⟨⟨x₁', y₁', w'⟩, D₁'⟩⟩, D₂'⟩
  simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  rfl

end TwoChannelJoint

section TwoChannelDecomp

variable {ι₁ Y₁ ι₂ Y₂ W : Type*}
variable [Fintype ι₁] [DecidableEq ι₁] [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₁]
variable [Fintype ι₂] [DecidableEq ι₂] [Fintype Y₂] [DecidableEq Y₂] [Nonempty Y₂]
variable [Fintype W]

/-- Database decompression unitary on channel 1. -/
@[expose] noncomputable def decompChan1 :
    TwoJointState ι₁ Y₁ ι₂ Y₂ W ≃ₗᵢ[ℂ] TwoJointState ι₁ Y₁ ι₂ Y₂ W :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv).trans
    (decompAll.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv).symm)

/-- Database decompression unitary on channel 2. -/
@[expose] noncomputable def decompChan2 :
    TwoJointState ι₁ Y₁ ι₂ Y₂ W ≃ₗᵢ[ℂ] TwoJointState ι₁ Y₁ ι₂ Y₂ W :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan2Equiv).trans
    (decompAll.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan2Equiv).symm)

/-- Joint decompression unitary `decompChan2 ∘ decompChan1` on both oracle channels. -/
@[expose] noncomputable def decompBoth :
    TwoJointState ι₁ Y₁ ι₂ Y₂ W ≃ₗᵢ[ℂ] TwoJointState ι₁ Y₁ ι₂ Y₂ W :=
  decompChan1.trans decompChan2

omit [DecidableEq Y₁] [Nonempty Y₁] in
/-- Channel-2 decompression is channel-1 decompression conjugated by `swapChans`. -/
theorem decompChan2_eq_swap (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    decompChan2 ψ =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans).symm
        (decompChan1 (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans ψ)) :=
  conj_chan2_eq_swap decompAll ψ

omit [DecidableEq Y₂] [Nonempty Y₂] in
/-- Swapping channels intertwines `decompChan1` with `decompChan2`. -/
theorem swapChans_decompChan1_eq (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans (decompChan1 ψ) =
      decompChan2 (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans ψ) := by
  have hinv : LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans ψ) = ψ := by
    ext ⟨⟨⟨_, _⟩, ⟨_, _⟩, _⟩, ⟨_, _⟩⟩
    rfl
  rw [decompChan2_eq_swap, hinv]
  ext ⟨⟨⟨_, _⟩, ⟨_, _⟩, _⟩, ⟨_, _⟩⟩
  rfl

omit [DecidableEq Y₁] [Nonempty Y₁] in
private theorem comm_decompChan2_of_chan1Only
    (F : TwoJointState ι₁ Y₁ ι₂ Y₂ W →ₗᵢ[ℂ] TwoJointState ι₁ Y₁ ι₂ Y₂ W)
    (G : ValueState ι₂ Y₂ ((ι₁ × Y₁ × W) × OracleDB ι₁ Y₁) →ₗᵢ[ℂ]
      ValueState ι₂ Y₂ ((ι₁ × Y₁ × W) × OracleDB ι₁ Y₁))
    (hFG : ∀ ψ, LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan2Equiv (F ψ) =
      liftAdv G (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan2Equiv ψ))
    (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    F (decompChan2 ψ) = decompChan2 (F ψ) := by
  apply (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan2Equiv).injective
  simp only [hFG, decompChan2, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]
  exact liftAdv_decompAll_comm G _

omit [DecidableEq Y₁] [Nonempty Y₁] in
private theorem chan1Iso_comm_decompChan2
    (U₁ : JointState ι₁ Y₁ (ι₂ × Y₂ × W) ≃ₗᵢ[ℂ] JointState ι₁ Y₁ (ι₂ × Y₂ × W))
    (U₁_ext : JointState ι₁ Y₁ ((ι₂ × Y₂ × W) × OracleDB ι₂ Y₂) ≃ₗᵢ[ℂ]
      JointState ι₁ Y₁ ((ι₂ × Y₂ × W) × OracleDB ι₂ Y₂))
    (hagree : ∀ φ x₁ y₁ x₂ y₂ w D₁ D₂,
      (U₁_ext φ).ofLp ((x₁, y₁, ((x₂, y₂, w), D₂)), D₁) =
        (U₁ (WithLp.toLp 2 fun ((x₁', y₁', (x₂', y₂', w')), D₁') =>
          φ.ofLp ((x₁', y₁', ((x₂', y₂', w'), D₂)), D₁'))).ofLp ((x₁, y₁, (x₂, y₂, w)), D₁))
    (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv).trans
        (U₁_ext.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv).symm))
        (decompChan2 ψ) =
      decompChan2
        (((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv).trans
          (U₁_ext.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv).symm)) ψ) :=
  let G : ValueState ι₂ Y₂ ((ι₁ × Y₁ × W) × OracleDB ι₁ Y₁) →ₗᵢ[ℂ]
      ValueState ι₂ Y₂ ((ι₁ × Y₁ × W) × OracleDB ι₁ Y₁) :=
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1ToAdv2Equiv).trans
      (U₁.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1ToAdv2Equiv).symm)).toLinearIsometry
  comm_decompChan2_of_chan1Only
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv).trans
      (U₁_ext.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv).symm)).toLinearIsometry G
    (fun φ => by
      ext ⟨⟨x₂, y₂, ⟨⟨x₁, y₁, w⟩, D₁⟩⟩, D₂⟩
      rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, liftAdv_apply]
      change (U₁_ext (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv φ)).ofLp
          ((x₁, y₁, ((x₂, y₂, w), D₂)), D₁) = _
      rw [hagree]
      refine congrArg (fun v => (U₁ v).ofLp ((x₁, y₁, (x₂, y₂, w)), D₁)) ?_
      ext ⟨⟨x₁', y₁', ⟨x₂', y₂', w'⟩⟩, D₁'⟩
      rfl)
    ψ

omit [DecidableEq Y₂] [Nonempty Y₂] in
/-- `decompList` commutes with dropping an unused workspace register. -/
theorem decompList_drop_extra_work
    (l : List ι₁) (φ : JointState ι₁ Y₁ ((ι₂ × Y₂ × W) × OracleDB ι₂ Y₂))
    (x₁ : ι₁) (y₁ : Y₁) (x₂ : ι₂) (y₂ : Y₂) (w : W) (D₁ : OracleDB ι₁ Y₁) (D₂ : OracleDB ι₂ Y₂) :
    (decompList l φ).ofLp ((x₁, y₁, ((x₂, y₂, w), D₂)), D₁) =
      (decompList l (WithLp.toLp 2 fun ((x₁', y₁', (x₂', y₂', w')), D₁') =>
        φ.ofLp ((x₁', y₁', ((x₂', y₂', w'), D₂)), D₁'))).ofLp ((x₁, y₁, (x₂, y₂, w)), D₁) := by
  induction l generalizing φ with
  | nil => simp only [decompList_nil]
  | cons z zs ih =>
    simp only [decompList_cons]
    rw [ih]
    refine decompList_eq_of_eq_on_adv zs (fun D₁' => ?_) D₁
    rw [decompSlot_apply, decompSlot_apply]

/-- `decompChan1` and `decompChan2` commute (disjoint oracle registers). -/
theorem decompChan1_decompChan2_comm (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    decompChan1 (decompChan2 ψ) = decompChan2 (decompChan1 ψ) :=
  chan1Iso_comm_decompChan2 decompAll decompAll
    (fun φ x₁ y₁ x₂ y₂ w D₁ D₂ => by
      rw [decompAll_eq_decompList, decompAll_eq_decompList]
      exact decompList_drop_extra_work _ φ x₁ y₁ x₂ y₂ w D₁ D₂)
    ψ

/-- Swapping channels commutes with `decompBoth`. -/
theorem swapChans_decompBoth_eq (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans (decompBoth ψ) =
      decompBoth (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans ψ) := by
  rw [decompBoth, decompBoth, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    decompChan2_eq_swap, LinearIsometryEquiv.apply_symm_apply, swapChans_decompChan1_eq,
    decompChan1_decompChan2_comm]

omit [DecidableEq Y₂] [Nonempty Y₂] in
private theorem liftTwoAdv_decompChan1_comm
    (U : TwoAdvState ι₁ Y₁ ι₂ Y₂ W →ₗᵢ[ℂ] TwoAdvState ι₁ Y₁ ι₂ Y₂ W)
    (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    liftTwoAdv U (decompChan1 ψ) = decompChan1 (liftTwoAdv U ψ) := by
  let G : ValueState ι₁ Y₁ ((ι₂ × Y₂ × W) × OracleDB ι₂ Y₂) →ₗᵢ[ℂ]
      ValueState ι₁ Y₁ ((ι₂ × Y₂ × W) × OracleDB ι₂ Y₂) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ adv1DB2Equiv).symm.toLinearIsometry.comp
      ((liftLeftIso U).comp (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ adv1DB2Equiv).toLinearIsometry)
  have hFG (φ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv (liftTwoAdv U φ) =
        liftAdv G (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv φ) := by
    ext ⟨⟨x₁, y₁, ⟨⟨x₂, y₂, w⟩, D₂⟩⟩, D₁⟩
    simp only [G, LinearIsometryEquiv.piLpCongrLeft_apply, LinearIsometryEquiv.piLpCongrLeft_symm,
      Equiv.piCongrLeft'_apply, liftAdv_apply, LinearIsometry.coe_comp, Function.comp_apply,
      LinearIsometryEquiv.coe_toLinearIsometry, chan1Equiv, adv1DB2Equiv, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk, Equiv.symm_symm, liftTwoAdv_apply, liftLeftIso_apply]
  apply (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv).injective
  simp only [hFG, decompChan1, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]
  exact liftAdv_decompAll_comm G _

omit [DecidableEq Y₁] [Nonempty Y₁] in
private theorem liftTwoAdv_decompChan2_comm
    (U : TwoAdvState ι₁ Y₁ ι₂ Y₂ W →ₗᵢ[ℂ] TwoAdvState ι₁ Y₁ ι₂ Y₂ W)
    (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    liftTwoAdv U (decompChan2 ψ) = decompChan2 (liftTwoAdv U ψ) := by
  let U' : TwoAdvState ι₂ Y₂ ι₁ Y₁ W →ₗᵢ[ℂ] TwoAdvState ι₂ Y₂ ι₁ Y₁ W :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapAdvChans).toLinearIsometry.comp
      (U.comp (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapAdvChans).symm.toLinearIsometry)
  have hswap (φ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans (liftTwoAdv U φ) =
        liftTwoAdv U' (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans φ) := by
    ext ⟨⟨⟨x₂, y₂⟩, ⟨x₁, y₁⟩, w⟩, ⟨D₂, D₁⟩⟩
    simp only [U', LinearIsometryEquiv.piLpCongrLeft_apply, LinearIsometryEquiv.piLpCongrLeft_symm,
      Equiv.piCongrLeft'_apply, liftTwoAdv_apply, swapChans, swapAdvChans, Equiv.coe_fn_symm_mk]
    refine congrArg (fun v => (U v).ofLp ((x₁, y₁), (x₂, y₂), w)) ?_
    ext ⟨⟨x₁', y₁'⟩, ⟨x₂', y₂'⟩, w'⟩
    rfl
  apply (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans).injective
  rw [hswap, decompChan2_eq_swap, decompChan2_eq_swap, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply, hswap]
  exact liftTwoAdv_decompChan1_comm U' (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans ψ)

private theorem liftTwoAdv_decompBoth_comm
    (U : TwoAdvState ι₁ Y₁ ι₂ Y₂ W →ₗᵢ[ℂ] TwoAdvState ι₁ Y₁ ι₂ Y₂ W)
    (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    liftTwoAdv U (decompBoth ψ) = decompBoth (liftTwoAdv U ψ) := by
  simp only [decompBoth, LinearIsometryEquiv.trans_apply]
  rw [liftTwoAdv_decompChan2_comm, liftTwoAdv_decompChan1_comm]

omit [DecidableEq Y₂] [Nonempty Y₂] in
private theorem decompChan1_involutive (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    decompChan1 (decompChan1 ψ) = ψ := by
  simp only [decompChan1, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
    decompAll_involutive, LinearIsometryEquiv.symm_apply_apply]

/-- `decompBoth` is involutive. -/
@[simp] theorem decompBoth_involutive (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    decompBoth (decompBoth ψ) = ψ := by
  have h2 (φ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) : decompChan2 (decompChan2 φ) = φ := by
    rw [decompChan2_eq_swap, decompChan2_eq_swap, LinearIsometryEquiv.apply_symm_apply,
      decompChan1_involutive, LinearIsometryEquiv.symm_apply_apply]
  simp only [decompBoth, LinearIsometryEquiv.trans_apply]
  rw [decompChan1_decompChan2_comm, h2, decompChan1_involutive]

omit [DecidableEq Y₂] [Nonempty Y₂] in
private theorem decompChan1_comm_projAdv (P : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W → Prop) [DecidablePred P]
    (φ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    projOutcomes (fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × _ => P p.1) (decompChan1 φ) =
      decompChan1 (projOutcomes (fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × _ => P p.1) φ) := by
  ext ⟨⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, w⟩, ⟨D₁, D₂⟩⟩
  simp only [projOutcomes_apply, decompChan1, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.symm_symm]
  by_cases hP : P ((x₁, y₁), (x₂, y₂), w)
  · rw [ite_eq_left_iff.mpr fun hn => absurd hP hn]
    refine decompAll_eq_of_eq_on_adv (fun D₁' => ?_) D₁
    simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      projOutcomes_apply]
    exact (ite_eq_left_iff.mpr fun hn => absurd hP hn).symm
  · rw [ite_eq_right_iff.mpr fun hc => absurd hc hP]
    have h0 : (decompAll (0 : JointState ι₁ Y₁ ((ι₂ × Y₂ × W) × OracleDB ι₂ Y₂))).ofLp
        ((x₁, y₁, ((x₂, y₂, w), D₂)), D₁) = 0 := by
      rw [map_zero]
      rfl
    rw [← h0]
    refine decompAll_eq_of_eq_on_adv (fun D₁' => ?_) D₁
    simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      projOutcomes_apply, WithLp.ofLp_zero, Pi.zero_apply]
    exact (ite_eq_right_iff.mpr fun hc => absurd hc hP).symm

/-- `decompBoth` commutes with projecting purely on the adversary register `a`. -/
theorem decompBoth_comm_projAdv (P : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W → Prop) [DecidablePred P]
    (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    projOutcomes (fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × _ => P p.1) (decompBoth ψ) =
      decompBoth (projOutcomes (fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × _ => P p.1) ψ) := by
  have h2 (φ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
      projOutcomes (fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × _ => P p.1) (decompChan2 φ) =
        decompChan2 (projOutcomes (fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × _ => P p.1) φ) := by
    let P' (a : TwoAdvReg ι₂ Y₂ ι₁ Y₁ W) : Prop := P (swapAdvChans.symm a)
    have hsw (ξ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
        LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans
            (projOutcomes (fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × _ => P p.1) ξ) =
          projOutcomes (fun p : TwoAdvReg ι₂ Y₂ ι₁ Y₁ W × _ => P' p.1)
            (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans ξ) := by
      ext ⟨⟨⟨x₂, y₂⟩, ⟨x₁, y₁⟩, w⟩, ⟨D₂, D₁⟩⟩
      simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
        projOutcomes_apply, P', swapAdvChans, swapChans]
      rfl
    apply (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans).injective
    rw [hsw, decompChan2_eq_swap, decompChan2_eq_swap, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply, decompChan1_comm_projAdv P', ← hsw]
  simp only [decompBoth, LinearIsometryEquiv.trans_apply]
  rw [h2, decompChan1_comm_projAdv]

private theorem decompBoth_emptyTwoKet (init : TwoAdvState ι₁ Y₁ ι₂ Y₂ W) :
    decompBoth (emptyTwoKet init) = uniformTwoKet init := by
  let init1 : ValueState ι₁ Y₁ ((ι₂ × Y₂ × W) × OracleDB ι₂ Y₂) :=
    WithLp.toLp 2 fun (x₁, y₁, ((x₂, y₂, w), D₂)) =>
      if D₂ = fun _ => none then init.ofLp ((x₁, y₁), (x₂, y₂), w) else 0
  have h1 : decompChan1 (emptyTwoKet init) =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv).symm (uniformOracleKet init1) := by
    have hpre : LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv (emptyTwoKet init) =
        emptyOracleKet init1 := by
      ext ⟨⟨x₁, y₁, ⟨⟨x₂, y₂, w⟩, D₂⟩⟩, D₁⟩
      simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
        emptyOracleKet_apply, emptyTwoKet, init1, chan1Equiv, Equiv.coe_fn_symm_mk, Prod.mk.injEq]
      split_ifs <;> tauto
    rw [decompChan1, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hpre,
      decompAll_emptyOracleKet]
  let init2 : ValueState ι₂ Y₂ ((ι₁ × Y₁ × W) × OracleDB ι₁ Y₁) :=
    WithLp.toLp 2 fun (x₂, y₂, ((x₁, y₁, w), D₁)) =>
      if ∀ x : ι₁, (D₁ x).isSome then
        (((Real.sqrt ((Fintype.card Y₁ : ℝ) ^ Fintype.card ι₁))⁻¹ : ℝ) : ℂ) *
          init.ofLp ((x₁, y₁), (x₂, y₂), w)
      else 0
  have h2 : LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan2Equiv
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv).symm (uniformOracleKet init1)) =
      emptyOracleKet init2 := by
    ext ⟨⟨x₂, y₂, ⟨⟨x₁, y₁, w⟩, D₁⟩⟩, D₂⟩
    simp only [LinearIsometryEquiv.piLpCongrLeft_apply, LinearIsometryEquiv.piLpCongrLeft_symm,
      Equiv.piCongrLeft'_apply, Equiv.symm_symm, emptyOracleKet_apply, chan2Equiv,
      Equiv.symm_trans_apply, swapChans, chan1Equiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      uniformOracleKet_apply, init1, init2]
    split_ifs <;> simp only [mul_zero]
  rw [decompBoth, LinearIsometryEquiv.trans_apply, h1, decompChan2,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, h2,
    decompAll_emptyOracleKet]
  ext ⟨⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, w⟩, ⟨D₁, D₂⟩⟩
  simp only [LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.symm_symm, chan2Equiv, Equiv.trans_apply, swapChans, chan1Equiv,
    Equiv.coe_fn_mk, uniformOracleKet_apply, uniformTwoKet, init2]
  by_cases h1' : ∀ x : ι₁, (D₁ x).isSome <;> by_cases h2' : ∀ z : ι₂, (D₂ z).isSome <;>
    simp only [h1', h2', implies_true, and_self, and_false, false_and, ↓reduceIte, mul_zero]
  ring

end TwoChannelDecomp

section TwoChannelOracle

variable {ι₁ Y₁ ι₂ Y₂ W : Type*}
variable [Fintype ι₁] [DecidableEq ι₁] [Fintype Y₁] [DecidableEq Y₁] [AddCommGroup Y₁]
variable [Fintype ι₂] [DecidableEq ι₂] [Fintype Y₂] [DecidableEq Y₂] [AddCommGroup Y₂]
variable [Fintype W]

/-- Purified standard oracle unitary on channel 1. -/
@[expose] noncomputable def stdChan1 :
    TwoJointState ι₁ Y₁ ι₂ Y₂ W ≃ₗᵢ[ℂ] TwoJointState ι₁ Y₁ ι₂ Y₂ W :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv).trans
    (stdJointOracle.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv).symm)

/-- Purified standard oracle unitary on channel 2. -/
@[expose] noncomputable def stdChan2 :
    TwoJointState ι₁ Y₁ ι₂ Y₂ W ≃ₗᵢ[ℂ] TwoJointState ι₁ Y₁ ι₂ Y₂ W :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan2Equiv).trans
    (stdJointOracle.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan2Equiv).symm)

omit [DecidableEq Y₁] [DecidableEq Y₂] [AddCommGroup Y₂] in
/-- Coordinate evaluation of `stdChan1 ψ`. -/
theorem stdChan1_apply (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W)
    (x₁ : ι₁) (y₁ : Y₁) (x₂ : ι₂) (y₂ : Y₂) (w : W)
    (D₁ : OracleDB ι₁ Y₁) (D₂ : OracleDB ι₂ Y₂) :
    (stdChan1 ψ).ofLp (((x₁, y₁), (x₂, y₂), w), (D₁, D₂)) =
      match D₁ x₁ with
      | none => ψ.ofLp (((x₁, y₁), (x₂, y₂), w), (D₁, D₂))
      | some v => ψ.ofLp (((x₁, y₁ - v), (x₂, y₂), w), (D₁, D₂)) := by
  cases hD : D₁ x₁ with
  | none => exact stdJointOracle_apply_none _ x₁ y₁ _ D₁ hD
  | some v => exact stdJointOracle_apply_some _ x₁ y₁ _ D₁ hD

omit [DecidableEq Y₁] [AddCommGroup Y₁] [DecidableEq Y₂] in
/-- Coordinate evaluation of `stdChan2 ψ`. -/
theorem stdChan2_apply (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W)
    (x₁ : ι₁) (y₁ : Y₁) (x₂ : ι₂) (y₂ : Y₂) (w : W)
    (D₁ : OracleDB ι₁ Y₁) (D₂ : OracleDB ι₂ Y₂) :
    (stdChan2 ψ).ofLp (((x₁, y₁), (x₂, y₂), w), (D₁, D₂)) =
      match D₂ x₂ with
      | none => ψ.ofLp (((x₁, y₁), (x₂, y₂), w), (D₁, D₂))
      | some v => ψ.ofLp (((x₁, y₁), (x₂, y₂ - v), w), (D₁, D₂)) := by
  cases hD : D₂ x₂ with
  | none => exact stdJointOracle_apply_none _ x₂ y₂ _ D₂ hD
  | some v => exact stdJointOracle_apply_some _ x₂ y₂ _ D₂ hD

/-- Compressed standard oracle unitary on channel 1. -/
@[expose] noncomputable def compChan1 :
    TwoJointState ι₁ Y₁ ι₂ Y₂ W ≃ₗᵢ[ℂ] TwoJointState ι₁ Y₁ ι₂ Y₂ W :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv).trans
    (compJointOracle.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv).symm)

/-- Compressed standard oracle unitary on channel 2. -/
@[expose] noncomputable def compChan2 :
    TwoJointState ι₁ Y₁ ι₂ Y₂ W ≃ₗᵢ[ℂ] TwoJointState ι₁ Y₁ ι₂ Y₂ W :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan2Equiv).trans
    (compJointOracle.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan2Equiv).symm)

omit [DecidableEq Y₁] [AddCommGroup Y₁] [DecidableEq Y₂] in
/-- Channel-2 standard oracle equals channel-1 standard oracle conjugated by `swapChans`. -/
theorem stdChan2_eq_swap (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    stdChan2 ψ =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans).symm
        (stdChan1 (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans ψ)) :=
  conj_chan2_eq_swap stdJointOracle ψ

omit [DecidableEq Y₁] [AddCommGroup Y₁] in
/-- Channel-2 compressed oracle equals channel-1 compressed oracle conjugated by `swapChans`. -/
theorem compChan2_eq_swap (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    compChan2 ψ =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans).symm
        (compChan1 (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans ψ)) :=
  conj_chan2_eq_swap compJointOracle ψ

omit [DecidableEq Y₁] in
private theorem stdChan1_decompChan2_comm (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    stdChan1 (decompChan2 ψ) = decompChan2 (stdChan1 ψ) :=
  chan1Iso_comm_decompChan2 stdJointOracle stdJointOracle
    (fun φ x₁ y₁ x₂ y₂ w D₁ D₂ => by
      cases hD : D₁ x₁ with
      | none =>
        rw [stdJointOracle_apply_none _ x₁ y₁ _ D₁ hD, stdJointOracle_apply_none _ x₁ y₁ _ D₁ hD]
      | some h =>
        rw [stdJointOracle_apply_some _ x₁ y₁ _ D₁ hD, stdJointOracle_apply_some _ x₁ y₁ _ D₁ hD])
    ψ

omit [DecidableEq Y₂] in
private theorem stdChan2_decompChan1_comm (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    stdChan2 (decompChan1 ψ) = decompChan1 (stdChan2 ψ) := by
  apply (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans).injective
  rw [stdChan2_eq_swap, LinearIsometryEquiv.apply_symm_apply, swapChans_decompChan1_eq,
    swapChans_decompChan1_eq, stdChan2_eq_swap, LinearIsometryEquiv.apply_symm_apply]
  exact stdChan1_decompChan2_comm (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans ψ)

private theorem decompBoth_compChan1 (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    decompBoth (compChan1 ψ) = stdChan1 (decompBoth ψ) := by
  have h : decompChan1 (compChan1 ψ) = stdChan1 (decompChan1 ψ) := by
    simp only [compChan1, stdChan1, decompChan1, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply, compJointOracle_eq, decompAll_involutive]
  simp only [decompBoth, LinearIsometryEquiv.trans_apply, h, stdChan1_decompChan2_comm]

private theorem decompBoth_compChan2 (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    decompBoth (compChan2 ψ) = stdChan2 (decompBoth ψ) := by
  have h : decompChan2 (compChan2 ψ) = stdChan2 (decompChan2 ψ) := by
    simp only [compChan2, stdChan2, decompChan2, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply, compJointOracle_eq, decompAll_involutive]
  simp only [decompBoth, LinearIsometryEquiv.trans_apply]
  rw [← decompChan1_decompChan2_comm, h, ← stdChan2_decompChan1_comm, decompChan1_decompChan2_comm]

/-- Purified standard two-channel QROM execution of `A` for `k` queries. -/
@[expose] noncomputable def stdTwoRun (A : TwoChannelQromAlg ι₁ Y₁ ι₂ Y₂ W) :
    ℕ → TwoJointState ι₁ Y₁ ι₂ Y₂ W
  | 0 => liftTwoAdv (A.unitary 0) (uniformTwoKet A.init)
  | k + 1 =>
    match A.sched[k]? with
    | none => stdTwoRun A k
    | some false => liftTwoAdv (A.unitary (k + 1)) (stdChan1 (stdTwoRun A k))
    | some true => liftTwoAdv (A.unitary (k + 1)) (stdChan2 (stdTwoRun A k))

/-- Compressed two-channel QROM execution of `A` for `k` queries. -/
@[expose] noncomputable def compTwoRun (A : TwoChannelQromAlg ι₁ Y₁ ι₂ Y₂ W) :
    ℕ → TwoJointState ι₁ Y₁ ι₂ Y₂ W
  | 0 => liftTwoAdv (A.unitary 0) (emptyTwoKet A.init)
  | k + 1 =>
    match A.sched[k]? with
    | none => compTwoRun A k
    | some false => liftTwoAdv (A.unitary (k + 1)) (compChan1 (compTwoRun A k))
    | some true => liftTwoAdv (A.unitary (k + 1)) (compChan2 (compTwoRun A k))

/-- `compTwoRun` preserves norms. -/
theorem norm_compTwoRun (A : TwoChannelQromAlg ι₁ Y₁ ι₂ Y₂ W) (k : ℕ) :
    ‖compTwoRun A k‖ = ‖A.init‖ := by
  induction k with
  | zero => rw [compTwoRun, LinearIsometry.norm_map, norm_emptyTwoKet]
  | succ k ih =>
    rw [compTwoRun]
    cases A.sched[k]? with
    | none => exact ih
    | some b => cases b <;> rw [LinearIsometry.norm_map, LinearIsometryEquiv.norm_map, ih]

/-- **Exact Two-Channel Standard-QROM ↔ Compressed-Oracle Equivalence**. -/
theorem stdTwoRun_eq_decompBoth_compTwoRun (A : TwoChannelQromAlg ι₁ Y₁ ι₂ Y₂ W) (k : ℕ) :
    stdTwoRun A k = decompBoth (compTwoRun A k) := by
  induction k with
  | zero =>
    rw [stdTwoRun, compTwoRun, ← decompBoth_emptyTwoKet, liftTwoAdv_decompBoth_comm]
  | succ k ih =>
    rw [stdTwoRun, compTwoRun]
    cases A.sched[k]? with
    | none => exact ih
    | some b =>
      cases b
      · rw [ih, ← decompBoth_compChan1, liftTwoAdv_decompBoth_comm]
      · rw [ih, ← decompBoth_compChan2, liftTwoAdv_decompBoth_comm]

end TwoChannelOracle

end Cslib.Crypto.QROM
