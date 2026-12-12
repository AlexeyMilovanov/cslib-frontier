/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.LowDensityFPSI.ConflictColoring
public import CslibFrontier.Crypto.Protocols.VOLE.PSI.SlackOPRF

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance.Coupling
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.NormNum.Prime

/-!
# Ideal two-stage spatial-hashing fuzzy PSI without `3δ` leakage

In fuzzy PSI over the integer lattice, a receiver holding points `Y` learns which of them lie within
`L_∞` distance `δ` of some sender center in `X`. Garimella, Rosulek and Singh
[GarimellaRosulekSingh2022] reduce this to comparing *cells*: the sender hashes each center to its
grid cell of width `2δ + 1`, and the receiver queries the at most `2 ^ d` cells covering the
`δ`-ball of each of its points. Comparing cells alone reveals too much: a receiver point at
distance up to `3δ` can share a cell with a center (`cellInter_ne_fuzzyInter`, sharp by
`distLinf_le_three_mul_of_mem_cellCoverLinf`).

This file analyzes a two-stage protocol in the ideal-VOLE and ideal-stage-2 hybrid that reveals
exactly the fuzzy intersection in the semi-honest, receiver-output-only model. Stage 1 uses the
VOLE-based OPRF (`slackOPRFExecDist`) and a full public random function `H₂` to give the parties
additive shares of `(x, 0)` whenever the receiver queries the cell of center `x`, and of a
random-looking value otherwise. Stage 2 is an ideal functionality that checks, on the shares, that
the authentication component is `0` and that the point component is in the modular `δ`-ball of the
receiver's point, and reveals one bit per receiver point (and nothing to the sender). The analysis
is **original**, in the ideal-VOLE, non-programmable full random-function and ideal-stage-2 hybrid,
after [GarimellaRosulekSingh2022]; it is not a statement of that paper's theorems.

## Scope

* **Model**: semi-honest parties, receiver-output-only (the sender receives no stage-2 output).
  Malicious security and mutual output are out of scope (tracked in #14000).
* **Ideal VOLE and random function**: VOLE is modeled by `voleIdealDist` (instantiating
  `voleIdealDist` with a concrete computational VOLE protocol is tracked in #14000), and `H₂` is a
  non-programmable uniform random function exposed in full in both parties' views.
* **Ideal stage 2**: Stage 1 sends an `nX`-entry `sS`-masked table while ideal stage 2 checks all
  `nX * (queryCells δ Y).card` pairs `(a, q)`. Because `sS` is held back from the receiver's view
  and consumed only inside ideal stage 2, `sS` unconditionally pads `stage1Msg` in this hybrid;
  instantiating stage 2 with a concrete DIF/FSS or 2PC subprotocol (such as `SuccinctBallDIF`) must
  match that interface and is tracked in #14000.

## Main definitions

* `linfDist`: `distLinf` as a `SymmDist`, so `fuzzyInter linfDist δ X Ys` is the ideal output.
* `cellInter`: the receiver points that share a cell cover with some center.
* `spatialQueryKeys`, `embedMod`, `inBallMod`: query enumeration and the modular ball check.
* `TwoStageExecution`, `TwoStageSenderView`, `TwoStageReceiverView`: execution transcripts and the
  parties' complete semi-honest views (including the full public random function `H₂` and each
  party's local coins).
* `twoStageIdealExecDist`, `twoStageOutput`, `twoStageSim`: ideal-hybrid execution, receiver output,
  and non-programmable simulator.

## Main results

* `cellInter_ne_fuzzyInter`: comparing cells leaks non-matches at distance `3δ`.
* `twoStage_ideal_fuzzyInter_subset_output`: no false negatives in the ideal hybrid.
* `twoStage_ideal_output_ne_prob_le`: assuming `4δ < M`, a right inverse `R`, and distinct OKVS
  rows for distinct center/query cells, the ideal-hybrid output differs from the fuzzy intersection
  with probability at most `2 * nX * nY * 2 ^ d / |F|`.
* `twoStage_ideal_receiver_private`: the semi-honest sender's complete view is exactly uniform in
  the ideal-VOLE, receiver-output-only hybrid.
* `twoStage_ideal_sender_sim_le`: the semi-honest receiver's complete view (with full access to
  `H₂`) in the ideal-VOLE / ideal-stage-2 hybrid is within `2 * nX * nY * 2 ^ d / |F|` of a
  simulator that sees only `Y`, `nX`, and the fuzzy intersection.

## References

* [G. Garimella, M. Rosulek, J. Singh, *Structure-Aware Private Set Intersection, with Applications
  to Fuzzy Matching*][GarimellaRosulekSingh2022]
* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021]
-/

public section

open Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE Cslib.Crypto.Protocols.VOLE.PSI
open Cslib.Probability
open Cslib.Crypto.Protocols.LowDensityFPSI (SymmDist fuzzyInter)
open scoped ENNReal Cslib.Probability.PMF

namespace Cslib.Crypto.Protocols.StructureAwarePSI

variable {d nX nY : ℕ}

/-! ### 1. The ideal output, cell candidates, and `3δ` leakage -/

/-- The `L_∞` distance `distLinf` as a `SymmDist`. -/
@[expose] def linfDist : SymmDist (Fin d → ℤ) where
  toFun := distLinf
  self_zero' := distLinf_self
  symm' := distLinf_comm
  triangle' := distLinf_triangle

@[simp] theorem linfDist_apply (x y : Fin d → ℤ) : linfDist x y = distLinf x y := rfl

/-- The receiver points whose cell cover contains the cell of some sender center: what a protocol
comparing cells alone reveals. -/
@[expose] def cellInter (δ : ℕ) (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ) :
    Finset (Fin d → ℤ) :=
  (Finset.univ.image Y).filter fun y => ∃ a, gridCell δ (X a) ∈ cellCoverLinf δ y

/-- Integers in the same width-`(2δ + 1)` bucket as `b ± δ` are within `3δ` of `b`. -/
private theorem natAbs_sub_le_three_mul {δ : ℕ} {a b c : ℤ} (hc : c = b - δ ∨ c = b + δ)
    (h : a / ((2 * δ + 1 : ℕ) : ℤ) = c / ((2 * δ + 1 : ℕ) : ℤ)) : (a - b).natAbs ≤ 3 * δ := by
  set w : ℤ := ((2 * δ + 1 : ℕ) : ℤ)
  have hw : 0 < w := Int.natCast_pos.mpr (Nat.succ_pos _)
  have hw_eq : w = 2 * (δ : ℤ) + 1 := by omega
  have hmul : w * (a / w) = w * (c / w) := congrArg (w * ·) h
  have ha := Int.mul_ediv_add_emod a w
  have hc' := Int.mul_ediv_add_emod c w
  have ha0 := Int.emod_nonneg a hw.ne'
  have hc0 := Int.emod_nonneg c hw.ne'
  have haw := Int.emod_lt_of_pos a hw
  have hcw := Int.emod_lt_of_pos c hw
  omega

/-- A center whose cell lies in the cover of `y` is within `L_∞` distance `3δ` of `y`. -/
theorem distLinf_le_three_mul_of_mem_cellCoverLinf {δ : ℕ} {x y : Fin d → ℤ}
    (h : gridCell δ x ∈ cellCoverLinf δ y) : distLinf x y ≤ 3 * δ :=
  distLinf_le_iff.mpr fun i => (mem_cellCoverLinf_iff.mp h i).elim
    (natAbs_sub_le_three_mul (Or.inl rfl)) (natAbs_sub_le_three_mul (Or.inr rfl))

/-- **Comparing cells alone leaks at distance `3δ`.** For `d ≥ 1` and `δ ≥ 1`, the center `0` and
the receiver point `(3δ, …, 3δ)` are at `L_∞` distance `3δ > δ`, so the point is not in the fuzzy
intersection, yet it shares a cell cover with the center. The distance `3δ` is the worst case by
`distLinf_le_three_mul_of_mem_cellCoverLinf`. -/
theorem cellInter_ne_fuzzyInter (hd : 0 < d) {δ : ℕ} (hδ : 0 < δ) :
    let X : Fin 1 → Fin d → ℤ := fun _ _ => 0
    let Y : Fin 1 → Fin d → ℤ := fun _ _ => 3 * δ
    distLinf (X 0) (Y 0) = 3 * δ ∧ Y 0 ∉ fuzzyInter linfDist δ X (Finset.univ.image Y) ∧
      Y 0 ∈ cellInter δ X Y := by
  intro X Y
  have hdist : distLinf (X 0) (Y 0) = 3 * δ := by
    refine le_antisymm (distLinf_le_iff.mpr fun _ => ?_) ?_
    · simp only [X, Y]
      omega
    calc 3 * δ = (X 0 ⟨0, hd⟩ - Y 0 ⟨0, hd⟩).natAbs := by
          simp only [X, Y]
          omega
      _ ≤ _ := distLinf_le_iff.mp le_rfl _
  refine ⟨hdist, fun hmem => ?_, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Y
    (Finset.mem_univ 0), 0, mem_cellCoverLinf_iff.mpr fun _ => Or.inl ?_⟩⟩
  · obtain ⟨-, k, hk⟩ := Finset.mem_filter.mp hmem
    rw [linfDist_apply, distLinf_comm, Subsingleton.elim k 0, hdist] at hk
    omega
  · simp only [X, Y, gridCell, Int.zero_ediv]
    refine (Int.ediv_eq_zero_of_lt (by omega) ?_).symm
    push_cast
    omega

/-! ### 2. Query enumeration and the modular ball check -/

/-- The receiver's query cells `queryCells δ Y`, enumerated: the keys its OKVS encodes. -/
@[expose] noncomputable def spatialQueryKeys (δ : ℕ) (Y : Fin nY → Fin d → ℤ) :
    Fin (queryCells δ Y).card → Fin d → ℤ :=
  fun q => ((queryCells δ Y).equivFin.symm q).val

theorem spatialQueryKeys_injective (δ : ℕ) (Y : Fin nY → Fin d → ℤ) :
    Function.Injective (spatialQueryKeys δ Y) :=
  fun _ _ h => (queryCells δ Y).equivFin.symm.injective (Subtype.ext h)

theorem exists_spatialQueryKeys_eq_iff {δ : ℕ} {Y : Fin nY → Fin d → ℤ} {z : Fin d → ℤ} :
    (∃ q, spatialQueryKeys δ Y q = z) ↔ z ∈ queryCells δ Y :=
  ⟨fun ⟨q, h⟩ => h ▸ ((queryCells δ Y).equivFin.symm q).property,
    fun hz => ⟨(queryCells δ Y).equivFin ⟨z, hz⟩, by simp [spatialQueryKeys]⟩⟩

/-- Coordinate-wise reduction of a lattice point modulo `M`. -/
@[expose] def embedMod (M : ℕ) (x : Fin d → ℤ) : Fin d → ZMod M := fun r => (x r : ZMod M)

/-- `z` lies in the modular `L_∞` ball of radius `δ` around `y` in `(ZMod M) ^ d`. -/
@[expose] def inBallMod (M δ : ℕ) (y : Fin d → ℤ) (z : Fin d → ZMod M) : Prop :=
  ∀ r, ∃ t ∈ Finset.Icc (-(δ : ℤ)) δ, z r = ((y r + t : ℤ) : ZMod M)

instance (M δ : ℕ) (y : Fin d → ℤ) (z : Fin d → ZMod M) : Decidable (inBallMod M δ y z) :=
  inferInstanceAs
    (Decidable (∀ r, ∃ t ∈ Finset.Icc (-(δ : ℤ)) δ, z r = ((y r + t : ℤ) : ZMod M)))

/-- Every point within `L_∞` distance `δ` of `y` passes the modular ball check. -/
theorem inBallMod_of_distLinf_le {M δ : ℕ} {x y : Fin d → ℤ} (h : distLinf x y ≤ δ) :
    inBallMod M δ y (embedMod M x) := fun r => by
  have hr := distLinf_le_iff.mp h r
  exact ⟨x r - y r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [embedMod]⟩

/-- **No wraparound on the cell cover.** If `4δ < M` and the cell of `x` is in the cover of `y`,
the modular ball check is exact. -/
theorem distLinf_le_of_inBallMod {M δ : ℕ} (hM : 4 * δ < M) {x y : Fin d → ℤ}
    (hcell : gridCell δ x ∈ cellCoverLinf δ y) (hball : inBallMod M δ y (embedMod M x)) :
    distLinf x y ≤ δ := by
  have h3 := distLinf_le_three_mul_of_mem_cellCoverLinf hcell
  refine distLinf_le_iff.mpr fun r => ?_
  have h3r := distLinf_le_iff.mp h3 r
  obtain ⟨t, ht, heq⟩ := hball r
  rw [Finset.mem_Icc] at ht
  have hdvd : M ∣ ((y r + t) - x r).natAbs :=
    Int.ofNat_dvd_left.mp ((ZMod.intCast_eq_intCast_iff_dvd_sub (x r) (y r + t) M).mp heq)
  have hzero := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega

/-! ### 3. The protocol -/

section Protocol

variable {R : Type*} [CommRing R] {m : ℕ}

/-- One execution transcript: the receiver's OKVS store `P`, the ideal VOLE correlation `c`, the
full public random function `H₂`, and the sender's stage-1 shares `sS`. -/
@[ext] structure TwoStageExecution (G : Type*) (d m nX M : ℕ) where
  /-- The receiver's OKVS store `P`. -/
  storeP : Fin m → G
  /-- The ideal VOLE correlation `c`. -/
  vole : VOLECorrelation G m
  /-- The full public random function `H₂`. -/
  oracle : G → (Fin d → ZMod M) × G
  /-- The sender's stage-1 additive shares `sS`. -/
  shares : Fin nX → (Fin d → ZMod M) × G

/-- The semi-honest sender's complete view: its VOLE share `(Δ, w)`, the receiver's incoming
message `A = P - u`, the full public random function `H₂`, and its own stage-1 shares `sS` (in the
receiver-output-only model, the sender receives no stage-2 output). -/
@[ext] structure TwoStageSenderView (G : Type*) (d m nX M : ℕ) where
  /-- The sender's VOLE key `Δ`. -/
  delta : G
  /-- The sender's VOLE tags `w = u * Δ + v`. -/
  tagVec : Fin m → G
  /-- The receiver's masked store `A = P - u`. -/
  msgA : Fin m → G
  /-- The full public random function `H₂`. -/
  oracle : G → (Fin d → ZMod M) × G
  /-- The sender's own stage-1 additive shares `sS`. -/
  shares : Fin nX → (Fin d → ZMod M) × G

/-- Equivalence between `TwoStageSenderView` and the nested product of its five fields. -/
@[expose] def TwoStageSenderView.equiv (G : Type*) (d m nX M : ℕ) :
    TwoStageSenderView G d m nX M ≃
      (((G × (Fin m → G)) × (Fin m → G)) × (G → (Fin d → ZMod M) × G)) ×
        (Fin nX → (Fin d → ZMod M) × G) where
  toFun s := ((((s.delta, s.tagVec), s.msgA), s.oracle), s.shares)
  invFun
    | ((((delta, tagVec), msgA), oracle), shares) => ⟨delta, tagVec, msgA, oracle, shares⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {G : Type*} [Fintype G] [DecidableEq G] {d m nX M : ℕ} [NeZero M] :
    Fintype (TwoStageSenderView G d m nX M) :=
  Fintype.ofEquiv _ (TwoStageSenderView.equiv G d m nX M).symm

instance {G : Type*} [Nonempty G] {d m nX M : ℕ} :
    Nonempty (TwoStageSenderView G d m nX M) :=
  ⟨⟨Classical.arbitrary G, fun _ => Classical.arbitrary G, fun _ => Classical.arbitrary G,
    fun _ => (fun _ => 0, Classical.arbitrary G),
    fun _ => (fun _ => 0, Classical.arbitrary G)⟩⟩

/-- The semi-honest receiver's complete view: its OKVS store `P`, VOLE vectors `(u, v)`, outgoing
message `A = P - u`, the full public random function `H₂`, the sender's stage-1 table, and the
ideal stage-2 output bits. -/
@[ext] structure TwoStageReceiverView (G : Type*) (d m nX nY M : ℕ) where
  /-- The OKVS store `P`. -/
  storeP : Fin m → G
  /-- The VOLE vector `u`. -/
  voleU : Fin m → G
  /-- The VOLE vector `v`. -/
  voleV : Fin m → G
  /-- The outgoing message `A = P - u`. -/
  msgA : Fin m → G
  /-- The full public random function `H₂`. -/
  oracle : G → (Fin d → ZMod M) × G
  /-- The sender's stage-1 table, one entry per center. -/
  stage1Msg : Fin nX → (Fin d → ZMod M) × G
  /-- The ideal stage-2 output bit of each receiver point. -/
  stage2Out : Fin nY → Bool

instance {G : Type*} [Fintype G] [DecidableEq G] {d m nX nY M : ℕ} [NeZero M] :
    Fintype (TwoStageReceiverView G d m nX nY M) :=
  Fintype.ofEquiv ((Fin m → G) × (Fin m → G) × (Fin m → G) × (Fin m → G) ×
      (G → (Fin d → ZMod M) × G) × (Fin nX → (Fin d → ZMod M) × G) × (Fin nY → Bool))
    { toFun := fun (storeP, voleU, voleV, msgA, oracle, stage1Msg, stage2Out) =>
        ⟨storeP, voleU, voleV, msgA, oracle, stage1Msg, stage2Out⟩
      invFun := fun r => (r.storeP, r.voleU, r.voleV, r.msgA, r.oracle, r.stage1Msg, r.stage2Out)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The sender's stage-1 table: `(embedMod M (X a), 0) - sS a`, masked by `H₂` of its OPRF output
on the cell of `X a`. -/
@[expose] def twoStageStage1Msg (O : LinearOKVS (Fin d → ℤ) R m) (H : (Fin d → ℤ) → R) (δ M : ℕ)
    (X : Fin nX → Fin d → ℤ) (c : VOLECorrelation R m) (P : Fin m → R)
    (H₂ : R → (Fin d → ZMod M) × R) (sS : Fin nX → (Fin d → ZMod M) × R) :
    Fin nX → (Fin d → ZMod M) × R :=
  fun a => ((embedMod M (X a), 0) - sS a) + H₂ (senderOPRF O H c P (gridCell δ (X a)))

/-- The receiver's share for center `a` and query cell `q`: unmask with its own OPRF output. -/
@[expose] noncomputable def twoStageReceiverShare (O : LinearOKVS (Fin d → ℤ) R m) (δ M : ℕ)
    (Y : Fin nY → Fin d → ℤ) (c : VOLECorrelation R m) (H₂ : R → (Fin d → ZMod M) × R)
    (msg : Fin nX → (Fin d → ZMod M) × R) (a : Fin nX) (q : Fin (queryCells δ Y).card) :
    (Fin d → ZMod M) × R :=
  msg a - H₂ (receiverOPRF O c (spatialQueryKeys δ Y q))

/-- The receiver's output, computed by the ideal stage 2: the points `y` with some center `a` and
query cell `q` covering `y` whose shares sum to an authenticated point in the modular ball. -/
@[expose] noncomputable def twoStageOutput [DecidableEq R] (O : LinearOKVS (Fin d → ℤ) R m)
    (H : (Fin d → ℤ) → R)
    (δ M : ℕ) (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ) (c : VOLECorrelation R m)
    (P : Fin m → R) (H₂ : R → (Fin d → ZMod M) × R) (sS : Fin nX → (Fin d → ZMod M) × R) :
    Finset (Fin d → ℤ) :=
  (Finset.univ.image Y).filter fun y => ∃ a q, spatialQueryKeys δ Y q ∈ cellCoverLinf δ y ∧
    let s := sS a + twoStageReceiverShare O δ M Y c H₂ (twoStageStage1Msg O H δ M X c P H₂ sS) a q
    s.2 = 0 ∧ inBallMod M δ y s.1

/-- The shares of center `a` and cell `q` sum to `(embedMod M (X a), 0)` plus the difference of
`H₂` on the two OPRF outputs, whatever `sS` is. -/
theorem twoStage_share_add_eq (O : LinearOKVS (Fin d → ℤ) R m) (H : (Fin d → ℤ) → R) (δ M : ℕ)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ) (c : VOLECorrelation R m) (P : Fin m → R)
    (H₂ : R → (Fin d → ZMod M) × R) (sS : Fin nX → (Fin d → ZMod M) × R) (a : Fin nX)
    (q : Fin (queryCells δ Y).card) :
    sS a + twoStageReceiverShare O δ M Y c H₂ (twoStageStage1Msg O H δ M X c P H₂ sS) a q =
      (embedMod M (X a), 0) + (H₂ (senderOPRF O H c P (gridCell δ (X a))) -
        H₂ (receiverOPRF O c (spatialQueryKeys δ Y q))) := by
  simp only [twoStageReceiverShare, twoStageStage1Msg]
  abel

/-- The output does not depend on the sender's shares. -/
private theorem twoStageOutput_eq_zero [DecidableEq R] (O : LinearOKVS (Fin d → ℤ) R m)
    (H : (Fin d → ℤ) → R)
    (δ M : ℕ) (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ) (c : VOLECorrelation R m)
    (P : Fin m → R) (H₂ : R → (Fin d → ZMod M) × R) (sS : Fin nX → (Fin d → ZMod M) × R) :
    twoStageOutput O H δ M X Y c P H₂ sS = twoStageOutput O H δ M X Y c P H₂ 0 := by
  simp only [twoStageOutput, twoStage_share_add_eq]

/-- The receiver-view simulator: it sees `Y`, the number of centers `nX` and an output set, never
`X`; both the public random function `H₂` and the stage-1 table are uniform (non-programmable). -/
@[expose] noncomputable def twoStageSim [Fintype R] [DecidableEq R]
    (O : LinearOKVS (Fin d → ℤ) R m) (H : (Fin d → ℤ) → R)
    (δ M : ℕ) [NeZero M] (Y : Fin nY → Fin d → ℤ)
    (Rinv : Matrix (Fin m) (Fin (queryCells δ Y).card) R) (nX : ℕ) (out : Finset (Fin d → ℤ)) :
    PMF (TwoStageReceiverView R d m nX nY M) :=
  (encodeDist (O.rowMatrix (spatialQueryKeys δ Y)) Rinv (H ∘ spatialQueryKeys δ Y)).bind fun P =>
    (PMF.uniformOfFintype (Fin m → R)).bind fun u =>
      (PMF.uniformOfFintype (Fin m → R)).bind fun v =>
        (PMF.uniformOfFintype (R → (Fin d → ZMod M) × R)).bind fun H₂ =>
          (PMF.uniformOfFintype (Fin nX → (Fin d → ZMod M) × R)).map fun msg =>
            ⟨P, u, v, P - u, H₂, msg, fun b => decide (Y b ∈ out)⟩

variable {F : Type*} [Field F]

/-- One ideal-hybrid run: the receiver's store and the ideal VOLE correlation (`slackOPRFExecDist`
on its query cells), a uniform random function `H₂ : F → (Fin d → ZMod M) × F`, and the sender's
uniform stage-1 shares `sS`. -/
@[expose] noncomputable def twoStageIdealExecDist [Fintype F] [DecidableEq F]
    (O : LinearOKVS (Fin d → ℤ) F m)
    (H : (Fin d → ℤ) → F) (δ M : ℕ) [NeZero M] (Y : Fin nY → Fin d → ℤ)
    (Rinv : Matrix (Fin m) (Fin (queryCells δ Y).card) F) (nX : ℕ) :
    PMF (TwoStageExecution F d m nX M) :=
  (slackOPRFExecDist O H (spatialQueryKeys δ Y) Rinv).bind fun (P, c) =>
    (PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).bind fun H₂ =>
      (PMF.uniformOfFintype (Fin nX → (Fin d → ZMod M) × F)).map fun sS => ⟨P, c, H₂, sS⟩

/-- The semi-honest sender's complete view of an ideal-hybrid run. -/
@[expose] noncomputable def twoStageIdealSenderViewDist [Fintype F] [DecidableEq F]
    (O : LinearOKVS (Fin d → ℤ) F m)
    (H : (Fin d → ℤ) → F) (δ M : ℕ) [NeZero M] (Y : Fin nY → Fin d → ℤ)
    (Rinv : Matrix (Fin m) (Fin (queryCells δ Y).card) F) (nX : ℕ) :
    PMF (TwoStageSenderView F d m nX M) :=
  (twoStageIdealExecDist O H δ M Y Rinv nX).map fun e =>
    ⟨e.vole.delta, e.vole.w, voleReceiverMessage e.vole e.storeP, e.oracle, e.shares⟩

/-- The semi-honest receiver's complete view of an ideal-hybrid run. -/
@[expose] noncomputable def twoStageIdealReceiverViewDist [Fintype F] [DecidableEq F]
    (O : LinearOKVS (Fin d → ℤ) F m)
    (H : (Fin d → ℤ) → F) (δ M : ℕ) [NeZero M] (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ)
    (Rinv : Matrix (Fin m) (Fin (queryCells δ Y).card) F) :
    PMF (TwoStageReceiverView F d m nX nY M) :=
  (twoStageIdealExecDist O H δ M Y Rinv nX).map fun e =>
    ⟨e.storeP, e.vole.u, e.vole.v, voleReceiverMessage e.vole e.storeP, e.oracle,
      twoStageStage1Msg O H δ M X e.vole e.storeP e.oracle e.shares,
      fun b => decide (Y b ∈ twoStageOutput O H δ M X Y e.vole e.storeP e.oracle e.shares)⟩

end Protocol

/-! ### 4. Correctness and privacy -/

section Analysis

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
  {O : LinearOKVS (Fin d → ℤ) F m} {H : (Fin d → ℤ) → F}
  {δ M : ℕ} [NeZero M] {X : Fin nX → Fin d → ℤ} {Y : Fin nY → Fin d → ℤ}
  {R : Matrix (Fin m) (Fin (queryCells δ Y).card) F}

private theorem twoStageIdealExecDist_support (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    {e : TwoStageExecution F d m nX M}
    (he : e ∈ (twoStageIdealExecDist O H δ M Y R nX).support) :
    (∀ q, O.decode e.storeP (spatialQueryKeys δ Y q) = H (spatialQueryKeys δ Y q)) ∧
      e.vole.Valid := by
  supp_cases he [twoStageIdealExecDist, slackOPRFExecDist] with
    ⟨-, ⟨P, hP, c, hc, rfl⟩, H₂, sS, rfl⟩
  exact ⟨encodeDist_correct O _ hR _ _ hP, valid_of_mem_support_voleIdealDist hc⟩

/-- **No false negatives in the ideal-VOLE / ideal-stage-2 hybrid.** In every supported run, the
ideal stage-2 output contains the fuzzy intersection. -/
theorem twoStage_ideal_fuzzyInter_subset_output (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    {e : TwoStageExecution F d m nX M}
    (he : e ∈ (twoStageIdealExecDist O H δ M Y R nX).support) :
    fuzzyInter linfDist δ X (Finset.univ.image Y) ⊆
      twoStageOutput O H δ M X Y e.vole e.storeP e.oracle e.shares := by
  obtain ⟨hP, hvalid⟩ := twoStageIdealExecDist_support hR he
  intro y hy
  obtain ⟨hyY, a, ha⟩ := Finset.mem_filter.mp hy
  rw [linfDist_apply, distLinf_comm] at ha
  have hcell := mem_cellCoverLinf_of_distLinf_le ha
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hyY
  obtain ⟨q, hq⟩ := exists_spatialQueryKeys_eq_iff.mpr (mem_queryCells_iff.mpr ⟨b, hcell⟩)
  refine Finset.mem_filter.mpr ⟨hyY, a, q, hq ▸ hcell, ?_⟩
  simp only [twoStage_share_add_eq, ← hq, voleOPRF_eq_of_decode_eq O H hvalid (hP q), sub_self,
    add_zero]
  exact ⟨trivial, inBallMod_of_distLinf_le ha⟩

/-- The authentication components of a uniform random function differ by `0` at two distinct
points with probability `1 / |F|`. -/
private theorem uniform_auth_collision {u v : F} (huv : u ≠ v) :
    (PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).toOuterMeasure
      {H₂ | (H₂ u - H₂ v).2 = 0} = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  let φ : (F → (Fin d → ZMod M) × F) →+ F :=
    { toFun := fun H₂ => (H₂ u).2 - (H₂ v).2
      map_zero' := by simp
      map_add' := fun _ _ => by
        simp only [Pi.add_apply, Prod.snd_add]
        abel }
  have hsurj : Function.Surjective φ := fun t => ⟨Pi.single u (0, t), by simp [φ, huv.symm]⟩
  rw [show {H₂ : F → (Fin d → ZMod M) × F | (H₂ u - H₂ v).2 = 0} = φ ⁻¹' {0} from
      Set.ext fun _ => by simp [φ, sub_eq_zero], ← PMF.toOuterMeasure_map_apply,
    PMF.uniformOfFintype_map_addHom φ hsurj, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply]

/-- For keys with distinct rows, the authentication components of the two masks agree with
probability at most `2 / |F|`: an OPRF collision or a random-function collision. -/
private theorem twoStage_tag_collision_le {g k : Fin d → ℤ} (hrow : O.row g ≠ O.row k) :
    (twoStageIdealExecDist O H δ M Y R nX).toOuterMeasure
        {e | (e.oracle (senderOPRF O H e.vole e.storeP g) -
          e.oracle (receiverOPRF O e.vole k)).2 = 0} ≤
      2 * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  rw [twoStageIdealExecDist, two_mul]
  refine (PMF.toOuterMeasure_bind_failure_le _ _
    {pc | senderOPRF O H pc.2 pc.1 g ≠ receiverOPRF O pc.2 k} _ _ fun pc _ hpc => ?_).trans
    (add_le_add ?_ le_rfl)
  · have hmap : ((PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).bind fun H₂ =>
        (PMF.uniformOfFintype (Fin nX → (Fin d → ZMod M) × F)).map
          fun sS => TwoStageExecution.mk pc.1 pc.2 H₂ sS).map TwoStageExecution.oracle =
        PMF.uniformOfFintype (F → (Fin d → ZMod M) × F) := by
      have hc : ∀ a : F → (Fin d → ZMod M) × F,
          (PMF.uniformOfFintype (Fin nX → (Fin d → ZMod M) × F)).map (fun _ => a) = PMF.pure a :=
        fun a => PMF.map_const _ a
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, hc, PMF.bind_pure]
    rw [PMF.toOuterMeasure_congr_on_support _ (t := TwoStageExecution.oracle ⁻¹'
        {H₂ | (H₂ (senderOPRF O H pc.2 pc.1 g) - H₂ (receiverOPRF O pc.2 k)).2 = 0}) ?_,
      ← PMF.toOuterMeasure_map_apply, hmap, uniform_auth_collision hpc]
    intro e he
    supp_cases he with ⟨H₂, -, sS, -, rfl⟩
    rfl
  · rw [slackOPRFExecDist]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun P => ?_
    rw [PMF.toOuterMeasure_map_apply]
    exact ((voleIdealDist F m).toOuterMeasure.mono fun c hc => not_not.mp hc).trans
      (voleIdealDist_senderOPRF_eq_receiverOPRF_prob O H (Or.inr hrow)).le

/-- In a run whose output differs from the fuzzy intersection, some center and query cell with
different cells have masks whose authentication components agree. -/
private theorem twoStage_exists_tag_collision (hM : 4 * δ < M)
    (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    {e : TwoStageExecution F d m nX M}
    (he : e ∈ (twoStageIdealExecDist O H δ M Y R nX).support)
    (hne : twoStageOutput O H δ M X Y e.vole e.storeP e.oracle e.shares ≠
      fuzzyInter linfDist δ X (Finset.univ.image Y)) :
    ∃ p : Fin nX × Fin (queryCells δ Y).card, gridCell δ (X p.1) ≠ spatialQueryKeys δ Y p.2 ∧
      (e.oracle (senderOPRF O H e.vole e.storeP (gridCell δ (X p.1))) -
        e.oracle (receiverOPRF O e.vole (spatialQueryKeys δ Y p.2))).2 = 0 := by
  obtain ⟨y, hy, hyn⟩ := Finset.exists_of_ssubset
    ((twoStage_ideal_fuzzyInter_subset_output hR he).lt_of_ne (Ne.symm hne))
  obtain ⟨hyY, a, q, hqy, hhit⟩ := Finset.mem_filter.mp hy
  simp only [twoStage_share_add_eq] at hhit
  refine ⟨(a, q), fun hcell => hyn ?_, by simpa using hhit.1⟩
  obtain ⟨hP, hvalid⟩ := twoStageIdealExecDist_support hR he
  rw [hcell, voleOPRF_eq_of_decode_eq O H hvalid (hP q), sub_self, add_zero] at hhit
  refine Finset.mem_filter.mpr ⟨hyY, a, ?_⟩
  rw [linfDist_apply, distLinf_comm]
  exact distLinf_le_of_inBallMod hM (hcell ▸ hqy) hhit.2

/-- **Error bound in the ideal-VOLE / ideal-stage-2 hybrid.** If `4δ < M`, `R` is a right inverse,
and every pair of distinct center and query cells has distinct OKVS rows, then the ideal stage-2
output differs from the fuzzy intersection with probability at most `2 * nX * nY * 2 ^ d / |F|`. -/
theorem twoStage_ideal_output_ne_prob_le (hM : 4 * δ < M)
    (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    (hrow : ∀ a q, gridCell δ (X a) ≠ spatialQueryKeys δ Y q →
      O.row (gridCell δ (X a)) ≠ O.row (spatialQueryKeys δ Y q)) :
    ((twoStageIdealExecDist O H δ M Y R nX).toOuterMeasure
        {e | twoStageOutput O H δ M X Y e.vole e.storeP e.oracle e.shares ≠
          fuzzyInter linfDist δ X (Finset.univ.image Y)}).toReal ≤
      2 * nX * nY * 2 ^ d / Fintype.card F := by
  let μ := twoStageIdealExecDist O H δ M Y R nX
  let B : Fin nX × Fin (queryCells δ Y).card → Set (TwoStageExecution F d m nX M) := fun p =>
    {e | gridCell δ (X p.1) ≠ spatialQueryKeys δ Y p.2 ∧
      (e.oracle (senderOPRF O H e.vole e.storeP (gridCell δ (X p.1))) -
        e.oracle (receiverOPRF O e.vole (spatialQueryKeys δ Y p.2))).2 = 0}
  have hB : ∀ p ∈ Finset.univ, (μ.toOuterMeasure (B p)).toReal ≤ 2 / Fintype.card F := by
    intro p _
    by_cases hc : gridCell δ (X p.1) = spatialQueryKeys δ Y p.2
    · have hemp : B p = ∅ := Set.eq_empty_of_forall_notMem fun e he => he.1 hc
      rw [hemp, MeasureTheory.measure_empty, ENNReal.toReal_zero]
      positivity
    · have h := (μ.toOuterMeasure.mono fun e (he : e ∈ B p) => he.2).trans
        (twoStage_tag_collision_le (O := O) (H := H) (R := R) (nX := nX) (hrow p.1 p.2 hc))
      ennreal_to_real at h
      simpa [div_eq_mul_inv] using h
  have hcard : ((queryCells δ Y).card : ℝ) ≤ nY * 2 ^ d := by
    exact_mod_cast card_queryCells_le δ Y
  calc _ ≤ (μ.toOuterMeasure (⋃ p ∈ Finset.univ, B p)).toReal :=
        PMF.toOuterMeasure_toReal_mono_on_support μ fun e he hne => by
          obtain ⟨p, hp⟩ := twoStage_exists_tag_collision hM hR he hne
          exact Set.mem_biUnion (Finset.mem_univ p) hp
    _ ≤ (Finset.univ : Finset (Fin nX × Fin (queryCells δ Y).card)).card *
          (2 / Fintype.card F) :=
        PMF.toOuterMeasure_toReal_le_card_mul μ _ B (fun e he => by simpa using he) hB
    _ ≤ _ := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          mul_div_assoc', div_le_div_iff_of_pos_right (by exact_mod_cast Fintype.card_pos)]
        cast_nlinarith [Nat.cast_nonneg (α := ℝ) nX]

/-- **Semi-honest receiver privacy in the ideal-VOLE, receiver-output-only hybrid.** The sender's
complete view (VOLE share, incoming `A = P - u`, full `H₂`, and own stage-1 shares `sS`) is
exactly uniform, whatever `Y` is. -/
theorem twoStage_ideal_receiver_private (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F)
    (δ M : ℕ) [NeZero M] (Y : Fin nY → Fin d → ℤ)
    (R : Matrix (Fin m) (Fin (queryCells δ Y).card) F) (nX : ℕ) :
    twoStageIdealSenderViewDist O H δ M Y R nX =
      PMF.uniformOfFintype (TwoStageSenderView F d m nX M) := by
  have hproj : twoStageIdealSenderViewDist O H δ M Y R nX =
      ((((encodeDist (O.rowMatrix (spatialQueryKeys δ Y)) R (H ∘ spatialQueryKeys δ Y)).bind
          fun P => (voleIdealDist F m).map fun c =>
            (c.receiverView, voleReceiverMessage c P)).bind fun v =>
        (PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).map fun H₂ => (v, H₂)).bind fun vH =>
        (PMF.uniformOfFintype (Fin nX → (Fin d → ZMod M) × F)).map fun sS => (vH, sS)).map
        (TwoStageSenderView.equiv F d m nX M).symm := by
    simp only [twoStageIdealSenderViewDist, twoStageIdealExecDist, slackOPRFExecDist,
      TwoStageSenderView.equiv, pmf_norm, PMF.map, Function.comp_def, VOLECorrelation.receiverView]
    rfl
  rw [hproj, volePSI_ideal_receiver_private, PMF.uniformOfFintype_prod,
    PMF.uniformOfFintype_prod]
  relabel_uniform (TwoStageSenderView.equiv F d m nX M).symm

/-- **Semi-honest sender privacy in the ideal-VOLE / ideal-stage-2 hybrid.** In the ideal-VOLE,
non-programmable full random-function (`H₂`) and ideal stage-2 hybrid, under the hypotheses of
`twoStage_ideal_output_ne_prob_le`, the receiver's complete view is within
`2 * nX * nY * 2 ^ d / |F|` of `twoStageSim` given only `Y`, `nX` and the fuzzy intersection. -/
theorem twoStage_ideal_sender_sim_le (hM : 4 * δ < M)
    (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    (hrow : ∀ a q, gridCell δ (X a) ≠ spatialQueryKeys δ Y q →
      O.row (gridCell δ (X a)) ≠ O.row (spatialQueryKeys δ Y q)) :
    dist (twoStageIdealReceiverViewDist O H δ M X Y R)
        (twoStageSim O H δ M Y R nX (fuzzyInter linfDist δ X (Finset.univ.image Y))) ≤
      2 * nX * nY * 2 ^ d / Fintype.card F := by
  let μ := twoStageIdealExecDist O H δ M Y R nX
  let mkView (e : TwoStageExecution F d m nX M) (out : Fin nY → Bool) :
      TwoStageReceiverView F d m nX nY M :=
    ⟨e.storeP, e.vole.u, e.vole.v, voleReceiverMessage e.vole e.storeP, e.oracle, e.shares, out⟩
  let realOut (e : TwoStageExecution F d m nX M) : Fin nY → Bool :=
    fun b => decide (Y b ∈ twoStageOutput O H δ M X Y e.vole e.storeP e.oracle 0)
  let idealOut : Fin nY → Bool :=
    fun b => decide (Y b ∈ fuzzyInter linfDist δ X (Finset.univ.image Y))
  have hreal : twoStageIdealReceiverViewDist O H δ M X Y R =
      μ.map fun e => mkView e (realOut e) := by
    simp only [twoStageIdealReceiverViewDist, μ, twoStageIdealExecDist, pmf_norm]
    refine congrArg _ (funext fun pc => congrArg _ (funext fun H₂ => ?_))
    let e := Equiv.subLeft fun a : Fin nX => (embedMod M (X a), (0 : F)) +
      H₂ (senderOPRF O H pc.2 pc.1 (gridCell δ (X a)))
    relabel_uniform e with sS
    have hmsg : twoStageStage1Msg O H δ M X pc.2 pc.1 H₂ sS = e sS := by
      funext a
      simp only [twoStageStage1Msg, e, Equiv.subLeft_apply, Pi.sub_apply]
      abel
    simp only [mkView, realOut, twoStageOutput_eq_zero O H δ M X Y pc.2 pc.1 H₂ sS, hmsg]
  have hsim : twoStageSim O H δ M Y R nX (fuzzyInter linfDist δ X (Finset.univ.image Y)) =
      μ.map fun e => mkView e idealOut := by
    simp only [twoStageSim, μ, twoStageIdealExecDist, slackOPRFExecDist, voleIdealDist, pmf_norm,
      voleReceiverMessage, voleCommitWitness, mkView, idealOut, voleSample_u,
      voleSample_v, PMF.bind_const]
  have hprob : (μ.toOuterMeasure {e | realOut e ≠ idealOut}).toReal ≤
      (μ.toOuterMeasure {e | twoStageOutput O H δ M X Y e.vole e.storeP e.oracle e.shares ≠
        fuzzyInter linfDist δ X (Finset.univ.image Y)}).toReal := by
    refine PMF.toOuterMeasure_toReal_mono_on_support μ fun e _ he heq => he (funext fun b => ?_)
    simp only [realOut, idealOut, ← twoStageOutput_eq_zero O H δ M X Y e.vole e.storeP e.oracle
      e.shares, heq]
  rw [hreal, hsim]
  refine (PMF.dist_map_map_le μ _ _).trans ((PMF.toOuterMeasure_toReal_mono_on_support μ
    fun e _ (he : mkView e (realOut e) ≠ mkView e idealOut) (hout : realOut e = idealOut) =>
      he (by rw [hout])).trans (hprob.trans ?_))
  exact twoStage_ideal_output_ne_prob_le hM hR hrow

end Analysis

/-- A concrete instance over `ZMod 17` in dimension `1` with `δ = 1`, `M = 5`, and a rate-1
polynomial OKVS (`m = 2`): center `0` and receiver point `3` share a cell cover at distance
`3 > δ` (`3 ∈ cellInter \ fuzzyInter`), center `6` has an unqueried cell `2 ∉ queryCells`
(exercising `hrow` non-vacuously), and both `twoStage_ideal_output_ne_prob_le` and
`twoStage_ideal_sender_sim_le` evaluate to `8 / 17 < 1`. -/
private example :
    letI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let X : Fin 2 → Fin 1 → ℤ := ![fun _ => 0, fun _ => 6]
    let Y : Fin 1 → Fin 1 → ℤ := fun _ _ => 3
    let O : LinearOKVS (Fin 1 → ℤ) (ZMod 17) 2 :=
      ⟨fun z => (vandermondeOKVS (ZMod 17) 2).row (z 0)⟩
    Y 0 ∈ cellInter 1 X Y ∧ Y 0 ∉ fuzzyInter linfDist 1 X (Finset.univ.image Y) ∧
      gridCell 1 (X 1) ∉ Set.range (spatialQueryKeys 1 Y) ∧
      ∃ R : Matrix (Fin 2) (Fin (queryCells 1 Y).card) (ZMod 17),
        ((twoStageIdealExecDist O (fun z => (z 0 : ZMod 17)) 1 5 Y R 2).toOuterMeasure
          {e | twoStageOutput O (fun z => (z 0 : ZMod 17)) 1 5 X Y e.vole e.storeP e.oracle
            e.shares ≠ fuzzyInter linfDist 1 X (Finset.univ.image Y)}).toReal ≤ 8 / 17 ∧
        dist (twoStageIdealReceiverViewDist O (fun z => (z 0 : ZMod 17)) 1 5 X Y R)
          (twoStageSim O (fun z => (z 0 : ZMod 17)) 1 5 Y R 2
            (fuzzyInter linfDist 1 X (Finset.univ.image Y))) ≤ 8 / 17 := by
  let : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  intro X Y O
  have hcell : Y 0 ∈ cellInter 1 X Y :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Y (Finset.mem_univ 0), 0,
      mem_cellCoverLinf_iff.mpr fun _ => Or.inl (by simp [gridCell, X, Y])⟩
  have hnot : Y 0 ∉ fuzzyInter linfDist 1 X (Finset.univ.image Y) := by
    intro hmem
    obtain ⟨-, a, ha⟩ := Finset.mem_filter.mp hmem
    have h0 := distLinf_le_iff.mp ha 0
    fin_cases a <;> simp [X, Y] at h0
  have hkey : ∀ q, spatialQueryKeys 1 Y q 0 = 0 ∨ spatialQueryKeys 1 Y q 0 = 1 := fun q => by
    obtain ⟨b, hb⟩ := mem_queryCells_iff.mp (exists_spatialQueryKeys_eq_iff.mp ⟨q, rfl⟩)
    rcases mem_cellCoverLinf_iff.mp hb 0 with h | h
    · exact Or.inl (h.trans (by decide))
    · exact Or.inr (h.trans (by decide))
  have hunq : gridCell 1 (X 1) ∉ Set.range (spatialQueryKeys 1 Y) := by
    rintro ⟨q, hq⟩
    have h0 := congrFun hq 0
    rcases hkey q with h | h <;> simp [h, gridCell, X] at h0
  have hinj : Function.Injective fun q => ((spatialQueryKeys 1 Y q 0 : ℤ) : ZMod 17) := by
    intro i j hij
    refine spatialQueryKeys_injective 1 Y (funext fun r => ?_)
    rw [Subsingleton.elim r 0]
    rcases hkey i with hi | hi <;> rcases hkey j with hj | hj <;> simp only [hi, hj] at hij ⊢
    all_goals exact absurd hij (by decide)
  obtain ⟨R, hR⟩ := vandermondeOKVS_exists_rightInv (m := 2) hinj
    ((card_queryCells_le 1 Y).trans (by norm_num))
  have hmat : O.rowMatrix (spatialQueryKeys 1 Y) =
      (vandermondeOKVS (ZMod 17) 2).rowMatrix fun q =>
        ((spatialQueryKeys 1 Y q 0 : ℤ) : ZMod 17) := rfl
  rw [← hmat] at hR
  have hrow : ∀ a q, gridCell 1 (X a) ≠ spatialQueryKeys 1 Y q →
      O.row (gridCell 1 (X a)) ≠ O.row (spatialQueryKeys 1 Y q) := fun a q hne heq => by
    have h1 := congrFun heq 1
    simp only [O, vandermondeOKVS, Fin.val_one, pow_one] at h1
    apply hne
    funext r
    rw [Subsingleton.elim r 0]
    fin_cases a <;> rcases hkey q with hq | hq <;> simp only [gridCell, X, hq] at h1 ⊢
    · decide
    all_goals exact absurd h1 (by decide)
  have hval : (2 * (2 : ℕ) * (1 : ℕ) * 2 ^ 1 / (Fintype.card (ZMod 17) : ℝ)) = 8 / 17 := by
    rw [ZMod.card]
    norm_num
  exact ⟨hcell, hnot, hunq, R,
    (twoStage_ideal_output_ne_prob_le (by norm_num) hR hrow).trans_eq hval,
    (twoStage_ideal_sender_sim_le (by norm_num) hR hrow).trans_eq hval⟩

end Cslib.Crypto.Protocols.StructureAwarePSI
