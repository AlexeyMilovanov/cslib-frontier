/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.StructureAwarePSI.SpatialHashing
public import CslibFrontier.Crypto.Protocols.VOLE.PSI
public import CslibFrontier.Languages.Probabilistic.Sharing
public import CslibFrontier.Probability.Product

import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Fuzzy PSI from VOLE: construction, conditional `L_∞` correctness and sender privacy

Fuzzy private set intersection matches points of `ℤ^d` that are close rather than equal. Van
Baarsen and Pu [vanBaarsenPu2025] build fuzzy matching from a VOLE-based OPRF
[RindalSchoppmann2021]: the sender's points are hashed into grid cells of width `2 * δ + 1`
(`Cslib.Crypto.Protocols.StructureAwarePSI.gridCell`), every coordinate gets its own linear OKVS
and VOLE correlation, and the receiver turns the `2 * δ + 1` OPRF keys of each coordinate window
into an OKVS of additive shares of a per-query target. This module formalizes such a
construction over any finite commutative ring `R` in the ideal-VOLE hybrid
(`Cslib.Crypto.Protocols.VOLE.voleIdealDist`).

For a receiver query `(y, g, target)` (query point `y`, grid cell `g`, target value `target`):

1. For each coordinate `j`, the sender encodes `H` on its cell-tagged keys
   `cellKey δ x j = ⟨gridCell δ x, x j⟩` into a store `P_j`, and sends `A_j = P_j - u_j` for an
   ideal VOLE correlation `c_j` (the sender holds `(u_j, v_j)`, the receiver `(Δ_j, w_j)`).
2. The receiver samples additive shares `s` of `target` and, for each `j`, encodes the constant
   `s_j` at its `2 * δ + 1` OPRF keys `senderOPRF ⟨g, y_j - δ + i⟩` into a store `Q_j`.
3. The sender evaluates `∑ j, decode Q_j (receiverOPRF (cellKey δ x j))` (`senderEval`).

Cell tags make the first-layer keys of distinct sender points distinct whenever the sender's set
is `2δ`-separated (`gridCell_injective_of_separated`). Conditioned on full-rank first- and
second-layer OKVS encodings (`hP`, `hQ`), the sender's evaluation equals `target` whenever `x`
lies in cell `g` and within `L_∞` distance `δ` of `y` (`senderEval_eq_of_mem_support`), so
`matchOutput` has no false negatives on such executions (`cellMatches_subset_matchOutput`). Under
the semi-honest sender-output model, the receiver's incoming Round-1 view `receiverRound1View` is
exactly uniform (`fuzzyVOLE_ideal_sender_private`). These are original analyses of a construction
after [vanBaarsenPu2025], not statements of the paper's theorems; in particular the cell-tagged
keys and the per-query cell `g` are this formalization's choices.

## Scope

Tracked under `#14000`:

* **Ideal-VOLE hybrid:** `execDist` draws correlations from `voleIdealDist` rather than a
  concrete VOLE realization.
* **Execution-dependent second-layer rank (`hQ`):** `senderEval_eq_of_mem_support` and
  `cellMatches_subset_matchOutput` condition on the second-layer right-inverse hypothesis `hQ` for
  the randomly sampled `(e.vole, e.storeP)`. Because `voleSample 0 0 0` lies in the support of
  `voleIdealDist` and collapses all `2 * δ + 1` receiver OPRF keys whenever `δ ≥ 1`, `hQ` fails on
  a nonempty subset of executions (where `rightInvOrZero` falls back to `0`); bounding its failure
  probability over `execDist` is not proved in this module.
* **Semi-honest sender-output model:** `fuzzyVOLE_ideal_sender_private` models a semi-honest
  receiver in a sender-output protocol (`targets` known to the sender, no Round-3 output or
  message returned to the receiver, and Round-2 local coins `(shares, storeQ)` omitted from
  `receiverRound1View`).
* **Caller-supplied cells and deferred properties:** queries take explicit target cells `G` rather
  than expanding each point automatically via `cellCoverLinf`; out-of-ball uniformity,
  false-positive bounds, receiver-side view analysis, and general `L_p` distance sharing live in
  follow-up modules.

## Main definitions

* `Cslib.Crypto.Protocols.FuzzyVOLEPSI.CellKey`, `cellKey`, `senderCellKeys`, `coordWindow`:
  first-layer keys and the receiver's coordinate windows.
* `senderOPRFKey`, `receiverOPRFKeys`: the two parties' VOLE-OPRF keys.
* `FuzzyVOLEExec`, `round1Dist`, `queryDist`, `execDist`: the execution record and its
  distribution.
* `senderEval`, `matchOutput`, `cellMatches`, `receiverRound1View`: outputs and views.

## Main results

* `senderEval_eq_of_mem_support`, `cellMatches_subset_matchOutput`: conditional `L_∞` correctness
  and no false negatives on supported executions whose first- and second-layer row matrices admit
  right inverses (`hP`, `hQ`).
* `fuzzyVOLE_ideal_sender_private`: in the ideal-VOLE hybrid (semi-honest sender-output model),
  the receiver's incoming Round-1 view is exactly uniform.

## References

* [A. van Baarsen, S. Pu, *Fuzzy Private Set Intersection from VOLE*][vanBaarsenPu2025]
* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021]
-/

public section

open Matrix Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE Cslib.Crypto.Protocols.VOLE.PSI
  Cslib.Crypto.Protocols.StructureAwarePSI Cslib.Probability

namespace Cslib.Crypto.Protocols.FuzzyVOLEPSI

/-! ### 1. Keys and windows -/

section Keys

variable {d nX : ℕ}

/-- A first-layer OKVS key: a spatial-hashing grid cell paired with one coordinate value. -/
@[ext]
structure CellKey (d : ℕ) where
  /-- The spatial-hashing grid cell. -/
  cell : Fin d → ℤ
  /-- The coordinate value in a fixed dimension. -/
  coord : ℤ
  deriving DecidableEq

/-- The cell-tagged key `⟨gridCell δ x, x j⟩` of the point `x` in coordinate `j`. -/
@[expose] def cellKey (δ : ℕ) (x : Fin d → ℤ) (j : Fin d) : CellKey d := ⟨gridCell δ x, x j⟩

/-- The cell-tagged keys of all sender points in coordinate `j`. -/
@[expose] def senderCellKeys (δ : ℕ) (X : Fin nX → Fin d → ℤ) (j : Fin d) : Fin nX → CellKey d :=
  fun a ↦ cellKey δ (X a) j

/-- The `2 * δ + 1` integers `c - δ, …, c + δ`. -/
@[expose] def coordWindow (δ : ℕ) (c : ℤ) : Fin (2 * δ + 1) → ℤ := fun i ↦ c - δ + i

/-- The window `coordWindow δ c` enumerates exactly the integers within distance `δ` of `c`. -/
theorem exists_coordWindow_eq_iff (δ : ℕ) (c t : ℤ) :
    (∃ i, coordWindow δ c i = t) ↔ (t - c).natAbs ≤ δ := by
  constructor
  · rintro ⟨i, rfl⟩
    have hi := i.isLt
    simp only [coordWindow]
    omega
  · intro h
    refine ⟨⟨(t - c + δ).toNat, by omega⟩, ?_⟩
    simp only [coordWindow]
    omega

end Keys

/-! ### 2. The protocol -/

section Protocol

variable {R : Type} [CommRing R] {d mP mQ nX nY : ℕ}

/-- The sender's VOLE-OPRF key at point `x` in coordinate `j`. The sender holds `(u_j, v_j)` and
encodes the store, so it plays the role of `Cslib.Crypto.Protocols.VOLE.PSI.receiverOPRF`. -/
@[expose] def senderOPRFKey (O_P : LinearOKVS (CellKey d) R mP) (δ : ℕ) (c : VOLECorrelation R mP)
    (x : Fin d → ℤ) (j : Fin d) : R :=
  receiverOPRF O_P c (cellKey δ x j)

/-- The receiver's `2 * δ + 1` VOLE-OPRF keys at cell `g` around the coordinate value `t`. The
receiver holds `(Δ_j, w_j)` and the masked store, so it plays the role of
`Cslib.Crypto.Protocols.VOLE.PSI.senderOPRF`. -/
@[expose] def receiverOPRFKeys (O_P : LinearOKVS (CellKey d) R mP) (H : CellKey d → R) (δ : ℕ)
    (c : VOLECorrelation R mP) (P : Fin mP → R) (g : Fin d → ℤ) (t : ℤ) : Fin (2 * δ + 1) → R :=
  fun i ↦ senderOPRF O_P H c P ⟨g, coordWindow δ t i⟩

/-- An execution of the protocol on `nY` receiver queries. -/
structure FuzzyVOLEExec (R : Type) (d mP mQ nY : ℕ) where
  /-- The sender's first-layer store `P_j` of each coordinate. -/
  storeP : Fin d → Fin mP → R
  /-- The ideal VOLE correlation `c_j` of each coordinate. -/
  vole : Fin d → VOLECorrelation R mP
  /-- The receiver's additive shares `s_{k, j}` of the target of query `k`. -/
  shares : Fin nY → Fin d → R
  /-- The receiver's second-layer store `Q_{k, j}` of query `k` and coordinate `j`. -/
  storeQ : Fin nY → Fin d → Fin mQ → R

variable [Fintype R]

/-- Round 1: in every coordinate `j` the sender encodes `H` on its cell-tagged keys, and the ideal
VOLE functionality draws an independent correlation. -/
@[expose] noncomputable def round1Dist (O_P : LinearOKVS (CellKey d) R mP) (H : CellKey d → R)
    (δ : ℕ) (X : Fin nX → Fin d → ℤ) :
    PMF ((Fin d → Fin mP → R) × (Fin d → VOLECorrelation R mP)) :=
  (PMF.pi fun j ↦
    let M := O_P.rowMatrix (senderCellKeys δ X j)
    encodeDist M (rightInvOrZero M) (H ∘ senderCellKeys δ X j)).bind fun P ↦
    (PMF.pi fun _ ↦ voleIdealDist R mP).map (P, ·)

/-- Round 2 for one receiver query `(y, g, target)`: the receiver samples additive shares `s` of
`target` and, in every coordinate `j`, encodes `s_j` at its OPRF keys `receiverOPRFKeys`. -/
@[expose] noncomputable def queryDist (O_P : LinearOKVS (CellKey d) R mP) (H : CellKey d → R)
    (O_Q : LinearOKVS R R mQ) (δ : ℕ) (y g : Fin d → ℤ) (target : R) (P : Fin d → Fin mP → R)
    (c : Fin d → VOLECorrelation R mP) : PMF ((Fin d → R) × (Fin d → Fin mQ → R)) :=
  (ProbComp.eval (ProbComp.sampleAdditiveShares d target)).bind fun s ↦
    (PMF.pi fun j ↦
      let M := O_Q.rowMatrix (receiverOPRFKeys O_P H δ (c j) (P j) g (y j))
      encodeDist M (rightInvOrZero M) fun _ ↦ s j).map (s, ·)

/-- The execution distribution in the ideal-VOLE hybrid: round 1, then round 2 independently for
every receiver query `(Y k, G k, targets k)`. -/
@[expose] noncomputable def execDist (O_P : LinearOKVS (CellKey d) R mP) (H : CellKey d → R)
    (O_Q : LinearOKVS R R mQ) (δ : ℕ) (X : Fin nX → Fin d → ℤ) (Y G : Fin nY → Fin d → ℤ)
    (targets : Fin nY → R) : PMF (FuzzyVOLEExec R d mP mQ nY) :=
  (round1Dist O_P H δ X).bind fun pc ↦
    (PMF.pi fun k ↦ queryDist O_P H O_Q δ (Y k) (G k) (targets k) pc.1 pc.2).map fun sq ↦
      ⟨pc.1, pc.2, fun k ↦ (sq k).1, fun k ↦ (sq k).2⟩

/-- The sender's evaluation of query `k` at its point `x`:
`∑ j, decode Q_{k, j} (senderOPRFKey x j)`. -/
@[expose] def senderEval (O_P : LinearOKVS (CellKey d) R mP) (O_Q : LinearOKVS R R mQ) (δ : ℕ)
    (e : FuzzyVOLEExec R d mP mQ nY) (x : Fin d → ℤ) (k : Fin nY) : R :=
  ∑ j, O_Q.decode (e.storeQ k j) (senderOPRFKey O_P δ (e.vole j) x j)

/-- The matched pairs: sender point `a` and query `k` whose evaluation equals the target. -/
@[expose] def matchOutput [DecidableEq R] (O_P : LinearOKVS (CellKey d) R mP)
    (O_Q : LinearOKVS R R mQ) (δ : ℕ) (e : FuzzyVOLEExec R d mP mQ nY) (X : Fin nX → Fin d → ℤ)
    (targets : Fin nY → R) : Finset (Fin nX × Fin nY) :=
  Finset.univ.filter fun p ↦ senderEval O_P O_Q δ e (X p.1) p.2 = targets p.2

/-- The true cell-aligned `L_∞` matches: `X a` lies in cell `G k` within distance `δ` of `Y k`. -/
@[expose] def cellMatches (δ : ℕ) (X : Fin nX → Fin d → ℤ) (Y G : Fin nY → Fin d → ℤ) :
    Finset (Fin nX × Fin nY) :=
  Finset.univ.filter fun p ↦ gridCell δ (X p.1) = G p.2 ∧ distLinf (X p.1) (Y p.2) ≤ δ

/-- The semi-honest receiver's incoming Round-1 view (under the sender-output model, omitting its
Round-2 local randomness `(shares, storeQ)` and with no Round-3 output returned to the receiver):
its VOLE share `(Δ_j, w_j)` and the masked store `A_j = P_j - u_j` of every coordinate. -/
@[expose] def receiverRound1View (e : FuzzyVOLEExec R d mP mQ nY) :
    Fin d → (R × (Fin mP → R)) × (Fin mP → R) :=
  fun j ↦ ((e.vole j).receiverView, voleReceiverMessage (e.vole j) (e.storeP j))

end Protocol

/-! ### 3. Conditional correctness and semi-honest sender privacy -/

section Properties

variable {R : Type} [CommRing R] [Fintype R] {d mP mQ nX nY : ℕ}
  {O_P : LinearOKVS (CellKey d) R mP} {H : CellKey d → R} {O_Q : LinearOKVS R R mQ} {δ : ℕ}
  {X : Fin nX → Fin d → ℤ} {Y G : Fin nY → Fin d → ℤ} {targets : Fin nY → R}

/-- The invariants of every supported execution. -/
private theorem invariants_of_mem_support [NeZero d] {e : FuzzyVOLEExec R d mP mQ nY}
    (he : e ∈ (execDist O_P H O_Q δ X Y G targets).support) :
    (∀ j, e.storeP j ∈ (encodeDist (O_P.rowMatrix (senderCellKeys δ X j))
        (rightInvOrZero (O_P.rowMatrix (senderCellKeys δ X j)))
        (H ∘ senderCellKeys δ X j)).support) ∧
    (∀ j, (e.vole j).Valid) ∧ (∀ k, ∑ j, e.shares k j = targets k) ∧
    ∀ k j, e.storeQ k j ∈ (encodeDist
        (O_Q.rowMatrix (receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G k) (Y k j)))
        (rightInvOrZero
          (O_Q.rowMatrix (receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G k) (Y k j))))
        fun _ ↦ e.shares k j).support := by
  supp_cases he [execDist, round1Dist, queryDist, PMF.mem_support_pi_iff] with
    ⟨_, ⟨P, hP', c, hc', rfl⟩, sq, hsq, rfl⟩
  refine ⟨hP', fun j ↦ valid_of_mem_support_voleIdealDist (hc' j), fun k ↦ ?_, fun k j ↦ ?_⟩
  · obtain ⟨s, hs, Q, -, hsqk⟩ := hsq k
    dsimp only
    rw [← hsqk]
    exact ProbComp.sum_sampleAdditiveShares _ hs
  · obtain ⟨s, -, Q, hQ, hsqk⟩ := hsq k
    dsimp only
    rw [← hsqk]
    exact hQ j

/-- **Conditional `L_∞` correctness.** Conditioned on a supported execution in which both OKVS
layers admit right inverses (`hP` for the sender's first-layer keys and the execution-dependent
`hQ` for the receiver's sampled OPRF keys), a sender point `X a` in cell `G k` within `L_∞`
distance `δ` of `Y k` evaluates query `k` to `targets k`. For the polynomial OKVS over a field,
`hQ` holds whenever the receiver's `2 * δ + 1` OPRF keys are distinct
(`vandermondeOKVS_exists_rightInv`); bounding the probability that `hQ` fails over `execDist` is
deferred under `#14000`. -/
theorem senderEval_eq_of_mem_support [NeZero d] {e : FuzzyVOLEExec R d mP mQ nY}
    (he : e ∈ (execDist O_P H O_Q δ X Y G targets).support) {a : Fin nX} {k : Fin nY}
    (hcell : gridCell δ (X a) = G k) (hball : distLinf (X a) (Y k) ≤ δ)
    (hP : ∀ j, ∃ M : Matrix (Fin mP) (Fin nX) R, O_P.rowMatrix (senderCellKeys δ X j) * M = 1)
    (hQ : ∀ j, ∃ M : Matrix (Fin mQ) (Fin (2 * δ + 1)) R,
      O_Q.rowMatrix (receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G k) (Y k j)) * M = 1) :
    senderEval O_P O_Q δ e (X a) k = targets k := by
  obtain ⟨hPs, hV, hS, hQs⟩ := invariants_of_mem_support he
  have hcoord (j : Fin d) :
      O_Q.decode (e.storeQ k j) (senderOPRFKey O_P δ (e.vole j) (X a) j) = e.shares k j := by
    obtain ⟨i, hi⟩ := (exists_coordWindow_eq_iff δ (Y k j) (X a j)).2 (distLinf_le_iff.1 hball j)
    have hdec : O_P.decode (e.storeP j) (cellKey δ (X a) j) = H (cellKey δ (X a) j) :=
      encodeDist_correct O_P _ (mul_rightInvOrZero (hP j)) _ _ (hPs j) a
    have hoprf : receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G k) (Y k j) i =
        senderOPRFKey O_P δ (e.vole j) (X a) j := by
      simp only [receiverOPRFKeys, senderOPRFKey, cellKey, hi, ← hcell]
      exact voleOPRF_eq_of_decode_eq O_P H (hV j) hdec
    rw [← hoprf]
    exact encodeDist_correct O_Q _ (mul_rightInvOrZero (hQ j)) _ _ (hQs k j) i
  rw [senderEval, Finset.sum_congr rfl fun j _ ↦ hcoord j, hS k]

/-- **Conditional no false negatives.** Conditioned on a supported execution in which both OKVS
layers admit right inverses (`hP` and the execution-dependent `hQ`), `matchOutput` contains every
true cell-aligned `L_∞` match. -/
theorem cellMatches_subset_matchOutput [DecidableEq R] [NeZero d] {e : FuzzyVOLEExec R d mP mQ nY}
    (he : e ∈ (execDist O_P H O_Q δ X Y G targets).support)
    (hP : ∀ j, ∃ M : Matrix (Fin mP) (Fin nX) R, O_P.rowMatrix (senderCellKeys δ X j) * M = 1)
    (hQ : ∀ k j, ∃ M : Matrix (Fin mQ) (Fin (2 * δ + 1)) R,
      O_Q.rowMatrix (receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G k) (Y k j)) * M = 1) :
    cellMatches δ X Y G ⊆ matchOutput O_P O_Q δ e X targets := by
  intro p hp
  simp only [cellMatches, matchOutput, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact senderEval_eq_of_mem_support he hp.1 hp.2 hP (hQ p.2)

/-- Projecting an execution to its round-1 state recovers `round1Dist`. -/
private theorem execDist_map_round1 :
    (execDist O_P H O_Q δ X Y G targets).map (fun e ↦ (e.storeP, e.vole)) =
      round1Dist O_P H δ X := by
  rw [execDist, PMF.map_bind]
  have hconst (pc : (Fin d → Fin mP → R) × (Fin d → VOLECorrelation R mP)) :
      ((PMF.pi fun k ↦ queryDist O_P H O_Q δ (Y k) (G k) (targets k) pc.1 pc.2).map
        fun sq ↦ (⟨pc.1, pc.2, fun k ↦ (sq k).1, fun k ↦ (sq k).2⟩ :
          FuzzyVOLEExec R d mP mQ nY)).map (fun e ↦ (e.storeP, e.vole)) = PMF.pure pc := by
    rw [PMF.map_comp]
    exact PMF.map_const _ pc
  simp only [hconst, PMF.bind_pure]

/-- **Exact semi-honest sender privacy in the ideal-VOLE hybrid (sender-output model).** The
receiver's incoming Round-1 view `((Δ_j, w_j), P_j - u_j)_j` is exactly uniform and hence
independent of the sender's points `X`. The receiver's Round-2 coins `(shares, storeQ)` are
sampled locally from its own inputs, and no Round-3 output is returned to the receiver. -/
theorem fuzzyVOLE_ideal_sender_private (O_P : LinearOKVS (CellKey d) R mP) (H : CellKey d → R)
    (O_Q : LinearOKVS R R mQ) (δ : ℕ) (X : Fin nX → Fin d → ℤ) (Y G : Fin nY → Fin d → ℤ)
    (targets : Fin nY → R) :
    (execDist O_P H O_Q δ X Y G targets).map receiverRound1View =
      PMF.uniformOfFintype (Fin d → (R × (Fin mP → R)) × (Fin mP → R)) := by
  have hcomp : receiverRound1View = (fun (pc : (Fin d → Fin mP → R) ×
      (Fin d → VOLECorrelation R mP)) j ↦
        ((pc.2 j).receiverView, voleReceiverMessage (pc.2 j) (pc.1 j))) ∘
      fun e : FuzzyVOLEExec R d mP mQ nY ↦ (e.storeP, e.vole) := rfl
  rw [hcomp, ← PMF.map_comp, execDist_map_round1, round1Dist, PMF.map_bind]
  have hinner (P : Fin d → Fin mP → R) :
      ((PMF.pi fun _ ↦ voleIdealDist R mP).map (P, ·)).map (fun pc j ↦
        ((pc.2 j).receiverView, voleReceiverMessage (pc.2 j) (pc.1 j))) =
      PMF.uniformOfFintype (Fin d → (R × (Fin mP → R)) × (Fin mP → R)) := by
    rw [PMF.map_comp]
    refine (PMF.pi_map (fun _ ↦ voleIdealDist R mP)
      fun j c ↦ (c.receiverView, voleReceiverMessage c (P j))).symm.trans ?_
    simp_rw [voleIdealDist_map_psiSenderView]
    exact PMF.pi_uniformOfFintype
  simp only [hinner, PMF.bind_const]

end Properties

/-! ### 4. A concrete instance -/

section Witness

local instance : Fact (Nat.Prime 29) := ⟨by norm_num⟩

/-- A key hash into `ZMod 29` separating all keys of the instance below. -/
private def witnessHash (p : CellKey 2) : ZMod 29 :=
  ((5 * p.cell 0 + 11 * p.cell 1 + p.coord : ℤ) : ZMod 29)

/-- The first-layer polynomial OKVS over `ZMod 29` with two slots, keyed through `witnessHash`. -/
private def witnessOP : LinearOKVS (CellKey 2) (ZMod 29) 2 where
  row p j := witnessHash p ^ (j : ℕ)

/-- Non-vacuity: for `d = 2`, `δ = 1` over `ZMod 29`, the `2δ`-separated sender points
`(0, 0), (4, 4)` and the queries `(1, 1), (2, 2)` (both in cell `(0, 0)`), with quadratic `H` and
nonzero VOLE key `Δ = 1` (so `Δ * (decode P k - H k)` is genuinely nonzero on unencoded keys),
some supported execution has right inverses in both layers, so the first sender point evaluates
the first query to its target `7`; the only true match is that pair. -/
private example :
    let H : CellKey 2 → ZMod 29 := fun k ↦ witnessHash k ^ 2
    ∃ e ∈ (execDist witnessOP H (vandermondeOKVS (ZMod 29) 3) 1 ![![0, 0], ![4, 4]]
        ![![1, 1], ![2, 2]] ![0, 0] ![7, 13]).support,
      (e.vole 0).delta ≠ 0 ∧
      senderEval witnessOP (vandermondeOKVS (ZMod 29) 3) 1 e ![0, 0] 0 = 7 ∧
      cellMatches 1 ![![0, 0], ![4, 4]] ![![1, 1], ![2, 2]] ![0, 0] = {(0, 0)} := by
  intro H
  set X : Fin 2 → Fin 2 → ℤ := ![![0, 0], ![4, 4]]
  set Y : Fin 2 → Fin 2 → ℤ := ![![1, 1], ![2, 2]]
  set G : Fin 2 → Fin 2 → ℤ := ![0, 0]
  have hP (j : Fin 2) :
      ∃ M : Matrix (Fin 2) (Fin 2) (ZMod 29), witnessOP.rowMatrix (senderCellKeys 1 X j) * M = 1 :=
    vandermondeOKVS_exists_rightInv (keys := witnessHash ∘ senderCellKeys 1 X j)
      (by fin_cases j <;> decide) le_rfl
  let P : Fin 2 → Fin 2 → ZMod 29 := fun _ ↦ ![0, 20]
  have hPs : P ∈ (PMF.pi fun j ↦
      let M := witnessOP.rowMatrix (senderCellKeys 1 X j)
      encodeDist M (rightInvOrZero M) (H ∘ senderCellKeys 1 X j)).support :=
    (PMF.mem_support_pi_iff _ _).2 fun j ↦
      (mem_support_encodeDist_iff (mul_rightInvOrZero (hP j)) _ _).2 (by fin_cases j <;> decide)
  let c : Fin 2 → VOLECorrelation (ZMod 29) 2 := fun _ ↦ voleSample ![3, 5] ![0, 1] 1
  have hc : c ∈ (PMF.pi fun _ ↦ voleIdealDist (ZMod 29) 2).support :=
    (PMF.mem_support_pi_iff _ _).2 fun _ ↦
      (mem_support_voleIdealDist_iff _).2 (valid_voleSample _ _ _)
  obtain ⟨sq, hsq⟩ := (PMF.pi fun k ↦ queryDist witnessOP H
    (vandermondeOKVS (ZMod 29) 3) 1 (Y k) (G k) (![7, 13] k) P c).support_nonempty
  let e : FuzzyVOLEExec (ZMod 29) 2 2 3 2 := ⟨P, c, fun k ↦ (sq k).1, fun k ↦ (sq k).2⟩
  have he : e ∈ (execDist witnessOP H (vandermondeOKVS (ZMod 29) 3) 1 X Y G ![7, 13]).support :=
    (PMF.mem_support_bind_iff _ _ _).2 ⟨(P, c), (PMF.mem_support_bind_iff _ _ _).2
      ⟨P, hPs, (PMF.mem_support_map_iff _ _ _).2 ⟨c, hc, rfl⟩⟩,
      (PMF.mem_support_map_iff _ _ _).2 ⟨sq, hsq, rfl⟩⟩
  have hQ (j : Fin 2) : ∃ M : Matrix (Fin 3) (Fin 3) (ZMod 29),
      (vandermondeOKVS (ZMod 29) 3).rowMatrix
      (receiverOPRFKeys witnessOP H 1 (e.vole j) (e.storeP j) (G 0) (Y 0 j)) * M = 1 := by
    have hkeys : receiverOPRFKeys witnessOP H 1 (e.vole j) (e.storeP j) (G 0) (Y 0 j) =
        fun i ↦ 21 * witnessHash ⟨G 0, coordWindow 1 (Y 0 j) i⟩ -
          witnessHash ⟨G 0, coordWindow 1 (Y 0 j) i⟩ ^ 2 := by
      funext i
      simp only [e, c, P, H, receiverOPRFKeys, senderOPRF_eq _ _ (valid_voleSample _ _ _),
        receiverOPRF, LinearOKVS.decode, witnessOP, dotProduct, Fin.sum_univ_two, Matrix.cons_val,
        voleSample_v, voleSample_delta, Fin.val_zero, pow_zero, Fin.val_one, pow_one]
      ring
    rw [hkeys]
    exact vandermondeOKVS_exists_rightInv (by fin_cases j <;> decide) le_rfl
  exact ⟨e, he, by simp [e, c],
    senderEval_eq_of_mem_support (a := 0) he (by decide) (by decide) hP hQ, by decide⟩

end Witness

end Cslib.Crypto.Protocols.FuzzyVOLEPSI
